module

public import HigherToposTheory.Chapter1.TwoObjectNormalization
public import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
public import HigherToposTheory.Chapter1.WalkingCellPresentationBook
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.SimplicialJoinDegreewise
public import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.FibrantSimplicialCategories
public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.CWComplexHomotopyCategory
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter2.JoyalModelCategory

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter2.InftyCorrespondences.BimoduleCollage
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Data.Finset.Max

/-!
# Finite presentations of two-object ∞-categories

This module formalizes [HTT Example 1.2.14.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67)
(April 9, 2017, printed p. 49) in the context of §1.2.14 ("Presentations of ∞-Categories",
pp. 49–50).

## Printed statement and mathematical structure

Let `𝒞` be a higher category with only two objects `X` and `Y` (every object is equivalent in
`h𝒞` to `Y` or `X`), contractible endomorphism spaces `Hom_𝒞(Y, Y)` and `Hom_𝒞(X, X)`, and empty
backward morphism space `Hom_𝒞(X, Y)`.

1. **Determination by an arbitrary morphism space `Hom_𝒞(Y, X)`**:
   * For any Kan complex `K`, the coherent nerve `twoObjectQuasicategory K := N_Δ(walkingArrow K)`
     is a quasicategory with two objects `source` and `target`, contractible endomorphism spaces,
     empty backward mapping space, and forward mapping space `Hom^R(source, target)` geometrically
     equivalent to `K` (`twoObjectQuasicategory_quasicategory`, `twoObjectQuasicategory_properties`).
     For an arbitrary simplicial set `K`, replacing `K` by `TopCat.toSSet.obj |K|` realizes the
     homotopy type `|K|` (`exists_twoObject_quasicategory_of_homotopyType`).
   * Conversely, any two such quasicategories whose forward mapping spaces have homotopy-equivalent
     realizations are directly linked by a Joyal categorical equivalence
     (`exists_categoricalEquivalence_quasicategory_twoObject_of_homotopyEquiv`), complementing
     `TwoObjectNormalization.normalization` and `TwoObjectNormalization.comparison_span` for
     simplicial categories.
2. **Finite presentation characterization**:
   * **Direction 1 (finite `K` ⇒ finite presentation)**: For every finite simplicial set `K`, the
     directed suspension `directedSuspension K := (K ⋆ Δ⁰) ⊔_K Δ⁰` is finite
     (`directedSuspension_finite`), and its coherent realization maps by a Bergner / Dwyer–Kan
     weak equivalence to `walkingArrow K` (`exists_directedSuspension_geometricEquivalence`).
   * **Direction 2 (finite presentation ⇒ finite CW morphism space)**: For *any* simplicial
     category `D` of the printed two-object shape, if `C[S] ⟶ D` is a Bergner / Dwyer–Kan weak
     equivalence for a finite simplicial set `S`, then collapsing the `0`- and `1`-fibers of
     `S ⟶ Δ¹` via left properness of the Joyal model structure yields a finite two-vertex model
     `S₂ ⟶ Δ¹` whose coherent forward hom `H'` is finite and satisfies `|H'| ≃ₕ |Y ⟶ X|`
     (`exists_finite_realization_homotopyEquiv_of_finite_presentation`,
     `exists_finiteCW_homotopyEquiv_of_finite_presentation`).
   * **Exact bi-implications**: Combining both directions with `FiniteCWSimplicialModels` and
     `FiniteWeakEquivalenceModels` gives the exact `iff` for both locally Kan simplicial categories
     (`isFinitelyPresented_twoObject_iff_finiteCW_of_locallyKan`,
     `isFinitelyPresented_simplicialNerve_twoObject_iff_finiteCW_of_locallyKan`) and quasicategories
     (`isFinitelyPresented_quasicategory_twoObject_iff_finiteCW`,
     `isFinitelyPresented_quasicategory_twoObject_iff_finite_realization`).

Notice that under the literal §1.2.14 definition ("finitely presented" = presented by a finite
simplicial set `S`), Example 1.2.14.3 holds unconditionally as printed without any Wall finiteness
obstruction. The contrast with compactness in `𝒮` (§5.3.4 and Remark 5.4.1.6, where Wall's
obstruction produces a compact space `wallCounterexample` not homotopy equivalent to any finite CW
complex) is witnessed in `Examples/TwoObjectFinitePresentation.lean`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra EnrichedCategory MorphismProperty
open HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.WalkingArrow
open HigherToposTheory.InftyCorrespondencesInternal
open scoped Simplicial Classical CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.TwoObjectFinitePresentation

noncomputable section

/-! ## Section 1: Finite poset nerves, finite simplicial induction, and finite right cones -/

section FiniteSimplicialHelpers

/-- The nerve of a finite partial order is a finite simplicial set. -/
private theorem finite_nerve_of_partialOrder {T : Type u} [PartialOrder T] [Finite T] :
    (nerve T).Finite := by
  let _ : Fintype T := Fintype.ofFinite T
  let _ : (nerve T).HasDimensionLT (Fintype.card T) := ⟨fun n hn ↦ by
    ext s
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    intro hs
    have hcard := Fintype.card_le_of_injective s.obj
      ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s).mp hs)
    have hfin : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin (n + 1)
    change Fintype.card (Fin (n + 1)) ≤ Fintype.card T at hcard
    omega⟩
  apply SSet.finite_of_hasDimensionLT _ (Fintype.card T)
  intro n _
  exact Finite.of_injective (f := fun a : (nerve T).nonDegenerate n ↦ a.val.obj)
    (fun a b hab ↦ Subtype.ext (CategoryTheory.Functor.ext (fun i ↦ congrFun hab i)
      (fun _ _ _ ↦ Subsingleton.elim _ _)))

/-- Every mapping simplicial set of the ordinal thickening `C[Δ[n]]` is finite. -/
private theorem finite_simplicialThickening_hom (n : ℕ)
    (i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    (i ⟶[SSet.{u}] j).Finite := by
  let P := (i ⟶ j)
  have hsub : ∀ a b : P, Subsingleton (a ⟶ b) := fun a b ↦
    ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim f.hom g.hom)⟩
  have hfinP : _root_.Finite P :=
    @_root_.Finite.of_injective P (Set (ULift.{u} (Fin (n + 1)))) inferInstance
      (fun p : P ↦ p.I) (fun _ _ h ↦ SimplicialThickening.Path.ext h)
  let _ : Fintype P := Fintype.ofFinite P
  have hinj_nd : ∀ (m : ℕ) (s : (nerve P) _⦋m⦌),
      s ∈ (nerve P).nonDegenerate m → Function.Injective s.obj := by
    intro m s hs a b hab
    by_contra hne
    have hlt : a < b ∨ b < a := lt_or_gt_of_ne hne
    suffices hstep : ∀ c : Fin m, s.obj c.castSucc = s.obj c.succ → False by
      rcases hlt with h | h
      · have hle1 : a.val < m := by
          have hb : b.val < m + 1 := b.isLt
          have hab' : a.val < b.val := h
          omega
        let c : Fin m := ⟨a.val, hle1⟩
        have h1 : (s.obj c.castSucc).I ⊆ (s.obj c.succ).I :=
          (s.map (homOfLE (Fin.castSucc_le_succ c))).hom.down.down
        have h2 : (s.obj c.succ).I ⊆ (s.obj b).I :=
          (s.map (homOfLE (show c.succ ≤ b from Nat.succ_le_of_lt h))).hom.down.down
        have h3 : (s.obj b).I = (s.obj c.castSucc).I := by
          have : c.castSucc = a := Fin.ext rfl
          rw [this, hab]
        exact hstep c (SimplicialThickening.Path.ext (Set.Subset.antisymm h1 (h3 ▸ h2)))
      · have hle1 : b.val < m := by
          have ha : a.val < m + 1 := a.isLt
          have hba' : b.val < a.val := h
          omega
        let c : Fin m := ⟨b.val, hle1⟩
        have h1 : (s.obj c.castSucc).I ⊆ (s.obj c.succ).I :=
          (s.map (homOfLE (Fin.castSucc_le_succ c))).hom.down.down
        have h2 : (s.obj c.succ).I ⊆ (s.obj a).I :=
          (s.map (homOfLE (show c.succ ≤ a from Nat.succ_le_of_lt h))).hom.down.down
        have h3 : (s.obj a).I = (s.obj c.castSucc).I := by
          have : c.castSucc = b := Fin.ext rfl
          rw [this, hab]
        exact hstep c (SimplicialThickening.Path.ext (Set.Subset.antisymm h1 (h3 ▸ h2)))
    intro c hc
    cases m with
    | zero => exact c.elim0
    | succ m =>
      have hdeg : s ∈ (nerve P).degenerate (m + 1) := by
        rw [SSet.mem_degenerate_iff]
        refine ⟨m, Nat.lt_succ_self m, SimplexCategory.σ c, inferInstance,
          (nerve P).map (SimplexCategory.δ c.castSucc).op s, ?_⟩
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ (hsub _ _).elim _ _)
        change s.obj ((SimplexCategory.σ c ≫ SimplexCategory.δ c.castSucc).toOrderHom k) = s.obj k
        by_cases hlt' : k < c.castSucc
        · have hle : k ≤ c.castSucc := le_of_lt hlt'
          have h1 : c.predAbove k = k.castPred (ne_of_lt (lt_of_lt_of_le hlt' (Fin.castSucc_lt_last c).le)) :=
            Fin.predAbove_of_le_castSucc c k hle
          have h2 : c.castSucc.succAbove (c.predAbove k) = k := by
            rw [h1, Fin.succAbove_of_castSucc_lt]
            · exact Fin.castSucc_castPred _ _
            · simpa only [Fin.castSucc_castPred] using hlt'
          exact congrArg s.obj h2
        · by_cases heq0 : k = c.castSucc
          · subst heq0
            have h1 : c.predAbove c.castSucc = c := by
              rw [Fin.predAbove_of_le_castSucc c c.castSucc le_rfl]
              exact Fin.castPred_castSucc
            have h2 : c.castSucc.succAbove (c.predAbove c.castSucc) = c.succ := by
              rw [h1, Fin.succAbove_of_le_castSucc _ _ le_rfl]
            exact (congrArg s.obj h2).trans hc.symm
          · have hgt : c.castSucc < k := lt_of_le_of_ne (not_lt.1 hlt') (Ne.symm heq0)
            have h1 : c.predAbove k = k.pred (Fin.ne_zero_of_lt hgt) :=
              Fin.predAbove_of_castSucc_lt c k hgt
            have h2 : c.castSucc.succAbove (c.predAbove k) = k := by
              rw [h1, Fin.succAbove_of_le_castSucc]
              · exact Fin.succ_pred k _
              · exact Fin.le_castSucc_iff.2 (by
                  rw [Fin.lt_def]; simp only [Fin.val_succ, Fin.val_pred]
                  have : c.val < k.val := hgt
                  omega)
            exact congrArg s.obj h2
      exact (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hs hdeg
  let _ : (nerve P).HasDimensionLT (Fintype.card P) := ⟨fun m hm ↦ by
    ext s
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    intro hs
    have hcard := Fintype.card_le_of_injective s.obj (hinj_nd m s hs)
    have hfin : Fintype.card (Fin (m + 1)) = m + 1 := Fintype.card_fin (m + 1)
    change Fintype.card (Fin (m + 1)) ≤ Fintype.card P at hcard
    omega⟩
  have hfin : (nerve P).Finite := by
    apply SSet.finite_of_hasDimensionLT _ (Fintype.card P)
    intro m _
    exact _root_.Finite.of_injective (f := fun a : (nerve P).nonDegenerate m ↦ a.val.obj)
      (fun a b hab ↦ Subtype.ext (CategoryTheory.Functor.ext (fun k ↦ congrFun hab k)
        (fun _ _ _ ↦ (hsub _ _).elim _ _)))
  simpa only [SimplicialThickening.Hom_def] using hfin

private theorem subcomplex_le_skeleton_of_hasDimensionLT {K : SSet.{u}} (A : K.Subcomplex)
    (d : ℕ) [A.toSSet.HasDimensionLT d] : A ≤ K.skeleton d := by
  intro n x hx
  obtain ⟨m, f, hf, ⟨y, hy⟩, hxy⟩ := (A : SSet.{u}).exists_nonDegenerate ⟨x, hx⟩
  have hlt : m < d := (A : SSet.{u}).dim_lt_of_nonDegenerate ⟨y, hy⟩ d
  have hmem : y.1 ∈ (K.skeleton d).obj (op ⦋m⦌) := K.mem_skeleton y.1 hlt
  have hmap := (K.skeleton d).map f.op hmem
  have hx' : x = K.map f.op y.1 := congrArg Subtype.val hxy
  rwa [hx']

private theorem skeleton_hasDimensionLT (K : SSet.{u}) (d : ℕ) :
    (K.skeleton d : SSet.{u}).HasDimensionLT d := by
  constructor
  intro n hn
  ext ⟨s, hs⟩
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  intro hnd
  have hnd' : s ∈ K.nonDegenerate n := (SSet.Subcomplex.mem_nonDegenerate_iff _ _).1 hnd
  have hlt := (K.mem_skeleton_obj_iff_of_nonDegenerate ⟨s, hnd'⟩ d).1 hs
  omega

private theorem skeleton_eq_top_of_hasDimensionLT (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] :
    K.skeleton d = ⊤ := by
  rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT (K.skeleton d) d]
  intro i hi x _
  exact K.mem_skeleton x hi

private theorem skeleton_le_skeleton_succ (K : SSet.{u}) (d : ℕ) :
    K.skeleton d ≤ K.skeleton (d + 1) := by
  let _ : (K.skeleton d : SSet.{u}).HasDimensionLT d := skeleton_hasDimensionLT K d
  have : (K.skeleton d : SSet.{u}).HasDimensionLT (d + 1) :=
    SSet.hasDimensionLT_of_le (K.skeleton d : SSet.{u}) d (d + 1) (Nat.le_succ d)
  exact subcomplex_le_skeleton_of_hasDimensionLT (K.skeleton d) (d + 1)

private theorem notMem_skeleton_sup_biSup_ofSimplex {K : SSet.{u}} {d : ℕ}
    (S : Finset (K.nonDegenerate d)) {x : K.nonDegenerate d} (hx : x ∉ S) :
    x.1 ∉ (K.skeleton d ⊔ ⨆ y ∈ S, SSet.Subcomplex.ofSimplex y.1).obj (op ⦋d⦌) := by
  intro hmem
  simp only [Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion,
    exists_prop] at hmem
  rcases hmem with hsk | ⟨y, hyS, hy⟩
  · have hlt : d < d := (K.mem_skeleton_obj_iff_of_nonDegenerate x d).1 hsk
    omega
  · rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hy
    obtain ⟨f, hf⟩ := hy
    have hmono : Mono f := K.mono_of_nonDegenerate x f y hf
    have hinj : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.1 hmono
    have hepi : Epi f :=
      SimplexCategory.epi_iff_surjective.2 (Finite.injective_iff_surjective.1 hinj)
    have hxy : x = y := K.unique_nonDegenerate_simplex x.1 (𝟙 ⦋d⦌) x (by simp) f y hf.symm
    exact hx (hxy ▸ hyS)

private theorem skeleton_succ_eq_sup_ofSimplex (K : SSet.{u}) (d : ℕ) [Fintype (K.nonDegenerate d)] :
    K.skeleton (d + 1) =
      K.skeleton d ⊔ ⨆ y ∈ (Finset.univ : Finset (K.nonDegenerate d)),
        SSet.Subcomplex.ofSimplex y.1 := by
  apply le_antisymm
  · intro n s hs
    obtain ⟨m, f, hf, y, rfl⟩ := K.exists_nonDegenerate s
    have hlt : m < d + 1 := by
      have hy : y.1 ∈ (K.skeleton (d + 1)).obj (op ⦋m⦌) := by
        have := isSplitEpi_of_epi f
        have h := (K.skeleton (d + 1)).map (section_ f).op hs
        simpa [← Functor.map_comp_apply, ← op_comp] using h
      exact (K.mem_skeleton_obj_iff_of_nonDegenerate y (d + 1)).1 hy
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | rfl
    · exact Or.inl ((K.skeleton d).map f.op (K.mem_skeleton y.1 hlt'))
    · refine Or.inr ?_
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop]
      exact ⟨y, Finset.mem_univ y, (SSet.Subcomplex.mem_ofSimplex_obj_iff y.1 _).2 ⟨f, rfl⟩⟩
  · refine sup_le (skeleton_le_skeleton_succ K d) ?_
    simp only [iSup_le_iff]
    intro y _
    rw [SSet.Subcomplex.ofSimplex_le_iff]
    exact K.mem_skeleton y.1 (Nat.lt_succ_self d)

/-- Attaching a single nondegenerate `d`-simplex `x` to a subcomplex `A` containing `K.skeleton d`
yields a pushout square `A ⨿_{∂Δ[d]} Δ[d] ≅ A ⊔ ofSimplex x`. -/
private theorem isPushout_attachSingleSimplex {K : SSet.{u}} {d : ℕ} {A : K.Subcomplex}
    (hsk : K.skeleton d ≤ A) (x : K.nonDegenerate d) (hx : x.1 ∉ A.obj (op ⦋d⦌)) :
    ∃ (g : (∂Δ[d] : SSet.{u}) ⟶ A)
      (b : (Δ[d] : SSet.{u}) ⟶ (A ⊔ SSet.Subcomplex.ofSimplex x.1 : K.Subcomplex)),
      IsPushout (SSet.boundary d).ι g b (SSet.Subcomplex.homOfLE le_sup_left) := by
  let fx : (Δ[d] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm x.1
  let B : K.Subcomplex := A ⊔ SSet.Subcomplex.ofSimplex x.1
  have hrange_g : SSet.Subcomplex.range ((SSet.boundary d).ι ≫ fx) ≤ A := by
    have hdim : (SSet.Subcomplex.range ((SSet.boundary d).ι ≫ fx) : SSet.{u}).HasDimensionLT d :=
      SSet.hasDimensionLT_of_epi (SSet.Subcomplex.toRange ((SSet.boundary d).ι ≫ fx)) d
    exact (subcomplex_le_skeleton_of_hasDimensionLT _ d).trans hsk
  have hrange_b : SSet.Subcomplex.range fx ≤ B := by
    intro n y hy
    rcases hy with ⟨s, rfl⟩
    refine Or.inr ?_
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    refine ⟨SSet.stdSimplex.objEquiv s, ?_⟩
    simpa [fx] using
      (SSet.yonedaEquiv_symm_app_objEquiv_symm x.1 (SSet.stdSimplex.objEquiv s)).symm
  let g : (∂Δ[d] : SSet.{u}) ⟶ A := SSet.Subcomplex.lift ((SSet.boundary d).ι ≫ fx) hrange_g
  let b : (Δ[d] : SSet.{u}) ⟶ B := SSet.Subcomplex.lift fx hrange_b
  let j : (A : SSet.{u}) ⟶ B := SSet.Subcomplex.homOfLE le_sup_left
  have hw : g ≫ j = (SSet.boundary d).ι ≫ b := by
    apply (cancel_mono B.ι).1
    simp [g, b, j]
  have hpb : IsPullback g (SSet.boundary d).ι j b :=
    { w := hw
      isLimit' := ⟨evaluationJointlyReflectsLimits _ fun ⟨n⟩ ↦ by
        induction n using SimplexCategory.rec with | _ n
        refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
        dsimp
        rw [Types.isPullback_iff]
        refine ⟨congrArg (fun f ↦ f.app (op ⦋n⦌)) hw,
          fun s₁ s₂ ⟨_, h⟩ ↦
            injective_of_mono (((SSet.boundary d).ι : (∂Δ[d] : SSet.{u}) ⟶ Δ[d]).app (op ⦋n⦌)) h,
          fun ⟨y, hyA⟩ s h ↦ ?_⟩
        rw [Subtype.ext_iff] at h
        change y = fx.app (op ⦋n⦌) s at h
        have hs : s ∈ (SSet.boundary d).obj (op ⦋n⦌) := by
          by_contra hs
          have hepi : Epi (SSet.stdSimplex.objEquiv s) := by
            simpa [SimplexCategory.epi_iff_surjective, SSet.boundary] using! hs
          have hfx : fx.app (op ⦋n⦌) s = K.map (SSet.stdSimplex.objEquiv s).op x.1 := by
            simp [fx]
          rw [hfx] at h
          have hmem : K.map (SSet.stdSimplex.objEquiv s).op x.1 ∈ A.obj (op ⦋n⦌) := h ▸ hyA
          have := isSplitEpi_of_epi (SSet.stdSimplex.objEquiv s)
          have hxA : x.1 ∈ A.obj (op ⦋d⦌) := by
            have hmap := A.map (section_ (SSet.stdSimplex.objEquiv s)).op hmem
            simpa [← Functor.map_comp_apply, ← op_comp] using hmap
          exact hx hxA
        refine ⟨⟨s, hs⟩, ?_, rfl⟩
        apply Subtype.ext
        exact h.symm⟩ }
  have hpo : IsPushout g (SSet.boundary d).ι j b :=
    { w := hw
      isColimit' := ⟨evaluationJointlyReflectsColimits _ fun ⟨n⟩ ↦ by
        induction n using SimplexCategory.rec with | _ n
        refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
        refine Types.isPushout_of_isPullback_of_mono' (hpb.map ((evaluation _ _).obj (op ⦋n⦌))) ?_ ?_
        · ext ⟨y, hyB⟩
          simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
          rcases hyB with hyA | hyx
          · exact Or.inl ⟨⟨y, hyA⟩, rfl⟩
          · rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hyx
            obtain ⟨φ, rfl⟩ := hyx
            refine Or.inr ⟨SSet.stdSimplex.objEquiv.symm φ, ?_⟩
            apply Subtype.ext
            simp [b, fx]
        · dsimp only [evaluation_obj_obj, evaluation_obj_map]
          intro s₁ s₂ hs₁ hs₂ heq
          have h1 : s₁ ∉ (SSet.boundary d).obj (op ⦋n⦌) := fun h ↦ hs₁ ⟨⟨s₁, h⟩, rfl⟩
          have h2 : s₂ ∉ (SSet.boundary d).obj (op ⦋n⦌) := fun h ↦ hs₂ ⟨⟨s₂, h⟩, rfl⟩
          have : Epi (SSet.stdSimplex.objEquiv s₁) := by
            simpa [SimplexCategory.epi_iff_surjective, SSet.boundary] using! h1
          have : Epi (SSet.stdSimplex.objEquiv s₂) := by
            simpa [SimplexCategory.epi_iff_surjective, SSet.boundary] using! h2
          rw [Subtype.ext_iff] at heq
          change fx.app (op ⦋n⦌) s₁ = fx.app (op ⦋n⦌) s₂ at heq
          have hfx₁ : fx.app (op ⦋n⦌) s₁ = K.map (SSet.stdSimplex.objEquiv s₁).op x.1 := by
            simp [fx]
          have hfx₂ : fx.app (op ⦋n⦌) s₂ = K.map (SSet.stdSimplex.objEquiv s₂).op x.1 := by
            simp [fx]
          rw [hfx₁, hfx₂] at heq
          have hφ : SSet.stdSimplex.objEquiv s₁ = SSet.stdSimplex.objEquiv s₂ :=
            K.unique_nonDegenerate_map _ (SSet.stdSimplex.objEquiv s₁) x rfl
              (SSet.stdSimplex.objEquiv s₂) x heq
          exact SSet.stdSimplex.objEquiv.injective hφ⟩ }
  exact ⟨g, b, hpo.flip⟩

/-- Induction principle for finite simplicial sets by dimension and simplex-by-simplex
attachment along `∂Δ[d] ↪ Δ[d]`. -/
private theorem finite_induction (P : SSet.{u} → Prop)
    (hIso : ∀ {X Y : SSet.{u}}, (X ≅ Y) → P X → P Y)
    (hBot : P (⊥_ SSet.{u}))
    (hStd : ∀ d : ℕ, P (Δ[d] : SSet.{u}))
    (hAttach : ∀ (d : ℕ) (A B : SSet.{u}) (g : (∂Δ[d] : SSet.{u}) ⟶ A)
      (b : (Δ[d] : SSet.{u}) ⟶ B) (j : A ⟶ B),
      IsPushout (SSet.boundary d).ι g b j → P A → P (∂Δ[d] : SSet.{u}) → P (Δ[d] : SSet.{u}) → P B) :
    ∀ (X : SSet.{u}), X.Finite → P X := by
  have hDim : ∀ (d : ℕ) (X : SSet.{u}), X.Finite → X.HasDimensionLT d → P X := by
    intro d
    induction d with
    | zero =>
      intro X _ h0
      have hInit : IsInitial X := by
        apply Functor.isInitial
        intro n
        apply Classical.choice
        rw [Types.initial_iff_empty]
        refine ⟨fun s ↦ ?_⟩
        obtain ⟨m, _, _, y, _⟩ := X.exists_nonDegenerate s
        have := X.dim_lt_of_nonDegenerate y 0
        omega
      exact hIso (initialIsInitial.uniqueUpToIso hInit) hBot
    | succ d ih =>
      intro X hFin hD
      let _ : Fintype (X.nonDegenerate d) := Fintype.ofFinite _
      have hSk : P (X.skeleton d : SSet.{u}) :=
        ih (X.skeleton d) inferInstance (skeleton_hasDimensionLT X d)
      have hBd : P (∂Δ[d] : SSet.{u}) := ih (∂Δ[d] : SSet.{u}) inferInstance inferInstance
      have hStep : ∀ S : Finset (X.nonDegenerate d),
          P (X.skeleton d ⊔ ⨆ y ∈ S, SSet.Subcomplex.ofSimplex y.1 : X.Subcomplex) := by
        intro S
        induction S using Finset.induction with
        | empty =>
          have heq : (X.skeleton d ⊔ ⨆ y ∈ (∅ : Finset (X.nonDegenerate d)),
              SSet.Subcomplex.ofSimplex y.1 : X.Subcomplex) = X.skeleton d := by simp
          exact hIso (eqToIso (congrArg (fun Z : X.Subcomplex ↦ (Z : SSet.{u})) heq.symm)) hSk
        | insert x S hx ihS =>
          let A : X.Subcomplex := X.skeleton d ⊔ ⨆ y ∈ S, SSet.Subcomplex.ofSimplex y.1
          have hnot : x.1 ∉ A.obj (op ⦋d⦌) := notMem_skeleton_sup_biSup_ofSimplex S hx
          obtain ⟨g, b, hpo⟩ := isPushout_attachSingleSimplex (A := A) le_sup_left x hnot
          have hP' : P (A ⊔ SSet.Subcomplex.ofSimplex x.1 : X.Subcomplex) :=
            hAttach d A (A ⊔ SSet.Subcomplex.ofSimplex x.1 : X.Subcomplex) g b _ hpo ihS hBd (hStd d)
          have heq : (X.skeleton d ⊔ ⨆ y ∈ insert x S, SSet.Subcomplex.ofSimplex y.1 : X.Subcomplex) =
              A ⊔ SSet.Subcomplex.ofSimplex x.1 := by
            apply le_antisymm
            · refine sup_le (le_sup_left.trans le_sup_left) ?_
              simp only [iSup_le_iff]
              intro y hy
              rcases Finset.mem_insert.1 hy with rfl | hyS
              · exact le_sup_right
              · exact (le_biSup (fun z : X.nonDegenerate d ↦ SSet.Subcomplex.ofSimplex z.1) hyS).trans
                  (le_sup_right.trans le_sup_left)
            · refine sup_le (sup_le le_sup_left ?_) ?_
              · simp only [iSup_le_iff]
                intro y hyS
                exact (le_biSup (fun z : X.nonDegenerate d ↦ SSet.Subcomplex.ofSimplex z.1)
                  (Finset.mem_insert_of_mem hyS)).trans le_sup_right
              · exact (le_biSup (fun z : X.nonDegenerate d ↦ SSet.Subcomplex.ofSimplex z.1)
                  (Finset.mem_insert_self x S)).trans le_sup_right
          exact hIso (eqToIso (congrArg (fun Z : X.Subcomplex ↦ (Z : SSet.{u})) heq.symm)) hP'
      have hTop : (X.skeleton d ⊔ ⨆ y ∈ (Finset.univ : Finset (X.nonDegenerate d)),
          SSet.Subcomplex.ofSimplex y.1 : X.Subcomplex) = ⊤ :=
        (skeleton_succ_eq_sup_ofSimplex X d).symm.trans (skeleton_eq_top_of_hasDimensionLT X (d + 1))
      exact hIso ((eqToIso (congrArg (fun Z : X.Subcomplex ↦ (Z : SSet.{u})) hTop)) ≪≫
        SSet.Subcomplex.topIso X) (hStep Finset.univ)
  intro X hFin
  obtain ⟨d, hD⟩ := X.hasDimensionLT_of_finite
  exact hDim d X hFin hD

private def simplicialRightConeIsoFixedRight :
    simplicialJoinFixedRight (Δ[0] : SSet.{u}) ≅ simplicialRightConeFunctor.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp [simplicialRightConeFunctor, simplicialJoinFixedRight])

private instance : PreservesColimitsOfShape WalkingSpan simplicialRightConeFunctor.{u} :=
  let _ : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedRight (Δ[0] : SSet.{u})) :=
    simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan (Δ[0] : SSet.{u})
  preservesColimitsOfShape_of_natIso simplicialRightConeIsoFixedRight

/-- The right cone of a finite simplicial set is finite. -/
theorem finite_simplicialRightCone (K : SSet.{u}) [K.Finite] :
    (simplicialRightCone K).Finite := by
  refine finite_induction (fun X ↦ (simplicialRightCone X).Finite) ?_ ?_ ?_ ?_ K inferInstance
  · intro X Y e hX
    exact SSet.finite_of_iso (simplicialRightConeFunctor.mapIso e)
  · exact SSet.finite_of_iso (simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Δ[0])
  · intro d
    exact SSet.finite_of_iso (simplicialJoinStdIso d 0).symm
  · intro d A B g b j hpo hA _ hD
    have hpo' : IsPushout (simplicialRightConeFunctor.map (SSet.boundary d).ι)
        (simplicialRightConeFunctor.map g) (simplicialRightConeFunctor.map b)
        (simplicialRightConeFunctor.map j) :=
      simplicialRightConeFunctor.map_isPushout hpo
    have hfin : (simplicialRightCone (Δ[d] : SSet.{u}) ⨿ simplicialRightCone A).Finite := by
      let _ := hD; let _ := hA; infer_instance
    have hepi : Epi (coprod.desc (simplicialRightConeFunctor.map b)
        (simplicialRightConeFunctor.map j)) := by
      refine ⟨fun {Z} u v huv ↦ hpo'.hom_ext ?_ ?_⟩
      · simpa using coprod.inl ≫= huv
      · simpa using coprod.inr ≫= huv
    exact SSet.finite_of_epi (coprod.desc (simplicialRightConeFunctor.map b)
      (simplicialRightConeFunctor.map j))

end FiniteSimplicialHelpers

/-! ## Section 2: Directed suspension `Σ_cat(F)` and forward Hom `H(F) ⟶ F` -/

section DirectedSuspension

set_option backward.isDefEq.respectTransparency false

/-- The directed suspension `Σ_cat(F) = (F ⋆ Δ⁰) ⊔_F Δ⁰`, obtained by collapsing the base `F`
of the right cone `F ⋆ Δ⁰` to a single vertex. -/
abbrev directedSuspension (F : SSet.{u}) : SSet.{u} :=
  pushout (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)

/-- Functorial action of `directedSuspension`. -/
def directedSuspensionMap {F G : SSet.{u}} (f : F ⟶ G) :
    directedSuspension F ⟶ directedSuspension G :=
  pushout.map (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)
    (simplicialRightConeDiagram.app G) (stdSimplex.isTerminalObj₀.from G)
    (simplicialRightConeFunctor.map f) (𝟙 (Δ[0] : SSet.{u})) f
    (simplicialRightConeDiagram.naturality f).symm
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- `directedSuspension` as a functor `SSet ⥤ SSet`. -/
def directedSuspensionFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := directedSuspension
  map := directedSuspensionMap
  map_id F := by
    apply pushout.hom_ext
    · simp [directedSuspensionMap]
    · simp [directedSuspensionMap]
  map_comp f g := by
    apply pushout.hom_ext
    · simp [directedSuspensionMap]
    · simp [directedSuspensionMap]

/-- The directed suspension of a finite simplicial set is finite. -/
instance directedSuspension_finite (F : SSet.{u}) [F.Finite] :
    (directedSuspension F).Finite := by
  let _ : (simplicialRightCone F).Finite := finite_simplicialRightCone F
  let _ : Epi (coprod.desc
      (pushout.inl (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F))
      (pushout.inr (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F))) :=
    ⟨fun {Z} u v huv ↦ pushout.hom_ext
      (by simpa using coprod.inl ≫= huv)
      (by simpa using coprod.inr ≫= huv)⟩
  exact SSet.finite_of_epi (coprod.desc
    (pushout.inl (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F))
    (pushout.inr (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)))

/-- `directedSuspensionFunctor` preserves pushout squares. -/
private theorem directedSuspensionFunctor_map_isPushout {S A B P : SSet.{u}}
    {i : S ⟶ A} {j : S ⟶ B} {l : A ⟶ P} {r : B ⟶ P} (h : IsPushout i j l r) :
    IsPushout (directedSuspensionMap i) (directedSuspensionMap j)
      (directedSuspensionMap l) (directedSuspensionMap r) := by
  have hc : IsPushout (simplicialRightConeFunctor.map i) (simplicialRightConeFunctor.map j)
      (simplicialRightConeFunctor.map l) (simplicialRightConeFunctor.map r) :=
    simplicialRightConeFunctor.map_isPushout h
  have hw : directedSuspensionMap i ≫ directedSuspensionMap l =
      directedSuspensionMap j ≫ directedSuspensionMap r := by
    change directedSuspensionFunctor.map i ≫ directedSuspensionFunctor.map l =
      directedSuspensionFunctor.map j ≫ directedSuspensionFunctor.map r
    rw [← directedSuspensionFunctor.map_comp, ← directedSuspensionFunctor.map_comp, h.w]
  have hptEq (c : PushoutCocone (directedSuspensionMap i) (directedSuspensionMap j)) :
      pushout.inr (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A) ≫ c.inl =
        pushout.inr (simplicialRightConeDiagram.app B) (stdSimplex.isTerminalObj₀.from B) ≫ c.inr := by
    calc pushout.inr _ _ ≫ c.inl
        = (𝟙 _ ≫ pushout.inr _ _) ≫ c.inl := by rw [Category.id_comp]
      _ = (pushout.inr _ _ ≫ directedSuspensionMap i) ≫ c.inl := by simp [directedSuspensionMap]
      _ = pushout.inr _ _ ≫ directedSuspensionMap i ≫ c.inl := by rw [Category.assoc]
      _ = pushout.inr _ _ ≫ directedSuspensionMap j ≫ c.inr := by rw [c.condition]
      _ = (pushout.inr _ _ ≫ directedSuspensionMap j) ≫ c.inr := by rw [← Category.assoc]
      _ = (𝟙 _ ≫ pushout.inr _ _) ≫ c.inr := by simp [directedSuspensionMap]
      _ = pushout.inr _ _ ≫ c.inr := by rw [Category.id_comp]
  have hu (c : PushoutCocone (directedSuspensionMap i) (directedSuspensionMap j)) :
      simplicialRightConeFunctor.map i ≫ (pushout.inl _ _ ≫ c.inl) =
        simplicialRightConeFunctor.map j ≫ (pushout.inl _ _ ≫ c.inr) := by
    calc simplicialRightConeFunctor.map i ≫ pushout.inl _ _ ≫ c.inl
        = (simplicialRightConeFunctor.map i ≫ pushout.inl _ _) ≫ c.inl := by rw [Category.assoc]
      _ = (pushout.inl _ _ ≫ directedSuspensionMap i) ≫ c.inl := by simp [directedSuspensionMap]
      _ = pushout.inl _ _ ≫ directedSuspensionMap i ≫ c.inl := by rw [Category.assoc]
      _ = pushout.inl _ _ ≫ directedSuspensionMap j ≫ c.inr := by rw [c.condition]
      _ = (pushout.inl _ _ ≫ directedSuspensionMap j) ≫ c.inr := by rw [← Category.assoc]
      _ = (simplicialRightConeFunctor.map j ≫ pushout.inl _ _) ≫ c.inr := by
          simp [directedSuspensionMap]
      _ = simplicialRightConeFunctor.map j ≫ pushout.inl _ _ ≫ c.inr := by rw [Category.assoc]
  let desc (c : PushoutCocone (directedSuspensionMap i) (directedSuspensionMap j)) :
      directedSuspension P ⟶ c.pt :=
    pushout.desc (hc.desc (pushout.inl _ _ ≫ c.inl) (pushout.inl _ _ ≫ c.inr) (hu c))
      (pushout.inr _ _ ≫ c.inl) (by
        apply h.hom_ext
        · have hnat : l ≫ simplicialRightConeDiagram.app P =
              simplicialRightConeDiagram.app A ≫ simplicialRightConeFunctor.map l :=
            simplicialRightConeDiagram.naturality l
          rw [← Category.assoc, hnat, Category.assoc, hc.inl_desc]
          change simplicialRightConeDiagram.app A ≫ pushout.inl _ _ ≫ c.inl =
            (l ≫ stdSimplex.isTerminalObj₀.from P) ≫ pushout.inr _ _ ≫ c.inl
          rw [← Category.assoc, pushout.condition, Category.assoc,
            stdSimplex.isTerminalObj₀.hom_ext (l ≫ stdSimplex.isTerminalObj₀.from P)
              (stdSimplex.isTerminalObj₀.from A)]
        · have hnat : r ≫ simplicialRightConeDiagram.app P =
              simplicialRightConeDiagram.app B ≫ simplicialRightConeFunctor.map r :=
            simplicialRightConeDiagram.naturality r
          rw [← Category.assoc, hnat, Category.assoc, hc.inr_desc, hptEq c, ← Category.assoc,
            pushout.condition, Category.assoc, ← Category.assoc r,
            stdSimplex.isTerminalObj₀.hom_ext (r ≫ stdSimplex.isTerminalObj₀.from P)
              (stdSimplex.isTerminalObj₀.from B)])
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_⟩⟩
  · intro c
    apply pushout.hom_ext
    · rw [← Category.assoc]
      have hl : pushout.inl (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A) ≫
          directedSuspensionMap l =
          simplicialRightConeFunctor.map l ≫ pushout.inl _ _ := by simp [directedSuspensionMap]
      rw [hl, Category.assoc, pushout.inl_desc, hc.inl_desc]
    · rw [← Category.assoc]
      have hl : pushout.inr (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A) ≫
          directedSuspensionMap l =
          pushout.inr _ _ := by simp [directedSuspensionMap]
      rw [hl, pushout.inr_desc]
  · intro c
    apply pushout.hom_ext
    · rw [← Category.assoc]
      have hr : pushout.inl (simplicialRightConeDiagram.app B) (stdSimplex.isTerminalObj₀.from B) ≫
          directedSuspensionMap r =
          simplicialRightConeFunctor.map r ≫ pushout.inl _ _ := by simp [directedSuspensionMap]
      rw [hr, Category.assoc, pushout.inl_desc, hc.inr_desc]
    · rw [← Category.assoc]
      have hr : pushout.inr (simplicialRightConeDiagram.app B) (stdSimplex.isTerminalObj₀.from B) ≫
          directedSuspensionMap r =
          pushout.inr _ _ := by simp [directedSuspensionMap]
      rw [hr, pushout.inr_desc, hptEq c]
  · intro c m hm1 hm2
    apply pushout.hom_ext
    · rw [pushout.inl_desc]
      apply hc.hom_ext
      · rw [hc.inl_desc, ← Category.assoc]
        have hl : simplicialRightConeFunctor.map l ≫ pushout.inl _ _ =
            pushout.inl _ _ ≫ directedSuspensionMap l := by simp [directedSuspensionMap]
        rw [hl, Category.assoc, hm1]
      · rw [hc.inr_desc, ← Category.assoc]
        have hr : simplicialRightConeFunctor.map r ≫ pushout.inl _ _ =
            pushout.inl _ _ ≫ directedSuspensionMap r := by simp [directedSuspensionMap]
        rw [hr, Category.assoc, hm2]
    · rw [pushout.inr_desc]
      have hl : pushout.inr (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A) ≫
          directedSuspensionMap l =
          pushout.inr (simplicialRightConeDiagram.app P) (stdSimplex.isTerminalObj₀.from P) := by
        simp [directedSuspensionMap]
      rw [← hl, Category.assoc, hm1]

/-! ### Explicit degreewise description, projection to `Δ[1]`, and fibers -/

/-- In `Type u`, the pushout of `C ← A → P` where `P` is a singleton (`Unique`) and `i : A → C`
is arbitrary is canonically `Option {c : C // c ∉ Set.range i}`. -/
private def pushoutPointIsColimit {A C P : Type u} [Unique P] (i : A ⟶ C) (t : A ⟶ P) :
    IsColimit (PushoutCocone.mk (f := i) (g := t) (W := Option {c : C // c ∉ Set.range i})
      (↾fun c ↦ if h : c ∈ Set.range i then none else some ⟨c, h⟩)
      (↾fun _ ↦ none)
      (by
        apply ConcreteCategory.hom_ext; intro a
        change (if h : i a ∈ Set.range i then none else
          some (⟨i a, h⟩ : {c : C // c ∉ Set.range i})) = none
        exact dite_eq_left ⟨a, rfl⟩)) := by
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ ↾fun x ↦ Option.casesOn x (s.inr default) (fun c ↦ s.inl c.1))
    (fun s ↦ by
      apply ConcreteCategory.hom_ext; intro c
      change Option.casesOn (if h : c ∈ Set.range i then none else
        some (⟨c, h⟩ : {c : C // c ∉ Set.range i})) (s.inr default) (fun x ↦ s.inl x.1) = s.inl c
      split_ifs with h
      · obtain ⟨a, rfl⟩ := h
        have hc := ConcreteCategory.congr_hom s.condition a
        change s.inl (i a) = s.inr (t a) at hc
        rw [hc, Subsingleton.elim (t a) default]
      · rfl)
    (fun s ↦ by
      apply ConcreteCategory.hom_ext; intro p
      exact congrArg s.inr (Subsingleton.elim default p))
    (fun s m hm1 hm2 ↦ by
      apply ConcreteCategory.hom_ext; rintro (_ | ⟨c, hc⟩)
      · exact ConcreteCategory.congr_hom hm2 default
      · have h1 := ConcreteCategory.congr_hom hm1 c
        change m (if h : c ∈ Set.range i then none else
          some (⟨c, h⟩ : {c : C // c ∉ Set.range i})) = s.inl c at h1
        rw [dite_eq_right hc] at h1
        exact h1)

/-- Degreewise equivalence `(directedSuspension F).obj d ≃ Option {c // c ∉ range (inl)}`. -/
private def directedSuspensionObjEquiv (F : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (directedSuspension F).obj d ≃
      Option {c : (simplicialRightCone F).obj d //
        c ∉ Set.range ((simplicialRightConeDiagram.app F).app d)} := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let _ : Unique ((Δ[0] : SSet.{u}).obj d) :=
    ⟨⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)⟩, fun _ ↦ by
      apply SSet.stdSimplex.objEquiv.injective; exact Subsingleton.elim _ _⟩
  let hc1 := (isColimitMapCoconePushoutCoconeEquiv ev _).1
    (isColimitOfPreserves ev
      (pushoutIsPushout (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)))
  let hc2 := pushoutPointIsColimit
    ((simplicialRightConeDiagram.app F).app d) ((stdSimplex.isTerminalObj₀.from F).app d)
  exact (IsColimit.coconePointUniqueUpToIso hc1 hc2).toEquiv

private theorem directedSuspensionObjEquiv_inl (F : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (c : (simplicialRightCone F).obj d) :
    directedSuspensionObjEquiv F d
        ((pushout.inl (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)).app d c) =
      if h : c ∈ Set.range ((simplicialRightConeDiagram.app F).app d) then none else some ⟨c, h⟩ := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let _ : Unique ((Δ[0] : SSet.{u}).obj d) :=
    ⟨⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)⟩, fun _ ↦ by
      apply SSet.stdSimplex.objEquiv.injective; exact Subsingleton.elim _ _⟩
  let hc1 := (isColimitMapCoconePushoutCoconeEquiv ev _).1
    (isColimitOfPreserves ev
      (pushoutIsPushout (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)))
  let hc2 := pushoutPointIsColimit
    ((simplicialRightConeDiagram.app F).app d) ((stdSimplex.isTerminalObj₀.from F).app d)
  exact ConcreteCategory.congr_hom
    (IsColimit.comp_coconePointUniqueUpToIso_hom hc1 hc2 WalkingSpan.left) c

private theorem directedSuspensionObjEquiv_inr (F : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (u : (Δ[0] : SSet.{u}).obj d) :
    directedSuspensionObjEquiv F d
        ((pushout.inr (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)).app d u) =
      none := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let _ : Unique ((Δ[0] : SSet.{u}).obj d) :=
    ⟨⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)⟩, fun _ ↦ by
      apply SSet.stdSimplex.objEquiv.injective; exact Subsingleton.elim _ _⟩
  let hc1 := (isColimitMapCoconePushoutCoconeEquiv ev _).1
    (isColimitOfPreserves ev
      (pushoutIsPushout (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)))
  let hc2 := pushoutPointIsColimit
    ((simplicialRightConeDiagram.app F).app d) ((stdSimplex.isTerminalObj₀.from F).app d)
  exact ConcreteCategory.congr_hom
    (IsColimit.comp_coconePointUniqueUpToIso_hom hc1 hc2 WalkingSpan.right) u

private theorem terminalAugmentation_mem_range_of_eq_star {X X' : SSet.{u}} (f : X ⟶ X')
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op WithInitial.star)
    (z : (terminalAugmentation.obj X').obj a) :
    z ∈ Set.range ((terminalAugmentation.map f).app a) := by
  subst ha
  exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩

private theorem mem_range_rightConeDiagram_iff (F : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1))
    (p : simplicialJoinCutTerms F (Δ[0] : SSet.{u}) d k) :
    simplicialJoinDegreeEquiv F (Δ[0] : SSet.{u}) d ⟨k, p⟩ ∈
        Set.range ((simplicialJoinInl F (Δ[0] : SSet.{u})).app d) ↔
      (augmentedOrdinalCutBlocks (WithInitial.of d.unop) k).2 = WithInitial.star := by
  let E := ⊥_ SSet.{u}
  let _ : IsIso (simplicialJoinInl F E) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial F
  have hfac : simplicialJoinInl F (Δ[0] : SSet.{u}) =
      simplicialJoinInl F E ≫
        simplicialJoinBifunctor.map (𝟙 F ×ₘ initial.to (Δ[0] : SSet.{u})) := by
    have h := simplicialJoinInl_naturality (𝟙 F) (initial.to (Δ[0] : SSet.{u}))
    rw [Category.id_comp] at h
    exact h.symm
  have hrange : Set.range ((simplicialJoinInl F (Δ[0] : SSet.{u})).app d) =
      Set.range ((simplicialJoinBifunctor.map (𝟙 F ×ₘ initial.to (Δ[0] : SSet.{u}))).app d) := by
    rw [hfac]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(simplicialJoinInl F E).app d a, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨(inv (simplicialJoinInl F E)).app d b, ?_⟩
      change (simplicialJoinBifunctor.map (𝟙 F ×ₘ initial.to (Δ[0] : SSet.{u}))).app d
        (((inv (simplicialJoinInl F E) ≫ simplicialJoinInl F E).app d) b) = _
      rw [IsIso.inv_hom_id]; rfl
  rw [hrange, simplicialJoin_map_mem_range_iff]
  constructor
  · rintro ⟨_, h2⟩
    rcases hB : (augmentedOrdinalCutBlocks (WithInitial.of d.unop) k).2 with m | _
    · exfalso
      obtain ⟨e, _⟩ := h2
      rw [hB] at e
      exact ((Types.initial_iff_empty _).1
        ⟨IsInitial.isInitialObj ((evaluation _ _).obj (op m)) _
          (initialIsInitial (C := SSet.{u}))⟩).elim e
    · rfl
  · intro hstar
    exact ⟨⟨p.1, by rw [CategoryTheory.Functor.map_id]; rfl⟩,
      terminalAugmentation_mem_range_of_eq_star _ (congrArg op hstar) p.2⟩

private theorem mem_range_rightConePoint_iff (F : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1))
    (p : simplicialJoinCutTerms F (Δ[0] : SSet.{u}) d k) :
    simplicialJoinDegreeEquiv F (Δ[0] : SSet.{u}) d ⟨k, p⟩ ∈
        Set.range ((simplicialJoinInr F (Δ[0] : SSet.{u})).app d) ↔
      (augmentedOrdinalCutBlocks (WithInitial.of d.unop) k).1 = WithInitial.star := by
  let E := ⊥_ SSet.{u}
  let _ : IsIso (simplicialJoinInr E (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial (Δ[0] : SSet.{u})
  have hfac : simplicialJoinInr F (Δ[0] : SSet.{u}) =
      simplicialJoinInr E (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (initial.to F ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    have h := simplicialJoinInr_naturality (initial.to F) (𝟙 (Δ[0] : SSet.{u}))
    rw [Category.id_comp] at h
    exact h.symm
  have hrange : Set.range ((simplicialJoinInr F (Δ[0] : SSet.{u})).app d) =
      Set.range ((simplicialJoinBifunctor.map (initial.to F ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app d) := by
    rw [hfac]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(simplicialJoinInr E (Δ[0] : SSet.{u})).app d a, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨(inv (simplicialJoinInr E (Δ[0] : SSet.{u}))).app d b, ?_⟩
      change (simplicialJoinBifunctor.map (initial.to F ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app d
        (((inv (simplicialJoinInr E (Δ[0] : SSet.{u})) ≫ simplicialJoinInr E (Δ[0] : SSet.{u})).app d) b) = _
      rw [IsIso.inv_hom_id]; rfl
  rw [hrange, simplicialJoin_map_mem_range_iff]
  constructor
  · rintro ⟨h1, _⟩
    rcases hB : (augmentedOrdinalCutBlocks (WithInitial.of d.unop) k).1 with m | _
    · exfalso
      obtain ⟨e, _⟩ := h1
      rw [hB] at e
      exact ((Types.initial_iff_empty _).1
        ⟨IsInitial.isInitialObj ((evaluation _ _).obj (op m)) _
          (initialIsInitial (C := SSet.{u}))⟩).elim e
    · rfl
  · intro hstar
    exact ⟨terminalAugmentation_mem_range_of_eq_star _ (congrArg op hstar) p.1,
      ⟨p.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩

/-- `directedSuspensionMap` preserves monomorphisms. -/
private theorem directedSuspensionMap_mono {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (directedSuspensionMap f) := by
  have hconeMono : Mono (simplicialRightConeFunctor.map f) :=
    simplicialJoin_map_mono f (𝟙 (Δ[0] : SSet.{u}))
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y hxy
  apply (directedSuspensionObjEquiv A d).injective
  have hpull (c : (simplicialRightCone A).obj d) :
      (simplicialRightConeFunctor.map f).app d c ∈
          Set.range ((simplicialRightConeDiagram.app B).app d) ↔
        c ∈ Set.range ((simplicialRightConeDiagram.app A).app d) := by
    obtain ⟨⟨k, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv A (Δ[0] : SSet.{u}) d).surjective c
    change (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app d
        (simplicialJoinDegreeEquiv A (Δ[0] : SSet.{u}) d ⟨k, p⟩) ∈
        Set.range ((simplicialJoinInl B (Δ[0] : SSet.{u})).app d) ↔
      simplicialJoinDegreeEquiv A (Δ[0] : SSet.{u}) d ⟨k, p⟩ ∈
        Set.range ((simplicialJoinInl A (Δ[0] : SSet.{u})).app d)
    rw [simplicialJoinDegreeEquiv_map, mem_range_rightConeDiagram_iff, mem_range_rightConeDiagram_iff]
  have hnat (z : (directedSuspension A).obj d) :
      directedSuspensionObjEquiv B d ((directedSuspensionMap f).app d z) =
        match directedSuspensionObjEquiv A d z with
        | none => none
        | some ⟨c, hc⟩ => some ⟨(simplicialRightConeFunctor.map f).app d c,
            fun hmem ↦ hc ((hpull c).1 hmem)⟩ := by
    obtain ⟨w, rfl⟩ := (directedSuspensionObjEquiv A d).symm.surjective z
    rw [Equiv.apply_symm_apply]
    rcases w with _ | ⟨c, hc⟩
    · have hpt : (directedSuspensionObjEquiv A d).symm none =
          (pushout.inr (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A)).app d
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
        apply (directedSuspensionObjEquiv A d).injective
        rw [Equiv.apply_symm_apply, directedSuspensionObjEquiv_inr]
      rw [hpt]
      have hmap : ((pushout.inr (simplicialRightConeDiagram.app A)
          (stdSimplex.isTerminalObj₀.from A) ≫ directedSuspensionMap f).app d)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) =
          (pushout.inr (simplicialRightConeDiagram.app B) (stdSimplex.isTerminalObj₀.from B)).app d
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
        simp [directedSuspensionMap]
      exact (congrArg (directedSuspensionObjEquiv B d) hmap).trans (directedSuspensionObjEquiv_inr B d _)
    · have hpt : (directedSuspensionObjEquiv A d).symm (some ⟨c, hc⟩) =
          (pushout.inl (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A)).app d c := by
        apply (directedSuspensionObjEquiv A d).injective
        rw [Equiv.apply_symm_apply, directedSuspensionObjEquiv_inl, dite_eq_right hc]
      rw [hpt]
      have hmap : ((pushout.inl (simplicialRightConeDiagram.app A)
          (stdSimplex.isTerminalObj₀.from A) ≫ directedSuspensionMap f).app d) c =
          (pushout.inl (simplicialRightConeDiagram.app B) (stdSimplex.isTerminalObj₀.from B)).app d
            ((simplicialRightConeFunctor.map f).app d c) := by
        simp [directedSuspensionMap]
      rw [show (directedSuspensionMap f).app d
          ((pushout.inl (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A)).app d c) =
          ((pushout.inl (simplicialRightConeDiagram.app A) (stdSimplex.isTerminalObj₀.from A) ≫
            directedSuspensionMap f).app d) c from rfl, hmap,
        directedSuspensionObjEquiv_inl, dite_eq_right (fun hmem ↦ hc ((hpull c).1 hmem))]
  have h' := congrArg (directedSuspensionObjEquiv B d) hxy
  rw [hnat x, hnat y] at h'
  rcases hx : directedSuspensionObjEquiv A d x with _ | ⟨cx, hcx⟩ <;>
    rcases hy : directedSuspensionObjEquiv A d y with _ | ⟨cy, hcy⟩
  · rfl
  · rw [hx, hy] at h'; cases h'
  · rw [hx, hy] at h'; cases h'
  · rw [hx, hy] at h'
    have hce : (simplicialRightConeFunctor.map f).app d cx =
        (simplicialRightConeFunctor.map f).app d cy := congrArg Subtype.val (Option.some.inj h')
    have hxy' : cx = cy := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hconeMono d) hce
    subst hxy'
    rfl

/-- Canonical isomorphism `Δ⁰ ⋆ Δ⁰ ⟶ Δ¹` typed at `simplicialRightCone Δ⁰`. -/
def joinZeroZeroToOne : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  (simplicialJoinStdIso 0 0).hom

/-- Canonical projection `directedSuspension F ⟶ Δ[1]` sending the collapsed base `F` to `0`
and the cone vertex to `1`. -/
def directedSuspensionProj (F : SSet.{u}) : directedSuspension F ⟶ (Δ[1] : SSet.{u}) :=
  pushout.desc
    (simplicialRightConeFunctor.map (stdSimplex.isTerminalObj₀.from F) ≫ joinZeroZeroToOne)
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (by
      have hnat : simplicialRightConeDiagram.app F ≫
          simplicialRightConeFunctor.map (stdSimplex.isTerminalObj₀.from F) =
          stdSimplex.isTerminalObj₀.from F ≫ simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) :=
        (simplicialRightConeDiagram.naturality (stdSimplex.isTerminalObj₀.from F)).symm
      rw [← Category.assoc, hnat, Category.assoc]
      congr 1
      change simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = _
      rw [simplicialJoinStdIso_inl 0 0]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.obj₀Equiv.injective
      rfl)

@[reassoc (attr := simp)]
theorem directedSuspensionMap_proj {F G : SSet.{u}} (f : F ⟶ G) :
    directedSuspensionMap f ≫ directedSuspensionProj G = directedSuspensionProj F := by
  apply pushout.hom_ext
  · rw [← Category.assoc]
    have hl : pushout.inl (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F) ≫
        directedSuspensionMap f =
        simplicialRightConeFunctor.map f ≫
          pushout.inl (simplicialRightConeDiagram.app G) (stdSimplex.isTerminalObj₀.from G) := by
      simp [directedSuspensionMap]
    rw [hl, Category.assoc]
    change simplicialRightConeFunctor.map f ≫
        (pushout.inl _ _ ≫ pushout.desc _ _ _) =
      pushout.inl _ _ ≫ pushout.desc _ _ _
    rw [pushout.inl_desc, pushout.inl_desc, ← Category.assoc, ← simplicialRightConeFunctor.map_comp,
      stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from G)
        (stdSimplex.isTerminalObj₀.from F)]
  · rw [← Category.assoc]
    have hr : pushout.inr (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F) ≫
        directedSuspensionMap f =
        pushout.inr (simplicialRightConeDiagram.app G) (stdSimplex.isTerminalObj₀.from G) := by
      simp [directedSuspensionMap]
    rw [hr]
    change pushout.inr _ _ ≫ pushout.desc _ _ _ = pushout.inr _ _ ≫ pushout.desc _ _ _
    rw [pushout.inr_desc, pushout.inr_desc]

private theorem simplicialJoinStdIso_zero_zero_const_iff (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1))
    (p : simplicialJoinCutTerms (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) d k) :
    ((simplicialJoinStdIso 0 0).hom.app d
        (simplicialJoinDegreeEquiv (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) d ⟨k, p⟩) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) ↔
      (augmentedOrdinalCutBlocks (WithInitial.of d.unop) k).2 = WithInitial.star) ∧
    ((simplicialJoinStdIso 0 0).hom.app d
        (simplicialJoinDegreeEquiv (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) d ⟨k, p⟩) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) ↔
      (augmentedOrdinalCutBlocks (WithInitial.of d.unop) k).1 = WithInitial.star) := by
  have h0 : simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) ≫ (simplicialJoinStdIso 0 0).hom =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    change simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = _
    rw [simplicialJoinStdIso_inl 0 0]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  have h1 : simplicialRightConePoint.app (Δ[0] : SSet.{u}) ≫ (simplicialJoinStdIso 0 0).hom =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = _
    rw [simplicialJoinStdIso_inr 0 0]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  let pt0 : (Δ[0] : SSet.{u}).obj d :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
  have huniq : ∀ u : (Δ[0] : SSet.{u}).obj d, u = pt0 := fun u ↦ by
    apply SSet.stdSimplex.objEquiv.injective; exact Subsingleton.elim _ _
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (simplicialJoinStdIso.{u} 0 0).hom) d)
  constructor
  · rw [← mem_range_rightConeDiagram_iff (Δ[0] : SSet.{u}) d k p]
    constructor
    · intro h
      refine ⟨pt0, hinj ?_⟩
      change ((simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso 0 0).hom).app d) pt0 = _
      rw [h0, h]
      rfl
    · rintro ⟨u, hu⟩
      rw [huniq u] at hu
      rw [← hu]
      exact ConcreteCategory.congr_hom (congr_app h0 d) pt0
  · rw [← mem_range_rightConePoint_iff (Δ[0] : SSet.{u}) d k p]
    constructor
    · intro h
      refine ⟨pt0, hinj ?_⟩
      change ((simplicialRightConePoint.app (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso 0 0).hom).app d) pt0 = _
      rw [h1, h]
      rfl
    · rintro ⟨u, hu⟩
      rw [huniq u] at hu
      rw [← hu]
      exact ConcreteCategory.congr_hom (congr_app h1 d) pt0

/-- The `0`-fiber of `directedSuspensionProj F : directedSuspension F ⟶ Δ[1]` is `Δ[0]`. -/
private def directedSuspensionFiberZeroIso (F : SSet.{u}) :
    (Δ[0] : SSet.{u}) ≅ correspondenceFiber (directedSuspensionProj F) 0 := by
  let v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let inrF : (Δ[0] : SSet.{u}) ⟶ directedSuspension F :=
    pushout.inr (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)
  let inlF : simplicialRightCone F ⟶ directedSuspension F :=
    pushout.inl (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)
  have hinr_proj : inrF ≫ directedSuspensionProj F = v₀ :=
    pushout.inr_desc _ _ _
  have hinl_proj : inlF ≫ directedSuspensionProj F =
      simplicialRightConeFunctor.map (stdSimplex.isTerminalObj₀.from F) ≫ joinZeroZeroToOne :=
    pushout.inl_desc _ _ _
  let f : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber (directedSuspensionProj F) 0 :=
    pullback.lift inrF (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp, hinr_proj])
  haveI : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    let pt0 : (Δ[0] : SSet.{u}).obj d :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
    have huniq : ∀ u : (Δ[0] : SSet.{u}).obj d, u = pt0 := fun u ↦ by
      apply SSet.stdSimplex.objEquiv.injective; exact Subsingleton.elim _ _
    refine ⟨fun a b _ ↦ (huniq a).trans (huniq b).symm, fun z ↦ ⟨pt0, ?_⟩⟩
    apply fiberSimplex_ext (directedSuspensionProj F) 0
    apply (directedSuspensionObjEquiv F d).injective
    have hf1 : (pullback.fst (directedSuspensionProj F) v₀).app d (f.app d pt0) = inrF.app d pt0 :=
      sset_comp_app_eq (pullback.lift_fst _ _ _) pt0
    change directedSuspensionObjEquiv F d ((pullback.fst (directedSuspensionProj F) v₀).app d (f.app d pt0)) =
      directedSuspensionObjEquiv F d ((pullback.fst (directedSuspensionProj F) v₀).app d z)
    rw [hf1, directedSuspensionObjEquiv_inr]
    rcases hfz : directedSuspensionObjEquiv F d ((pullback.fst (directedSuspensionProj F) v₀).app d z) with
      _ | ⟨c, hc⟩
    · rfl
    · exfalso
      have hz_eq : (pullback.fst (directedSuspensionProj F) v₀).app d z = inlF.app d c := by
        apply (directedSuspensionObjEquiv F d).injective
        rw [hfz, directedSuspensionObjEquiv_inl, dite_eq_right hc]
      have hcond := pullback_app_eq (f := directedSuspensionProj F) (g := v₀) z
      rw [hz_eq, huniq ((pullback.snd (directedSuspensionProj F) v₀).app d z)] at hcond
      obtain ⟨⟨k, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv F (Δ[0] : SSet.{u}) d).surjective c
      let p' : simplicialJoinCutTerms (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) d k :=
        ((terminalAugmentation.map (stdSimplex.isTerminalObj₀.from F)).app _ p.1,
         (terminalAugmentation.map (𝟙 (Δ[0] : SSet.{u}))).app _ p.2)
      have hproj : (directedSuspensionProj F).app d
          (inlF.app d (simplicialJoinDegreeEquiv F (Δ[0] : SSet.{u}) d ⟨k, p⟩)) =
          (simplicialJoinStdIso 0 0).hom.app d
            (simplicialJoinDegreeEquiv (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) d ⟨k, p'⟩) := by
        rw [sset_comp_app_eq hinl_proj]
        change (simplicialJoinStdIso 0 0).hom.app d
          ((simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from F ×ₘ 𝟙 _)).app d _) = _
        rw [simplicialJoinDegreeEquiv_map]
      rw [hproj] at hcond
      have hstar := (simplicialJoinStdIso_zero_zero_const_iff d k p').1.1 hcond
      exact hc ((mem_range_rightConeDiagram_iff F d k p).2 hstar)
  exact asIso f

/-- The `1`-fiber of `directedSuspensionProj F : directedSuspension F ⟶ Δ[1]` is `Δ[0]`. -/
private def directedSuspensionFiberOneIso (F : SSet.{u}) :
    (Δ[0] : SSet.{u}) ≅ correspondenceFiber (directedSuspensionProj F) 1 := by
  let v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  let inrF : (Δ[0] : SSet.{u}) ⟶ directedSuspension F :=
    pushout.inr (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)
  let inlF : simplicialRightCone F ⟶ directedSuspension F :=
    pushout.inl (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)
  have hinr_proj : inrF ≫ directedSuspensionProj F =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    pushout.inr_desc _ _ _
  have hinl_proj : inlF ≫ directedSuspensionProj F =
      simplicialRightConeFunctor.map (stdSimplex.isTerminalObj₀.from F) ≫ joinZeroZeroToOne :=
    pushout.inl_desc _ _ _
  have hcomp : simplicialRightConePoint.app F ≫ inlF ≫ directedSuspensionProj F = v₁ := by
    rw [hinl_proj, ← Category.assoc]
    have hnat : simplicialRightConePoint.app F ≫
        simplicialRightConeFunctor.map (stdSimplex.isTerminalObj₀.from F) =
        simplicialRightConePoint.app (Δ[0] : SSet.{u}) := by
      have h := (simplicialRightConePoint.naturality (stdSimplex.isTerminalObj₀.from F)).symm
      rw [Functor.const_obj_map] at h
      exact h.trans (Category.id_comp _)
    rw [hnat]
    change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = v₁
    rw [simplicialJoinStdIso_inr 0 0]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  let f : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber (directedSuspensionProj F) 1 :=
    pullback.lift (simplicialRightConePoint.app F ≫ inlF) (𝟙 (Δ[0] : SSet.{u}))
      (by rw [Category.id_comp, Category.assoc, hcomp])
  haveI : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    let pt0 : (Δ[0] : SSet.{u}).obj d :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
    have huniq : ∀ u : (Δ[0] : SSet.{u}).obj d, u = pt0 := fun u ↦ by
      apply SSet.stdSimplex.objEquiv.injective; exact Subsingleton.elim _ _
    refine ⟨fun a b _ ↦ (huniq a).trans (huniq b).symm, fun z ↦ ⟨pt0, ?_⟩⟩
    apply fiberSimplex_ext (directedSuspensionProj F) 1
    change (pullback.fst (directedSuspensionProj F) v₁).app d (f.app d pt0) =
      (pullback.fst (directedSuspensionProj F) v₁).app d z
    have hf1 : (pullback.fst (directedSuspensionProj F) v₁).app d (f.app d pt0) =
        inlF.app d ((simplicialRightConePoint.app F).app d pt0) :=
      sset_comp_app_eq (pullback.lift_fst _ _ _) pt0
    rw [hf1]
    have hcond := pullback_app_eq (f := directedSuspensionProj F) (g := v₁) z
    rw [huniq ((pullback.snd (directedSuspensionProj F) v₁).app d z)] at hcond
    rcases hfz : directedSuspensionObjEquiv F d ((pullback.fst (directedSuspensionProj F) v₁).app d z) with
      _ | ⟨c, hc⟩
    · exfalso
      have hz_eq : (pullback.fst (directedSuspensionProj F) v₁).app d z = inrF.app d pt0 := by
        apply (directedSuspensionObjEquiv F d).injective
        rw [hfz, directedSuspensionObjEquiv_inr]
      rw [hz_eq, sset_comp_app_eq hinr_proj] at hcond
      have hne := congrArg (fun s ↦ (stdSimplex.objEquiv s).toOrderHom 0) hcond
      exact (by decide : (0 : Fin 2) ≠ 1) hne
    · have hz_eq : (pullback.fst (directedSuspensionProj F) v₁).app d z = inlF.app d c := by
        apply (directedSuspensionObjEquiv F d).injective
        rw [hfz, directedSuspensionObjEquiv_inl, dite_eq_right hc]
      rw [hz_eq] at hcond ⊢
      obtain ⟨⟨k, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv F (Δ[0] : SSet.{u}) d).surjective c
      let p' : simplicialJoinCutTerms (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) d k :=
        ((terminalAugmentation.map (stdSimplex.isTerminalObj₀.from F)).app _ p.1,
         (terminalAugmentation.map (𝟙 (Δ[0] : SSet.{u}))).app _ p.2)
      have hproj : (directedSuspensionProj F).app d
          (inlF.app d (simplicialJoinDegreeEquiv F (Δ[0] : SSet.{u}) d ⟨k, p⟩)) =
          (simplicialJoinStdIso 0 0).hom.app d
            (simplicialJoinDegreeEquiv (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) d ⟨k, p'⟩) := by
        rw [sset_comp_app_eq hinl_proj]
        change (simplicialJoinStdIso 0 0).hom.app d
          ((simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from F ×ₘ 𝟙 _)).app d _) = _
        rw [simplicialJoinDegreeEquiv_map]
      rw [hproj] at hcond
      have hstar := (simplicialJoinStdIso_zero_zero_const_iff d k p').2.1 hcond
      obtain ⟨u, hu⟩ := (mem_range_rightConePoint_iff F d k p).2 hstar
      rw [huniq u] at hu
      exact congrArg (inlF.app d) hu
  exact asIso f

/-! ### Coherent realization of any two-vertex simplicial set over `Δ[1]` -/

private theorem subsingleton_thickZero : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) :=
  ⟨fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ↦ by
    congr
    have ha := a.isLt
    have hb := b.isLt
    simp only [SimplexCategory.len_mk] at ha hb
    exact Fin.ext (by omega)⟩

/-- `cosimplicialThickening.obj ⦋0⦌` has a unique object and terminal endomorphism simplicial set. -/
private theorem isIso_toUnit_thickZero (a b : cosimplicialThickening.{u}.obj ⦋0⦌) :
    IsIso (toUnit (a ⟶[SSet.{u}] b)) := by
  let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
  have hsub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton ((a ⟶[SSet.{u}] b).obj d) := fun d ↦ by
    rw [SimplicialThickening.Hom_def]
    refine ⟨fun f g ↦ CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦
      InducedCategory.hom_ext (Subsingleton.elim _ _))⟩
    apply SimplicialThickening.Path.ext
    ext k
    have ha : a.as = k := congrArg SimplicialThickening.as (Subsingleton.elim a ⟨k⟩)
    exact iff_of_true (ha ▸ (f.obj i).left) (ha ▸ (g.obj i).left)
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ?_⟩
  have hpath : SimplicialThickening.Path a.as b.as :=
    { I := {a.as}
      left := Set.mem_singleton _
      right := by rw [congrArg SimplicialThickening.as (Subsingleton.elim a b)]; exact Set.mem_singleton _
      left_le := fun k hk ↦ by rw [Set.mem_singleton_iff.1 hk]
      le_right := fun k hk ↦ by
        rw [Set.mem_singleton_iff.1 hk, congrArg SimplicialThickening.as (Subsingleton.elim a b)] }
  have : Subsingleton ((𝟙_ SSet.{u}).obj d) := ⟨fun _ _ ↦ rfl⟩
  refine ⟨(CategoryTheory.Functor.const _).obj hpath, Subsingleton.elim _ _⟩

/-- Given `p : X ⟶ Δ[1]` whose `0`- and `1`-fibers are both `≅ Δ[0]`, the coherent realization
`C[X]` has a unique object `source` over `0`, a unique object `target` over `1`, terminal
endomorphisms, and empty backward homs, hence is canonically isomorphic to `walkingArrow (Hom(source, target))`. -/
private def twoVertexSource {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₀ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 0) : coherentRealization.obj X :=
  ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌ ≫
      coherentRealization.map e₀.hom ≫ (realizeFiberZeroIso p).hom).obj ⟨⟨0⟩⟩).1

private def twoVertexTarget {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₁ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 1) : coherentRealization.obj X :=
  ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌ ≫
      coherentRealization.map e₁.hom ≫ (realizeFiberOneIso p).hom).obj ⟨⟨0⟩⟩).1

private theorem twoVertexSource_over {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₀ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 0) :
    ((overInterval p).obj (twoVertexSource p e₀)).down = 0 :=
  ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌ ≫
      coherentRealization.map e₀.hom ≫ (realizeFiberZeroIso p).hom).obj ⟨⟨0⟩⟩).2

private theorem twoVertexTarget_over {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₁ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 1) :
    ((overInterval p).obj (twoVertexTarget p e₁)).down = 1 :=
  ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌ ≫
      coherentRealization.map e₁.hom ≫ (realizeFiberOneIso p).hom).obj ⟨⟨0⟩⟩).2

private theorem eq_twoVertexSource_of_over_zero {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₀ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 0) {z : coherentRealization.obj X}
    (hz : ((overInterval p).obj z).down = 0) : z = twoVertexSource p e₀ := by
  let iso₀ : cosimplicialThickening.{u}.obj ⦋0⦌ ≅ fiberCat (overInterval p) 0 :=
    (coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).symm ≪≫
      coherentRealization.mapIso e₀ ≪≫ realizeFiberZeroIso p
  let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
  have hobj : (⟨z, hz⟩ : fiberCat (overInterval p) 0) = iso₀.hom.obj ⟨⟨0⟩⟩ := by
    have h1 : iso₀.hom.obj (iso₀.inv.obj ⟨z, hz⟩) = ⟨z, hz⟩ :=
      congrArg (fun F : fiberCat (overInterval p) 0 ⟶ fiberCat (overInterval p) 0 ↦ F.obj ⟨z, hz⟩)
        iso₀.inv_hom_id
    rw [← h1]
    exact congrArg iso₀.hom.obj (Subsingleton.elim _ _)
  exact congrArg Subtype.val hobj

private theorem eq_twoVertexTarget_of_over_one {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₁ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 1) {z : coherentRealization.obj X}
    (hz : ((overInterval p).obj z).down = 1) : z = twoVertexTarget p e₁ := by
  let iso₁ : cosimplicialThickening.{u}.obj ⦋0⦌ ≅ fiberCat (overInterval p) 1 :=
    (coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).symm ≪≫
      coherentRealization.mapIso e₁ ≪≫ realizeFiberOneIso p
  let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
  have hobj : (⟨z, hz⟩ : fiberCat (overInterval p) 1) = iso₁.hom.obj ⟨⟨0⟩⟩ := by
    have h1 : iso₁.hom.obj (iso₁.inv.obj ⟨z, hz⟩) = ⟨z, hz⟩ :=
      congrArg (fun F : fiberCat (overInterval p) 1 ⟶ fiberCat (overInterval p) 1 ↦ F.obj ⟨z, hz⟩)
        iso₁.inv_hom_id
    rw [← h1]
    exact congrArg iso₁.hom.obj (Subsingleton.elim _ _)
  exact congrArg Subtype.val hobj

private theorem isIso_hom_map_of_iso {C D : SmallSimplicialCategory.{u}} (e : C ≅ D) (a b : C) :
    IsIso (e.hom.map a b) := by
  have hsub1 : e.inv.obj (e.hom.obj a) = a :=
    congrArg (fun F : C ⟶ C ↦ F.obj a) e.hom_inv_id
  have hsub2 : e.inv.obj (e.hom.obj b) = b :=
    congrArg (fun F : C ⟶ C ↦ F.obj b) e.hom_inv_id
  let invM : (e.hom.obj a ⟶[SSet.{u}] e.hom.obj b) ⟶ (a ⟶[SSet.{u}] b) :=
    e.inv.map (e.hom.obj a) (e.hom.obj b) ≫ eqToHom (by rw [hsub1, hsub2])
  refine ⟨⟨invM, ?_, ?_⟩⟩
  · have h := enrichedFunctor_congr_map e.hom_inv_id a b
    change (e.hom.map a b ≫ e.inv.map (e.hom.obj a) (e.hom.obj b)) ≫ eqToHom _ = 𝟙 _ at h
    simpa only [invM, Category.assoc] using h
  · have h := enrichedFunctor_congr_map e.inv_hom_id (e.hom.obj a) (e.hom.obj b)
    change (e.inv.map (e.hom.obj a) (e.hom.obj b) ≫
      e.hom.map (e.inv.obj (e.hom.obj a)) (e.inv.obj (e.hom.obj b))) ≫ eqToHom _ = 𝟙 _ at h
    have htr : ∀ {a' b' : C} (ha : a' = a) (hb : b' = b)
        (g : (e.hom.obj a ⟶[SSet.{u}] e.hom.obj b) ⟶ (a' ⟶[SSet.{u}] b'))
        (hg : (g ≫ e.hom.map a' b') ≫ eqToHom (by rw [ha, hb]) = 𝟙 _),
        (g ≫ eqToHom (by rw [ha, hb])) ≫ e.hom.map a b = 𝟙 _ := by
      rintro a' b' rfl rfl g hg
      simpa only [eqToHom_refl, Category.comp_id] using hg
    exact htr hsub1 hsub2 (e.inv.map (e.hom.obj a) (e.hom.obj b)) h

private theorem isIso_toUnit_twoVertexSource {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₀ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 0) :
    IsIso (toUnit (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexSource p e₀)) := by
  let iso₀ : cosimplicialThickening.{u}.obj ⦋0⦌ ≅ fiberCat (overInterval p) 0 :=
    (coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).symm ≪≫
      coherentRealization.mapIso e₀ ≪≫ realizeFiberZeroIso p
  let m : (⟨⟨0⟩⟩ ⟶[SSet.{u}] (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌)) ⟶
      (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexSource p e₀) :=
    iso₀.hom.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
  have : IsIso m := isIso_hom_map_of_iso iso₀ ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
  have : IsIso (toUnit (⟨⟨0⟩⟩ ⟶[SSet.{u}] (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌))) :=
    isIso_toUnit_thickZero ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
  have hcomp : m ≫ toUnit (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexSource p e₀) = toUnit _ :=
    toUnit_unique _ _
  have : IsIso (m ≫ toUnit (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexSource p e₀)) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_left m (toUnit _)

private theorem isIso_toUnit_twoVertexTarget {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₁ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 1) :
    IsIso (toUnit (twoVertexTarget p e₁ ⟶[SSet.{u}] twoVertexTarget p e₁)) := by
  let iso₁ : cosimplicialThickening.{u}.obj ⦋0⦌ ≅ fiberCat (overInterval p) 1 :=
    (coherentRealizationStdSimplexIso.{u}.app ⦋0⦌).symm ≪≫
      coherentRealization.mapIso e₁ ≪≫ realizeFiberOneIso p
  let m : (⟨⟨0⟩⟩ ⟶[SSet.{u}] (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌)) ⟶
      (twoVertexTarget p e₁ ⟶[SSet.{u}] twoVertexTarget p e₁) :=
    iso₁.hom.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
  have : IsIso m := isIso_hom_map_of_iso iso₁ ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
  have : IsIso (toUnit (⟨⟨0⟩⟩ ⟶[SSet.{u}] (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌))) :=
    isIso_toUnit_thickZero ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
  have hcomp : m ≫ toUnit (twoVertexTarget p e₁ ⟶[SSet.{u}] twoVertexTarget p e₁) = toUnit _ :=
    toUnit_unique _ _
  have : IsIso (m ≫ toUnit (twoVertexTarget p e₁ ⟶[SSet.{u}] twoVertexTarget p e₁)) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_left m (toUnit _)

/-- Any simplicial category with strictly two objects `y ≠ x`, terminal endomorphisms, and
initial backward Hom is strictly isomorphic to `walkingArrow (y ⟶ x)`. -/
private def walkingArrowIsoOfTwoObjects {C : SmallSimplicialCategory.{u}} (y x : C)
    (hne : y ≠ x) (htwo : ∀ z : C, z = y ∨ z = x)
    (hEndY : IsIso (toUnit (y ⟶[SSet.{u}] y)))
    (hEndX : IsIso (toUnit (x ⟶[SSet.{u}] x)))
    (hBack : IsInitial (x ⟶[SSet.{u}] y)) :
    walkingArrow.{u} (y ⟶[SSet.{u}] x) ≅ C := by
  let H := y ⟶[SSet.{u}] x
  have hy_id : IsIso (eId SSet.{u} y) := by
    have h : eId SSet.{u} y ≫ toUnit (y ⟶[SSet.{u}] y) = 𝟙 (𝟙_ SSet.{u}) := toUnit_unique _ _
    have : IsIso (eId SSet.{u} y ≫ toUnit (y ⟶[SSet.{u}] y)) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right (eId SSet.{u} y) (toUnit _)
  have hx_id : IsIso (eId SSet.{u} x) := by
    have h : eId SSet.{u} x ≫ toUnit (x ⟶[SSet.{u}] x) = 𝟙 (𝟙_ SSet.{u}) := toUnit_unique _ _
    have : IsIso (eId SSet.{u} x ≫ toUnit (x ⟶[SSet.{u}] x)) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right (eId SSet.{u} x) (toUnit _)
  let homF : walkingArrow.{u} H ⟶ C := WalkingArrow.desc H y x (𝟙 H)
  let invObj (z : C) : Obj.{u} H := if z = y then .source else .target
  have hinvY : invObj y = .source := by simp [invObj]
  have hinvX : invObj x = .target := by simp [invObj, hne.symm]
  have hEqY {z : C} (h : invObj z = .source) : z = y := by
    by_contra h'
    have : invObj z = .target := by simp [invObj, h']
    rw [h] at this; cases this
  have hEqX {z : C} (h : invObj z = .target) : z = x := by
    rcases htwo z with rfl | rfl
    · rw [hinvY] at h; cases h
    · rfl
  let invMapAux (a b : C) (u v : Obj.{u} H) (hu : invObj a = u) (hv : invObj b = v) :
      (a ⟶[SSet.{u}] b) ⟶ (u ⟶[SSet.{u}] v) :=
    match u, v, hu, hv with
    | .source, .source, _, _ => toUnit _
    | .source, .target, ha, hb => eqToHom (by rw [hEqY ha, hEqX hb]; rfl)
    | .target, .source, ha, hb => (hEqX ha ▸ hEqY hb ▸ hBack).to _
    | .target, .target, _, _ => toUnit _
  let invMap (a b : C) : (a ⟶[SSet.{u}] b) ⟶ (invObj a ⟶[SSet.{u}] invObj b) :=
    invMapAux a b (invObj a) (invObj b) rfl rfl
  have hinvMap_yx : invMap y x = eqToHom (by rw [hinvY, hinvX]; rfl) := by
    have haux : ∀ (u v : Obj.{u} H) (hu : invObj y = u) (hv : invObj x = v)
        (hu' : u = .source) (hv' : v = .target),
        invMapAux y x u v hu hv = eqToHom (by rw [hu', hv']; rfl) := by
      rintro _ _ hu hv rfl rfl
      rfl
    exact haux (invObj y) (invObj x) rfl rfl hinvY hinvX
  have htoUnit_eq {A : SSet.{u}} {u : Obj.{u} H} (f g : A ⟶ (u ⟶[SSet.{u}] u)) : f = g := by
    cases u <;> exact toUnit_unique f g
  let invF : C ⟶ walkingArrow.{u} H :=
    { obj := invObj
      map := invMap
      map_id := fun a ↦ htoUnit_eq _ _
      map_comp := fun a b c ↦ by
        rcases htwo a with ha | ha <;> rcases htwo b with hb | hb <;>
          rcases htwo c with hc | hc
        · subst a b c; exact htoUnit_eq _ _
        · subst a b c
          have : IsIso (eId SSet.{u} y ⊗ₘ 𝟙 H) := inferInstance
          apply (cancel_epi (eId SSet.{u} y ⊗ₘ 𝟙 H)).1
          have hid : (eId SSet.{u} y ⊗ₘ 𝟙 H) ≫ eComp SSet.{u} y y x = (λ_ H).hom := by
            rw [tensorHom_id]
            have h := e_id_comp SSet.{u} y x
            rw [Iso.inv_comp_eq, Category.comp_id] at h
            exact h
          rw [← Category.assoc, hid, ← Category.assoc, tensorHom_comp_tensorHom,
            Category.id_comp]
          have hmyy : eId SSet.{u} y ≫ invMap y y = eId SSet.{u} (invObj y) := htoUnit_eq _ _
          rw [hmyy, hinvMap_yx]
          have haux : ∀ (u v : Obj.{u} H) (hu : u = .source) (hv : v = .target),
              (λ_ H).hom ≫ eqToHom (by rw [hu, hv]; rfl) =
                (eId SSet.{u} u ⊗ₘ eqToHom (by rw [hu, hv]; rfl)) ≫ eComp SSet.{u} u u v := by
            rintro _ _ rfl rfl
            rw [eqToHom_refl, Category.comp_id, tensorHom_id]
            have h := e_id_comp SSet.{u} (C := walkingArrow.{u} H) Obj.source Obj.target
            rw [Iso.inv_comp_eq, Category.comp_id] at h
            exact h.symm
          exact haux (invObj y) (invObj x) hinvY hinvX
        · subst a b c; exact (IsInitial.isInitialObj (tensorLeft _) _ hBack).hom_ext _ _
        · subst a b c
          have : IsIso (𝟙 H ⊗ₘ eId SSet.{u} x) := inferInstance
          apply (cancel_epi (𝟙 H ⊗ₘ eId SSet.{u} x)).1
          have hid : (𝟙 H ⊗ₘ eId SSet.{u} x) ≫ eComp SSet.{u} y x x = (ρ_ H).hom := by
            rw [id_tensorHom]
            have h := e_comp_id SSet.{u} y x
            rw [Iso.inv_comp_eq, Category.comp_id] at h
            exact h
          rw [← Category.assoc, hid, ← Category.assoc, tensorHom_comp_tensorHom,
            Category.id_comp]
          have hmxx : eId SSet.{u} x ≫ invMap x x = eId SSet.{u} (invObj x) := htoUnit_eq _ _
          rw [hmxx, hinvMap_yx]
          have haux : ∀ (u v : Obj.{u} H) (hu : u = .source) (hv : v = .target),
              (ρ_ H).hom ≫ eqToHom (by rw [hu, hv]; rfl) =
                (eqToHom (by rw [hu, hv]; rfl) ⊗ₘ eId SSet.{u} v) ≫ eComp SSet.{u} u v v := by
            rintro _ _ rfl rfl
            rw [eqToHom_refl, Category.comp_id, id_tensorHom]
            have h := e_comp_id SSet.{u} (C := walkingArrow.{u} H) Obj.source Obj.target
            rw [Iso.inv_comp_eq, Category.comp_id] at h
            exact h.symm
          exact haux (invObj y) (invObj x) hinvY hinvX
        · subst a b c; exact (IsInitial.isInitialObj (tensorRight _) _ hBack).hom_ext _ _
        · subst a b c; exact (IsInitial.isInitialObj (tensorRight _) _ hBack).hom_ext _ _
        · subst a b c; exact (IsInitial.isInitialObj (tensorLeft _) _ hBack).hom_ext _ _
        · subst a b c; exact htoUnit_eq _ _ }
  refine
    { hom := homF
      inv := invF
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply WalkingArrow.ext H hinvY hinvX
    change (𝟙 H ≫ invMap y x) ≫ eqToHom _ = 𝟙 H
    rw [Category.id_comp, hinvMap_yx, eqToHom_trans, eqToHom_refl]
  · refine EnrichedFunctor.ext _ (fun z ↦ ?_) (fun a b ↦ ?_)
    · change homF.obj (invObj z) = z
      rcases htwo z with hz | hz
      · subst z; rw [hinvY]; rfl
      · subst z; rw [hinvX]; rfl
    · change (invMap a b ≫ homF.map (invObj a) (invObj b)) ≫ eqToHom _ = 𝟙 (a ⟶[SSet.{u}] b)
      rcases htwo a with ha | ha <;> rcases htwo b with hb | hb
      · subst a b
        rw [← cancel_mono (toUnit (y ⟶[SSet.{u}] y))]
        exact toUnit_unique _ _
      · subst a b
        rw [hinvMap_yx]
        have haux : ∀ (u v : Obj.{u} H) (hu : u = .source) (hv : v = .target),
            (eqToHom (by rw [hu, hv]; rfl) ≫ homF.map u v) ≫
              eqToHom (by rw [hu, hv]; rfl) = 𝟙 H := by
          rintro _ _ rfl rfl
          simp [homF, WalkingArrow.desc]
        exact haux (invObj y) (invObj x) hinvY hinvX
      · subst a b; exact hBack.hom_ext _ _
      · subst a b
        rw [← cancel_mono (toUnit (x ⟶[SSet.{u}] x))]
        exact toUnit_unique _ _

/-- Any `p : X ⟶ Δ[1]` whose `0`- and `1`-fibers are `≅ Δ[0]` has coherent realization
canonically isomorphic to `walkingArrow (twoVertexSource ⟶ twoVertexTarget)`. -/
private def coherentRealizationIsoWalkingArrow {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u}))
    (e₀ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 0)
    (e₁ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 1) :
    walkingArrow.{u} (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁) ≅
      coherentRealization.obj X :=
  walkingArrowIsoOfTwoObjects (twoVertexSource p e₀) (twoVertexTarget p e₁)
    (fun h ↦ by
      have h0 := twoVertexSource_over p e₀
      have h1 := twoVertexTarget_over p e₁
      rw [h, h1] at h0
      exact (by decide : (1 : Fin 2) ≠ 0) h0)
    (fun z ↦ by
      have hz := ((overInterval p).obj z).down.isLt
      rcases hv : ((overInterval p).obj z).down with ⟨v, hv'⟩
      match v, hv' with
      | 0, _ => exact Or.inl (eq_twoVertexSource_of_over_zero p e₀ hv)
      | 1, _ => exact Or.inr (eq_twoVertexTarget_of_over_one p e₁ hv))
    (isIso_toUnit_twoVertexSource p e₀)
    (isIso_toUnit_twoVertexTarget p e₁)
    (Subcomplex.isInitialBot.ofIso
      (backwardHomIsoEmpty (overInterval p) (twoVertexTarget_over p e₁) (twoVertexSource_over p e₀)).symm)

/-! ### The forward Hom functor `H(F) = Hom_{C[Σ_cat(F)]}(y, x)` and `H(F) ⟶ F` -/

/-- The surviving forward mapping simplicial set of `C[directedSuspension F]`. -/
private def forwardHom (F : SSet.{u}) : SSet.{u} :=
  twoVertexSource (directedSuspensionProj F) (directedSuspensionFiberZeroIso F) ⟶[SSet.{u}]
    twoVertexTarget (directedSuspensionProj F) (directedSuspensionFiberOneIso F)

/-- Canonical isomorphism `walkingArrow (forwardHom F) ≅ C[directedSuspension F]`. -/
private def coherentRealizationDirectedSuspensionIso (F : SSet.{u}) :
    walkingArrow.{u} (forwardHom F) ≅ coherentRealization.obj (directedSuspension F) :=
  coherentRealizationIsoWalkingArrow (directedSuspensionProj F)
    (directedSuspensionFiberZeroIso F) (directedSuspensionFiberOneIso F)

private theorem coherentRealizationMap_directedSuspension_source {F G : SSet.{u}} (f : F ⟶ G) :
    (coherentRealization.map (directedSuspensionMap f)).obj
        (twoVertexSource (directedSuspensionProj F) (directedSuspensionFiberZeroIso F)) =
      twoVertexSource (directedSuspensionProj G) (directedSuspensionFiberZeroIso G) := by
  apply eq_twoVertexSource_of_over_zero (directedSuspensionProj G) (directedSuspensionFiberZeroIso G)
  have h := congrArg (fun K : coherentRealization.obj (directedSuspension F) ⟶ intervalCat.{u} ↦
    (K.obj (twoVertexSource (directedSuspensionProj F) (directedSuspensionFiberZeroIso F))).down)
    (overInterval_comp (directedSuspensionMap f) (directedSuspensionProj G))
  rw [directedSuspensionMap_proj] at h
  exact h.trans (twoVertexSource_over (directedSuspensionProj F) (directedSuspensionFiberZeroIso F))

private theorem coherentRealizationMap_directedSuspension_target {F G : SSet.{u}} (f : F ⟶ G) :
    (coherentRealization.map (directedSuspensionMap f)).obj
        (twoVertexTarget (directedSuspensionProj F) (directedSuspensionFiberOneIso F)) =
      twoVertexTarget (directedSuspensionProj G) (directedSuspensionFiberOneIso G) := by
  apply eq_twoVertexTarget_of_over_one (directedSuspensionProj G) (directedSuspensionFiberOneIso G)
  have h := congrArg (fun K : coherentRealization.obj (directedSuspension F) ⟶ intervalCat.{u} ↦
    (K.obj (twoVertexTarget (directedSuspensionProj F) (directedSuspensionFiberOneIso F))).down)
    (overInterval_comp (directedSuspensionMap f) (directedSuspensionProj G))
  rw [directedSuspensionMap_proj] at h
  exact h.trans (twoVertexTarget_over (directedSuspensionProj F) (directedSuspensionFiberOneIso F))

/-- Functorial action of `forwardHom` on simplicial maps. -/
private def forwardHomMap {F G : SSet.{u}} (f : F ⟶ G) : forwardHom F ⟶ forwardHom G :=
  (coherentRealization.map (directedSuspensionMap f)).map
    (twoVertexSource (directedSuspensionProj F) (directedSuspensionFiberZeroIso F))
    (twoVertexTarget (directedSuspensionProj F) (directedSuspensionFiberOneIso F)) ≫
  eqToHom (by
    rw [coherentRealizationMap_directedSuspension_source f,
      coherentRealizationMap_directedSuspension_target f]
    rfl)

private theorem walkingArrowMap_forwardHomMap {F G : SSet.{u}} (f : F ⟶ G) :
    walkingArrowMap.{u} (forwardHomMap f) ≫ (coherentRealizationDirectedSuspensionIso G).hom =
      (coherentRealizationDirectedSuspensionIso F).hom ≫
        coherentRealization.map (directedSuspensionMap f) := by
  apply WalkingArrow.ext (forwardHom F)
    (coherentRealizationMap_directedSuspension_source f).symm
    (coherentRealizationMap_directedSuspension_target f).symm
  change (forwardHomMap f ≫ 𝟙 (forwardHom G)) ≫ eqToHom _ =
    𝟙 (forwardHom F) ≫ (coherentRealization.map (directedSuspensionMap f)).map _ _
  simp [forwardHomMap]

/-- `forwardHom` preserves pushout squares. -/
private theorem forwardHom_preservesPushout {S A B P : SSet.{u}}
    {i : S ⟶ A} {j : S ⟶ B} {l : A ⟶ P} {r : B ⟶ P} (h : IsPushout i j l r) :
    IsPushout (forwardHomMap i) (forwardHomMap j) (forwardHomMap l) (forwardHomMap r) := by
  have hpo1 := directedSuspensionFunctor_map_isPushout h
  have : PreservesColimits coherentRealization.{u} :=
    coherentRealizationAdjunction.leftAdjoint_preservesColimits
  have hpo2 : IsPushout (coherentRealization.map (directedSuspensionMap i))
      (coherentRealization.map (directedSuspensionMap j))
      (coherentRealization.map (directedSuspensionMap l))
      (coherentRealization.map (directedSuspensionMap r)) :=
    coherentRealization.map_isPushout hpo1
  have hsq {X Y : SSet.{u}} (f : X ⟶ Y) :
      (coherentRealizationDirectedSuspensionIso X).symm.hom ≫ walkingArrowMap.{u} (forwardHomMap f) =
        coherentRealization.map (directedSuspensionMap f) ≫
          (coherentRealizationDirectedSuspensionIso Y).symm.hom := by
    change (coherentRealizationDirectedSuspensionIso X).inv ≫ walkingArrowMap.{u} (forwardHomMap f) =
      coherentRealization.map (directedSuspensionMap f) ≫
        (coherentRealizationDirectedSuspensionIso Y).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← walkingArrowMap_forwardHomMap, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hpo3 : IsPushout (walkingArrowMap.{u} (forwardHomMap i))
      (walkingArrowMap.{u} (forwardHomMap j))
      (walkingArrowMap.{u} (forwardHomMap l))
      (walkingArrowMap.{u} (forwardHomMap r)) :=
    hpo2.of_iso (coherentRealizationDirectedSuspensionIso S).symm
      (coherentRealizationDirectedSuspensionIso A).symm
      (coherentRealizationDirectedSuspensionIso B).symm
      (coherentRealizationDirectedSuspensionIso P).symm
      (hsq i).symm (hsq j).symm (hsq l).symm (hsq r).symm
  exact (WalkingCellPresentation.isPushout_iff.{u} _ _ _ _).2 hpo3

/-- Isomorphism between the shared `SimplicialWalkingArrow.asSCat K` and the Book's
`walkingArrow K`. -/
private def simplicialWalkingArrowIsoWalkingArrow (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow.obj K ≅
      walkingArrow.{u} K :=
  (walkingArrowIsoOfTwoObjects
    (C := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow.obj K)
    .source .target (by intro h; cases h)
    (fun z ↦ by
      cases z
      · exact Or.inl rfl
      · exact Or.inr rfl)
    (by change IsIso (toUnit (𝟙_ SSet.{u})); rw [toUnit_unit]; infer_instance)
    (by change IsIso (toUnit (𝟙_ SSet.{u})); rw [toUnit_unit]; infer_instance)
    (by change IsInitial ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}); exact Subcomplex.isInitialBot)).symm

private theorem simplicialWalkingArrowIsoWalkingArrow_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow.map f ≫
      (simplicialWalkingArrowIsoWalkingArrow L).hom =
    (simplicialWalkingArrowIsoWalkingArrow K).hom ≫ walkingArrowMap.{u} f := by
  rw [← Iso.inv_comp_eq, ← Category.assoc]
  apply WalkingArrow.ext K
    (by
      change (simplicialWalkingArrowIsoWalkingArrow L).hom.obj
        (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source) = .source
      exact congrArg (fun F : walkingArrow.{u} L ⟶ walkingArrow.{u} L ↦ F.obj .source)
        (simplicialWalkingArrowIsoWalkingArrow L).inv_hom_id)
    (by
      change (simplicialWalkingArrowIsoWalkingArrow L).hom.obj
        (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.target) = .target
      exact congrArg (fun F : walkingArrow.{u} L ⟶ walkingArrow.{u} L ↦ F.obj .target)
        (simplicialWalkingArrowIsoWalkingArrow L).inv_hom_id)
  have h2 : (simplicialWalkingArrowIsoWalkingArrow L).hom.map
      (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source) .target ≫
      eqToHom (by
        have h1 : (simplicialWalkingArrowIsoWalkingArrow L).hom.obj
            (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source) = .source :=
          congrArg (fun F : walkingArrow.{u} L ⟶ walkingArrow.{u} L ↦ F.obj .source)
            (simplicialWalkingArrowIsoWalkingArrow L).inv_hom_id
        have h2 : (simplicialWalkingArrowIsoWalkingArrow L).hom.obj
            (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.target) = .target :=
          congrArg (fun F : walkingArrow.{u} L ⟶ walkingArrow.{u} L ↦ F.obj .target)
            (simplicialWalkingArrowIsoWalkingArrow L).inv_hom_id
        rw [h1, h2]; rfl) = 𝟙 L := by
    have this := enrichedFunctor_congr_map (simplicialWalkingArrowIsoWalkingArrow L).inv_hom_id
      Obj.source Obj.target
    change (𝟙 L ≫ (simplicialWalkingArrowIsoWalkingArrow L).hom.map
        LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source
        LeanFormalizations.Quasicategories.SimplicialWalkingArrow.target) ≫
      eqToHom _ = 𝟙 L at this
    rwa [Category.id_comp] at this
  change ((𝟙 K ≫ f) ≫ (simplicialWalkingArrowIsoWalkingArrow L).hom.map
      LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source
      LeanFormalizations.Quasicategories.SimplicialWalkingArrow.target) ≫ eqToHom _ = f
  rw [Category.id_comp, Category.assoc, h2, Category.comp_id]

/-- `forwardHom` preserves monomorphisms. -/
private theorem forwardHom_preservesMono {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (forwardHomMap i) := by
  have : Mono (directedSuspensionMap i) := directedSuspensionMap_mono i
  have hllp := JoyalBergner.realization_llp_of_mono (directedSuspensionMap i)
  have hI : SSet.modelCategoryQuillen.I.{u}.rlp.llp (forwardHomMap i) := by
    intro E X p hp
    have hP : JoyalBergner.bergnerGenerators.{u}.rlp (walkingArrowMap.{u} p) := by
      intro U V g hg
      cases hg with
      | object =>
        have hsurj : Function.Surjective (walkingArrowMap.{u} p).obj := fun y ↦ by
          cases y
          · exact ⟨.source, rfl⟩
          · exact ⟨.target, rfl⟩
        refine ⟨fun {f₁ f₂} sq ↦ ⟨?_⟩⟩
        have h1 : coherentRealization.obj (SSet.boundary 0 : SSet.{u}) ≅
            (⊥_ SmallSimplicialCategory.{u}) := by
          have hInit : IsInitial (SSet.boundary 0 : SSet.{u}) := by
            apply Functor.isInitial
            intro d
            apply Classical.choice
            rw [Types.initial_iff_empty]
            refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
            simp only [SSet.boundary, Set.mem_ofPred_eq] at hs
            exact hs (fun a ↦ ⟨0, by
              have ha := a.isLt
              have h0 := ((SSet.stdSimplex.objEquiv s).toOrderHom 0).isLt
              exact Fin.ext (by omega)⟩)
          have : PreservesColimits coherentRealization.{u} :=
            coherentRealizationAdjunction.leftAdjoint_preservesColimits
          exact (IsInitial.isInitialObj coherentRealization _ hInit).uniqueUpToIso initialIsInitial
        let y₀ : Obj.{u} X := f₂.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)
        obtain ⟨x₀, hx₀⟩ := hsurj y₀
        let l : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ walkingArrow.{u} E :=
          coherentRealizationStdSimplexIso.hom.app ⦋0⦌ ≫
            { obj := fun _ ↦ x₀
              map := fun _ _ ↦ toUnit _ ≫ eId SSet.{u} x₀
              map_id := fun a ↦ by
                have h : eId SSet.{u} a ≫ toUnit (a ⟶[SSet.{u}] a) = 𝟙 (𝟙_ SSet.{u}) :=
                  toUnit_unique _ _
                rw [← Category.assoc, h, Category.id_comp]
              map_comp := fun _ _ _ ↦ by
                cases x₀ <;> exact toUnit_unique _ _ }
        refine ⟨⟨l, ?_, ?_⟩⟩
        · exact (IsInitial.ofIso initialIsInitial h1.symm).hom_ext _ _
        · apply (cancel_epi (coherentRealizationStdSimplexIso.inv.app ⦋0⦌)).1
          dsimp only [l]
          rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          refine EnrichedFunctor.ext _ (fun a ↦ ?_) (fun a b ↦ ?_)
          · let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
            have ha : a = ⟨⟨0⟩⟩ := Subsingleton.elim a ⟨⟨0⟩⟩
            subst ha
            exact hx₀
          · let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
            have ha : a = (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) := Subsingleton.elim _ _
            have hb : b = (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) := Subsingleton.elim _ _
            subst ha; subst hb
            have hsub : ∀ {A : SSet.{u}} (u : Obj.{u} X) (g₁ g₂ : A ⟶ (u ⟶[SSet.{u}] u)),
                g₁ = g₂ := fun u g₁ g₂ ↦ by cases u <;> exact toUnit_unique g₁ g₂
            exact hsub _ _ _
      | homBoundary n =>
        let ιn : (∂Δ[n] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) := (SSet.boundary n).ι
        have hlift_n : HasLiftingProperty ιn p :=
          hp _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
        have hlift_wa : HasLiftingProperty (walkingArrowMap.{u} ιn)
            (walkingArrowMap.{u} p) := by
          refine ⟨fun {f₁ f₂} sq ↦ ⟨?_⟩⟩
          have hs : (walkingArrowMap.{u} p).obj (f₁.obj .source) = f₂.obj .source :=
            congrArg (fun F : walkingArrow.{u} (∂Δ[n] : SSet.{u}) ⟶
                walkingArrow.{u} X ↦ F.obj .source) sq.w
          have ht : (walkingArrowMap.{u} p).obj (f₁.obj .target) = f₂.obj .target :=
            congrArg (fun F : walkingArrow.{u} (∂Δ[n] : SSet.{u}) ⟶
                walkingArrow.{u} X ↦ F.obj .target) sq.w
          have hlift_hom : HasLiftingProperty ιn
              ((walkingArrowMap.{u} p).map (f₁.obj .source) (f₁.obj .target)) := by
            cases f₁.obj .source <;> cases f₁.obj .target
            · change HasLiftingProperty ιn (𝟙 _); infer_instance
            · exact hlift_n
            · have : (walkingArrowMap.{u} p).map .target .source = 𝟙 (⊥_ SSet.{u}) :=
                initialIsInitial.hom_ext _ _
              rw [this]; infer_instance
            · change HasLiftingProperty ιn (𝟙 _); infer_instance
          have hsq_hom : CommSq (f₁.map .source .target) ιn
              ((walkingArrowMap.{u} p).map (f₁.obj .source) (f₁.obj .target))
              (f₂.map .source .target ≫ eqToHom (by rw [hs, ht])) := by
            constructor
            have hw := enrichedFunctor_congr_map sq.w Obj.source Obj.target
            change (f₁.map .source .target ≫
                (walkingArrowMap.{u} p).map (f₁.obj .source) (f₁.obj .target)) ≫
              eqToHom (by rw [hs, ht]) = ιn ≫ f₂.map .source .target at hw
            rw [← Category.assoc, ← hw, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]
          obtain ⟨d⟩ := (hlift_hom.sq_hasLift hsq_hom).exists_lift
          refine ⟨⟨WalkingArrow.desc (Δ[n] : SSet.{u}) (f₁.obj .source) (f₁.obj .target) d.l, ?_, ?_⟩⟩
          · refine WalkingArrow.ext (∂Δ[n] : SSet.{u}) rfl rfl ?_
            change (ιn ≫ d.l) ≫ eqToHom rfl = f₁.map .source .target
            simpa using d.fac_left
          · refine WalkingArrow.ext (Δ[n] : SSet.{u}) hs ht ?_
            change (d.l ≫ (walkingArrowMap.{u} p).map (f₁.obj .source) (f₁.obj .target)) ≫
              eqToHom _ = f₂.map .source .target
            rw [d.fac_right, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        have hsq_iso : LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow.map
            ιn =
            (simplicialWalkingArrowIsoWalkingArrow (∂Δ[n] : SSet.{u})).hom ≫
              walkingArrowMap.{u} ιn ≫
              (simplicialWalkingArrowIsoWalkingArrow (Δ[n] : SSet.{u})).inv := by
          rw [← Category.assoc, ← simplicialWalkingArrowIsoWalkingArrow_naturality,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [hsq_iso]
        infer_instance
    have hlift_c : HasLiftingProperty (coherentRealization.map (directedSuspensionMap i))
        (walkingArrowMap.{u} p) := hllp _ hP
    have hlift_w : HasLiftingProperty (walkingArrowMap.{u} (forwardHomMap i))
        (walkingArrowMap.{u} p) := by
      have heq : walkingArrowMap.{u} (forwardHomMap i) =
          (coherentRealizationDirectedSuspensionIso A).hom ≫
            coherentRealization.map (directedSuspensionMap i) ≫
            (coherentRealizationDirectedSuspensionIso B).inv := by
        rw [← Category.assoc, ← walkingArrowMap_forwardHomMap, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [heq]
      infer_instance
    exact lifts_on_hom_of_lifts_walkingArrow (walkingArrowMap.{u} p) (forwardHomMap i)
      hlift_w .source .target
  have hmono : monomorphisms SSet.{u} (forwardHomMap i) := by
    let _ : ModelCategory SSet.{u} := kanQuillenModelCategory
    have h1 : SSet.modelCategoryQuillen.I.{u}.rlp.llp = monomorphisms SSet.{u} := by
      rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq,
        cofibrations_rlp, trivialFibrations_llp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact h1 ▸ hI
  exact hmono

/-! ### Natural comparison `forwardHom F ⟶ F` via `maxPrefix` -/

private def maxPrefixVal {n : ℕ}
    (i : SimplicialThickening (ULift.{u} (Fin (n + 2))))
    (hi : i.as.down.val ≤ n)
    (p : i ⟶ (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))) :
    Fin (n + 1) :=
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun k ↦ (⟨k.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ p.I)
  have hne : S.Nonempty := ⟨⟨i.as.down.val, by omega⟩, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (⟨(⟨i.as.down.val, by omega⟩ : Fin (n + 1)).castSucc⟩ : ULift.{u} (Fin (n + 2))) =
        i.as := by
      rcases i with ⟨⟨i⟩⟩; exact congrArg ULift.up (Fin.ext rfl)
    rw [this]; exact p.left⟩
  S.max' hne

/-- The monotone map sending a path `I ⊆ [0, n + 1]` from `i ≤ n` to `n + 1` to the largest
element of `I` strictly less than `n + 1`. -/
private def maxPrefixOrderHom {n : ℕ}
    (i : SimplicialThickening (ULift.{u} (Fin (n + 2))))
    (hi : i.as.down.val ≤ n) :
    (i ⟶ (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))) ⥤
      ULift.{u} (Fin (n + 1)) where
  obj p := ULift.up (maxPrefixVal i hi p)
  map {p q} f := homOfLE (show maxPrefixVal i hi p ≤ maxPrefixVal i hi q by
    dsimp only [maxPrefixVal]
    apply Finset.max'_le
    intro k hk
    apply Finset.le_max'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact f.hom.down.down hk)

private theorem maxPrefixOrderHom_comp_left {n : ℕ}
    {i k : SimplicialThickening (ULift.{u} (Fin (n + 2)))}
    (hi : i.as.down.val ≤ n) (hk : k.as.down.val ≤ n)
    (p : i ⟶ k) (q : k ⟶ ⟨⟨Fin.last (n + 1)⟩⟩) :
    (maxPrefixOrderHom i hi).obj (p ≫ q) = (maxPrefixOrderHom k hk).obj q := by
  dsimp only [maxPrefixOrderHom]
  congr 1
  apply le_antisymm
  · apply Finset.max'_le
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimplicialThickening.comp_I,
      Set.mem_union] at hm
    rcases hm with hmp | hmq
    · have hle : m ≤ ⟨k.as.down.val, by omega⟩ := by
        change m.val ≤ k.as.down.val
        exact p.le_right ⟨m.castSucc⟩ hmp
      have hkmem : (⟨k.as.down.val, by omega⟩ : Fin (n + 1)) ∈
          Finset.univ.filter (fun r : Fin (n + 1) ↦
            (⟨r.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ q.I) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨(⟨k.as.down.val, by omega⟩ : Fin (n + 1)).castSucc⟩ : ULift.{u} (Fin (n + 2))) =
            k.as := by
          rcases k with ⟨⟨k⟩⟩; exact congrArg ULift.up (Fin.ext rfl)
        rw [this]; exact q.left
      exact le_trans hle (Finset.le_max' _ _ hkmem)
    · exact Finset.le_max' _ _ (by simp [hmq])
  · apply Finset.max'_le
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact Finset.le_max' _ _ (by simp [SimplicialThickening.comp_I, hm])

private theorem eq_last_of_not_le {n : ℕ} (j : cosimplicialThickening.{u}.obj ⦋n + 1⦌)
    (hj : ¬ j.as.down.val ≤ n) :
    j = (⟨⟨Fin.last (n + 1)⟩⟩ : cosimplicialThickening.{u}.obj ⦋n + 1⦌) := by
  rcases j with ⟨⟨j⟩⟩
  dsimp only at hj
  have hlt := j.isLt
  simp only [SimplexCategory.len_mk] at hlt
  exact congrArg SimplicialThickening.mk (congrArg ULift.up (Fin.ext (by simp only [Fin.val_last]; omega)))

private def collapseObj (F : SSet.{u}) {n : ℕ}
    (i : cosimplicialThickening.{u}.obj ⦋n + 1⦌) : Obj.{u} F :=
  if i.as.down.val ≤ n then .source else .target

private theorem le_of_collapseObj_eq_source {F : SSet.{u}} {n : ℕ}
    {i : cosimplicialThickening.{u}.obj ⦋n + 1⦌} (h : collapseObj F i = .source) :
    i.as.down.val ≤ n := by
  by_contra h'
  have : collapseObj F i = .target := by simp [collapseObj, h']
  rw [h] at this; cases this

private theorem not_le_of_collapseObj_eq_target {F : SSet.{u}} {n : ℕ}
    {i : cosimplicialThickening.{u}.obj ⦋n + 1⦌} (h : collapseObj F i = .target) :
    ¬ i.as.down.val ≤ n := by
  intro h'
  have : collapseObj F i = .source := by simp [collapseObj, h']
  rw [h] at this; cases this

private def collapseMapAux (F : SSet.{u}) {n : ℕ} (σ : F _⦋n⦌)
    (i j : cosimplicialThickening.{u}.obj ⦋n + 1⦌) (u v : Obj.{u} F)
    (hu : collapseObj F i = u) (hv : collapseObj F j = v) :
    (i ⟶[SSet.{u}] j) ⟶ (u ⟶[SSet.{u}] v) :=
  match u, v, hu, hv with
  | .source, .source, _, _ => toUnit _
  | .source, .target, hi, hj =>
      eqToHom (by rw [eq_last_of_not_le j (not_le_of_collapseObj_eq_target hj)]; rfl) ≫
        nerveMap (maxPrefixOrderHom i (le_of_collapseObj_eq_source hi)) ≫
        (stdSimplex.isoNerve n).inv ≫ SSet.yonedaEquiv.symm σ
  | .target, .source, hi, hj =>
      have hlt : j.as < i.as := by
        have h1 := not_le_of_collapseObj_eq_target hi
        have h2 := le_of_collapseObj_eq_source hj
        change j.as.down.val < i.as.down.val; omega
      (simplicialThickening_isInitial_of_lt i j hlt).to _
  | .target, .target, _, _ => toUnit _

/-- The simplicial functor `C[Δ[n + 1]] ⟶ walkingArrow F` associated to an `n`-simplex `σ : F _⦋n⦌`,
collapsing `{0, …, n}` to `source` and mapping `n + 1` to `target`. -/
private def collapseThickening (F : SSet.{u}) {n : ℕ} (σ : F _⦋n⦌) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ walkingArrow.{u} F where
  obj := collapseObj F
  map i j := collapseMapAux F σ i j (collapseObj F i) (collapseObj F j) rfl rfl
  map_id i := by
    have haux : ∀ (u : Obj.{u} F) (hu : collapseObj F i = u),
        eId SSet.{u} i ≫ collapseMapAux F σ i i u u hu hu = eId SSet.{u} u := by
      intro u hu; cases u <;> exact toUnit_unique _ _
    exact haux (collapseObj F i) rfl
  map_comp i k j := by
    have haux : ∀ (u w v : Obj.{u} F)
        (hu : collapseObj F i = u) (hw : collapseObj F k = w) (hv : collapseObj F j = v),
        eComp SSet.{u} i k j ≫ collapseMapAux F σ i j u v hu hv =
          (collapseMapAux F σ i k u w hu hw ⊗ₘ collapseMapAux F σ k j w v hw hv) ≫
            eComp SSet.{u} u w v := by
      rintro u w v hu hw hv
      cases u <;> cases w <;> cases v
      · exact toUnit_unique _ _
      · have hi := le_of_collapseObj_eq_source hu
        have hk := le_of_collapseObj_eq_source hw
        have hj := not_le_of_collapseObj_eq_target hv
        have hj_last := eq_last_of_not_le j hj
        subst hj_last
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨p, q⟩
        change (SSet.yonedaEquiv.symm σ).app d ((stdSimplex.isoNerve n).inv.app d
          ((nerveMap (maxPrefixOrderHom i hi)).app d
            ((p.prod' q) ⋙ SimplicialThickening.compFunctor _ _ _))) =
          (SSet.yonedaEquiv.symm σ).app d ((stdSimplex.isoNerve n).inv.app d
            ((nerveMap (maxPrefixOrderHom k hk)).app d q))
        congr 2
        exact CategoryTheory.Functor.ext
          (fun a ↦ maxPrefixOrderHom_comp_left hi hk (p.obj a) (q.obj a))
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      · have hlt : j.as < k.as := by
          have h1 := not_le_of_collapseObj_eq_target hw
          have h2 := le_of_collapseObj_eq_source hv
          change j.as.down.val < k.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorLeft _) _
          (simplicialThickening_isInitial_of_lt k j hlt)).hom_ext _ _
      · have hi := le_of_collapseObj_eq_source hu
        have hk := not_le_of_collapseObj_eq_target hw
        have hj := not_le_of_collapseObj_eq_target hv
        have hk_last := eq_last_of_not_le k hk
        have hj_last := eq_last_of_not_le j hj
        subst hk_last; subst hj_last
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨p, q⟩
        change (SSet.yonedaEquiv.symm σ).app d ((stdSimplex.isoNerve n).inv.app d
          ((nerveMap (maxPrefixOrderHom i hi)).app d
            ((p.prod' q) ⋙ SimplicialThickening.compFunctor _ _ _))) =
          (SSet.yonedaEquiv.symm σ).app d ((stdSimplex.isoNerve n).inv.app d
            ((nerveMap (maxPrefixOrderHom i hi)).app d p))
        congr 2
        refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change ULift.up (maxPrefixVal i hi (p.obj a ≫ q.obj a)) = ULift.up (maxPrefixVal i hi (p.obj a))
        congr 1
        dsimp only [maxPrefixVal]
        have hq_eq : (q.obj a).I = {⟨Fin.last (n + 1)⟩} := by
          ext ⟨r⟩
          constructor
          · intro hr
            have hge := (q.obj a).left_le ⟨r⟩ hr
            have hle := (q.obj a).le_right ⟨r⟩ hr
            exact Set.mem_singleton_iff.2 (congrArg ULift.up (le_antisymm hle hge))
          · intro hr; rw [Set.mem_singleton_iff.1 hr]; exact (q.obj a).left
        have hfilt : Finset.univ.filter (fun r : Fin (n + 1) ↦
              (⟨r.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ (p.obj a ≫ q.obj a).I) =
            Finset.univ.filter (fun r : Fin (n + 1) ↦
              (⟨r.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ (p.obj a).I) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimplicialThickening.comp_I,
            Set.mem_union, hq_eq, Set.mem_singleton_iff, or_iff_left_iff_imp]
          intro h
          have hv := congrArg (fun z : ULift.{u} (Fin (n + 2)) ↦ z.down.val) h
          change r.val = n + 1 at hv
          omega
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun r hr ↦ Finset.le_max' _ _ (by rw [← hfilt]; exact hr)
        · exact Finset.max'_le _ _ _ fun r hr ↦ Finset.le_max' _ _ (by rw [hfilt]; exact hr)
      · have hlt : k.as < i.as := by
          have h1 := not_le_of_collapseObj_eq_target hu
          have h2 := le_of_collapseObj_eq_source hw
          change k.as.down.val < i.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorRight _) _
          (simplicialThickening_isInitial_of_lt i k hlt)).hom_ext _ _
      · have hlt : k.as < i.as := by
          have h1 := not_le_of_collapseObj_eq_target hu
          have h2 := le_of_collapseObj_eq_source hw
          change k.as.down.val < i.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorRight _) _
          (simplicialThickening_isInitial_of_lt i k hlt)).hom_ext _ _
      · have hlt : j.as < k.as := by
          have h1 := not_le_of_collapseObj_eq_target hw
          have h2 := le_of_collapseObj_eq_source hv
          change j.as.down.val < k.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorLeft _) _
          (simplicialThickening_isInitial_of_lt k j hlt)).hom_ext _ _
      · exact toUnit_unique _ _
    exact haux (collapseObj F i) (collapseObj F k) (collapseObj F j) rfl rfl rfl

private theorem collapseThickening_natural_simplicial (F : SSet.{u}) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : F _⦋n⦌) :
    cosimplicialThickening.{u}.map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)) ≫
        collapseThickening F σ =
      collapseThickening F (F.map θ.op σ) := by
  let τ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)
  have hobj : ∀ i : cosimplicialThickening.{u}.obj ⦋m + 1⦌,
      collapseObj F ((cosimplicialThickening.{u}.map τ).obj i) = collapseObj F i := by
    intro i
    dsimp only [collapseObj]
    by_cases hi : i.as.down.val ≤ m
    · have hi' : i.as.down = (⟨i.as.down.val, by simp only [SimplexCategory.len_mk]; omega⟩ :
          Fin (m + 1)).castSucc := Fin.ext rfl
      have hval : ((cosimplicialThickening.{u}.map τ).obj i).as.down =
          (θ.toOrderHom ⟨i.as.down.val, by simp only [SimplexCategory.len_mk]; omega⟩).castSucc := by
        change τ.toOrderHom i.as.down = _
        conv_lhs => rw [hi']
        exact joinPointMap_castSucc θ _
      have hle : ((cosimplicialThickening.{u}.map τ).obj i).as.down.val ≤ n := by
        rw [hval]
        exact Nat.le_of_lt_succ
          (θ.toOrderHom ⟨i.as.down.val, by simp only [SimplexCategory.len_mk]; omega⟩).isLt
      simp only [hi, hle, ↓reduceIte]
    · have hlast := eq_last_of_not_le i hi
      have hval : ((cosimplicialThickening.{u}.map τ).obj i).as.down = Fin.last (n + 1) := by
        rw [hlast]
        exact joinPointMap_last θ
      have hnle : ¬ ((cosimplicialThickening.{u}.map τ).obj i).as.down.val ≤ n := by
        rw [hval, Fin.val_last]; omega
      simp only [hi, hnle, ↓reduceIte]
  refine EnrichedFunctor.ext SSet.{u} hobj (fun i j ↦ ?_)
  have haux : ∀ (u v : Obj.{u} F) (hu : collapseObj F i = u) (hv : collapseObj F j = v),
      (cosimplicialThickening.{u}.map τ).map i j ≫
          collapseMapAux F σ ((cosimplicialThickening.{u}.map τ).obj i)
            ((cosimplicialThickening.{u}.map τ).obj j) u v
            ((hobj i).trans hu) ((hobj j).trans hv) =
        collapseMapAux F (F.map θ.op σ) i j u v hu hv := by
    rintro u v hu hv
    cases u <;> cases v
    · exact toUnit_unique _ _
    · have hi := le_of_collapseObj_eq_source hu
      have hj := not_le_of_collapseObj_eq_target hv
      have hj_last := eq_last_of_not_le j hj
      subst hj_last
      have hτj : (cosimplicialThickening.{u}.map τ).obj ⟨⟨Fin.last (m + 1)⟩⟩ =
          ⟨⟨Fin.last (n + 1)⟩⟩ :=
        congrArg SimplicialThickening.mk (congrArg ULift.up (joinPointMap_last θ))
      have hhi' : ((cosimplicialThickening.{u}.map τ).obj i).as.down.val ≤ n :=
        le_of_collapseObj_eq_source ((hobj i).trans hu)
      have hnat_nerve : SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ =
          SSet.yonedaEquiv.symm (F.map θ.op σ) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      have hiso_nat : (stdSimplex.isoNerve m).inv ≫ SSet.stdSimplex.map θ =
          nerveMap θ.toOrderHom.uliftMap.monotone.functor ≫ (stdSimplex.isoNerve n).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hstep : (cosimplicialThickening.{u}.map τ).map i ⟨⟨Fin.last (m + 1)⟩⟩ ≫
            eqToHom (by rw [hτj]; rfl) ≫
            nerveMap (maxPrefixOrderHom ((cosimplicialThickening.{u}.map τ).obj i) hhi') ≫
            (stdSimplex.isoNerve n).inv =
          nerveMap (maxPrefixOrderHom i hi) ≫ (stdSimplex.isoNerve m).inv ≫
            SSet.stdSimplex.map θ := by
        rw [hiso_nat]
        have hcomp : (cosimplicialThickening.{u}.map τ).map i ⟨⟨Fin.last (m + 1)⟩⟩ ≫
              eqToHom (by rw [hτj]; rfl) ≫
              nerveMap (maxPrefixOrderHom ((cosimplicialThickening.{u}.map τ).obj i) hhi') =
            nerveMap (maxPrefixOrderHom i hi) ≫
              nerveMap θ.toOrderHom.uliftMap.monotone.functor := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
          refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          have hcore : ∀ (w : cosimplicialThickening.{u}.obj ⦋n + 1⦌)
              (hw : w = ⟨⟨Fin.last (n + 1)⟩⟩)
              (t : (((cosimplicialThickening.{u}.map τ).obj i) ⟶[SSet.{u}] w).obj d)
              (ht : (t.obj a).I = τ.toOrderHom.uliftMap '' (s.obj a).I),
              ((nerveMap (maxPrefixOrderHom ((cosimplicialThickening.{u}.map τ).obj i) hhi')).app d
                ((eqToHom (by rw [hw]; rfl) : (((cosimplicialThickening.{u}.map τ).obj i) ⟶[SSet.{u}] w) ⟶ _).app d t)).obj a =
              ULift.up (θ.toOrderHom (maxPrefixVal i hi (s.obj a))) := by
            rintro _ rfl t ht
            change ULift.up (maxPrefixVal ((cosimplicialThickening.{u}.map τ).obj i) hhi' (t.obj a)) =
              ULift.up (θ.toOrderHom (maxPrefixVal i hi (s.obj a)))
            congr 1
            dsimp only [maxPrefixVal]
            apply le_antisymm
            · apply Finset.max'_le
              intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht] at hr
              obtain ⟨⟨z⟩, hzI, hzr⟩ := hr
              by_cases hz : z.val ≤ m
              · have hz_lt : z.val < m + 1 := Nat.lt_succ_of_le hz
                have hz_eq : z = (⟨z.val, hz_lt⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
                have hrz : r = θ.toOrderHom ⟨z.val, hz_lt⟩ := by
                  have h1 := congrArg ULift.down hzr
                  change (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom z = r.castSucc at h1
                  rw [hz_eq, joinPointMap_castSucc] at h1
                  exact Fin.castSucc_injective _ h1.symm
                rw [hrz]
                apply θ.toOrderHom.monotone
                apply Finset.le_max'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have : (⟨(⟨z.val, hz_lt⟩ : Fin (m + 1)).castSucc⟩ : ULift.{u} (Fin (m + 2))) =
                    ⟨z⟩ := congrArg ULift.up hz_eq.symm
                rw [this]; exact hzI
              · have hzl : z = Fin.last (m + 1) := Fin.ext (by
                  have := z.isLt; simp only [Fin.val_last]; omega)
                have h1 := congrArg ULift.down hzr
                change (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom z = r.castSucc at h1
                rw [hzl, joinPointMap_last] at h1
                have hv := congrArg Fin.val h1
                simp only [Fin.val_last, Fin.val_castSucc] at hv
                omega
            · apply Finset.le_max'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht]
              have hne_s : (Finset.univ.filter fun k : Fin (m + 1) ↦
                  (⟨k.castSucc⟩ : ULift.{u} (Fin (m + 2))) ∈ (s.obj a).I).Nonempty := by
                have hi_lt : i.as.down.val < m + 1 := Nat.lt_succ_of_le hi
                refine ⟨⟨i.as.down.val, hi_lt⟩, ?_⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have heq : (⟨(⟨i.as.down.val, hi_lt⟩ : Fin (m + 1)).castSucc⟩ :
                    ULift.{u} (Fin (m + 2))) = i.as := by
                  rcases i with ⟨⟨i⟩⟩; exact congrArg ULift.up (Fin.ext rfl)
                rw [heq]; exact (s.obj a).left
              have hmem : (⟨(maxPrefixVal i hi (s.obj a)).castSucc⟩ : ULift.{u} (Fin (m + 2))) ∈
                  (s.obj a).I := by
                have h := Finset.max'_mem (Finset.univ.filter fun k : Fin (m + 1) ↦
                  (⟨k.castSucc⟩ : ULift.{u} (Fin (m + 2))) ∈ (s.obj a).I) hne_s
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
                exact h
              refine ⟨⟨(maxPrefixVal i hi (s.obj a)).castSucc⟩, hmem, ?_⟩
              exact congrArg ULift.up (joinPointMap_castSucc θ _)
          exact hcore ((cosimplicialThickening.{u}.map τ).obj ⟨⟨Fin.last (m + 1)⟩⟩) hτj
            (((cosimplicialThickening.{u}.map τ).map i ⟨⟨Fin.last (m + 1)⟩⟩).app d s) rfl
        simpa only [Category.assoc] using congrArg (· ≫ (stdSimplex.isoNerve n).inv) hcomp
      change (cosimplicialThickening.{u}.map τ).map i ⟨⟨Fin.last (m + 1)⟩⟩ ≫
            eqToHom (by rw [hτj]; rfl) ≫
            nerveMap (maxPrefixOrderHom ((cosimplicialThickening.{u}.map τ).obj i) hhi') ≫
            (stdSimplex.isoNerve n).inv ≫ SSet.yonedaEquiv.symm σ =
          eqToHom rfl ≫ nerveMap (maxPrefixOrderHom i hi) ≫ (stdSimplex.isoNerve m).inv ≫
            SSet.yonedaEquiv.symm (F.map θ.op σ)
      rw [← hnat_nerve, eqToHom_refl, Category.id_comp]
      simpa only [Category.assoc] using congrArg (· ≫ SSet.yonedaEquiv.symm σ) hstep
    · have hlt : j.as < i.as := by
        have h1 := not_le_of_collapseObj_eq_target hu
        have h2 := le_of_collapseObj_eq_source hv
        change j.as.down.val < i.as.down.val; omega
      exact (simplicialThickening_isInitial_of_lt i j hlt).hom_ext _ _
    · exact toUnit_unique _ _
  have h1 := haux (collapseObj F i) (collapseObj F j) rfl rfl
  change ((cosimplicialThickening.{u}.map τ).map i j ≫
      collapseMapAux F σ _ _ _ _ rfl rfl) ≫ eqToHom _ = collapseMapAux F (F.map θ.op σ) i j _ _ rfl rfl
  have hcast : ∀ (u₁ u₂ v₁ v₂ : Obj.{u} F)
      (h1' : collapseObj F ((cosimplicialThickening.{u}.map τ).obj i) = u₁)
      (h2' : collapseObj F ((cosimplicialThickening.{u}.map τ).obj j) = v₁)
      (hu : u₁ = u₂) (hv : v₁ = v₂),
      collapseMapAux F σ ((cosimplicialThickening.{u}.map τ).obj i)
          ((cosimplicialThickening.{u}.map τ).obj j) u₁ v₁ h1' h2' ≫
        eqToHom (by rw [hu, hv]) =
      collapseMapAux F σ ((cosimplicialThickening.{u}.map τ).obj i)
          ((cosimplicialThickening.{u}.map τ).obj j) u₂ v₂ (h1'.trans hu) (h2'.trans hv) := by
    rintro _ _ _ _ h1' h2' rfl rfl
    simp only [eqToHom_refl, Category.comp_id]
  rw [Category.assoc, hcast _ _ _ _ rfl rfl (hobj i) (hobj j)]
  exact h1

private theorem collapseThickening_natural_sset {F G : SSet.{u}} (f : F ⟶ G) {n : ℕ}
    (σ : F _⦋n⦌) :
    collapseThickening F σ ≫ walkingArrowMap.{u} f =
      collapseThickening G (f.app (op ⦋n⦌) σ) := by
  have hobj : ∀ i : cosimplicialThickening.{u}.obj ⦋n + 1⦌,
      (walkingArrowMap.{u} f).obj (collapseObj F i) = collapseObj G i := by
    intro i; dsimp only [collapseObj]; split_ifs <;> rfl
  refine EnrichedFunctor.ext SSet.{u} hobj (fun i j ↦ ?_)
  have haux : ∀ (u v : Obj.{u} F) (hu : collapseObj F i = u) (hv : collapseObj F j = v),
      (collapseMapAux F σ i j u v hu hv ≫ (walkingArrowMap.{u} f).map u v) =
        collapseMapAux G (f.app (op ⦋n⦌) σ) i j ((walkingArrowMap.{u} f).obj u)
          ((walkingArrowMap.{u} f).obj v)
          ((hobj i).symm.trans (congrArg _ hu)) ((hobj j).symm.trans (congrArg _ hv)) := by
    rintro u v hu hv
    cases u <;> cases v
    · exact toUnit_unique _ _
    · have hi := le_of_collapseObj_eq_source hu
      have hj := not_le_of_collapseObj_eq_target hv
      have hj_last := eq_last_of_not_le j hj
      subst hj_last
      have hyon : SSet.yonedaEquiv.symm σ ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋n⦌) σ) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (eqToHom rfl ≫ nerveMap (maxPrefixOrderHom i hi) ≫
          (stdSimplex.isoNerve n).inv ≫ SSet.yonedaEquiv.symm σ) ≫ f =
        eqToHom rfl ≫ nerveMap (maxPrefixOrderHom i hi) ≫
          (stdSimplex.isoNerve n).inv ≫ SSet.yonedaEquiv.symm (f.app (op ⦋n⦌) σ)
      simp only [eqToHom_refl, Category.id_comp, Category.assoc, hyon]
    · have hlt : j.as < i.as := by
        have h1 := not_le_of_collapseObj_eq_target hu
        have h2 := le_of_collapseObj_eq_source hv
        change j.as.down.val < i.as.down.val; omega
      exact (simplicialThickening_isInitial_of_lt i j hlt).hom_ext _ _
    · exact toUnit_unique _ _
  have h1 := haux (collapseObj F i) (collapseObj F j) rfl rfl
  have hcast : ∀ (u₁ u₂ v₁ v₂ : Obj.{u} G)
      (h1' : collapseObj G i = u₁) (h2' : collapseObj G j = v₁)
      (hu : u₁ = u₂) (hv : v₁ = v₂),
      collapseMapAux G (f.app (op ⦋n⦌) σ) i j u₁ v₁ h1' h2' ≫ eqToHom (by rw [hu, hv]) =
        collapseMapAux G (f.app (op ⦋n⦌) σ) i j u₂ v₂ (h1'.trans hu) (h2'.trans hv) := by
    rintro _ _ _ _ h1' h2' rfl rfl
    simp only [eqToHom_refl, Category.comp_id]
  change (collapseMapAux F σ i j _ _ rfl rfl ≫ (walkingArrowMap.{u} f).map _ _) ≫
      eqToHom (by rw [hobj i, hobj j]) =
    collapseMapAux G (f.app (op ⦋n⦌) σ) i j (collapseObj G i) (collapseObj G j) rfl rfl
  rw [h1, hcast _ _ _ _ (hobj i).symm (hobj j).symm (hobj i) (hobj j)]

/-- Constant functor `C[Δ[0]] ⟶ walkingArrow F` picking out an object `u : Obj F`. -/
private def walkingArrowPointFunctor (F : SSet.{u}) (u : Obj.{u} F) :
    coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ walkingArrow.{u} F :=
  coherentRealizationStdSimplexIso.hom.app ⦋0⦌ ≫
    { obj := fun _ ↦ u
      map := fun _ _ ↦ toUnit _ ≫ eId SSet.{u} u
      map_id := fun a ↦ by
        have h : eId SSet.{u} a ≫ toUnit (a ⟶[SSet.{u}] a) = 𝟙 (𝟙_ SSet.{u}) :=
          toUnit_unique _ _
        rw [← Category.assoc, h, Category.id_comp]
      map_comp := fun _ _ _ ↦ by cases u <;> exact toUnit_unique _ _ }

/-- The vertex `u : Obj F` of `N_Δ(walkingArrow F)`. -/
private def walkingArrowPoint (F : SSet.{u}) (u : Obj.{u} F) :
    (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj (walkingArrow.{u} F) :=
  coherentRealizationAdjunction.homEquiv (Δ[0] : SSet.{u}) (walkingArrow.{u} F)
    (walkingArrowPointFunctor F u)

private theorem walkingArrowPoint_naturality {F G : SSet.{u}} (f : F ⟶ G) (u : Obj.{u} F) :
    walkingArrowPoint F u ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f) =
      walkingArrowPoint G ((walkingArrowMap.{u} f).obj u) := by
  unfold walkingArrowPoint
  rw [← Adjunction.homEquiv_naturality_right]
  congr 1
  unfold walkingArrowPointFunctor
  rw [Category.assoc]
  congr 1
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  cases u <;> exact toUnit_unique _ _

private theorem coherentRealizationStdSimplexIso_hom_naturality {a b : SimplexCategory}
    (f : a ⟶ b) :
    coherentRealization.{u}.map (SSet.stdSimplex.map f) ≫
        coherentRealizationStdSimplexIso.{u}.hom.app b =
      coherentRealizationStdSimplexIso.{u}.hom.app a ≫ cosimplicialThickening.{u}.map f :=
  coherentRealizationStdSimplexIso.{u}.hom.naturality f

/-- Simplicial map `F ⟶ (N_Δ(walkingArrow F))_{/target}` assembled from `collapseThickening`. -/
private def toOverTarget (F : SSet.{u}) :
    F ⟶ simplicialOvercategory (walkingArrowPoint F .target) where
  app d := TypeCat.ofHom fun σ ↦
    (simplicialOvercategorySimplexEquiv (walkingArrowPoint F .target) d.unop).symm
      ⟨(simplicialJoinStdIso d.unop.len 0).hom ≫
        coherentRealizationAdjunction.homEquiv (Δ[d.unop.len + 1] : SSet.{u}) (walkingArrow.{u} F)
          (coherentRealizationStdSimplexIso.hom.app ⦋d.unop.len + 1⦌ ≫
            collapseThickening F σ), by
        rw [← Category.assoc, simplicialJoinStdIso_inr,
          ← Adjunction.homEquiv_naturality_left]
        unfold walkingArrowPoint
        congr 1
        change (coherentRealization.map
            (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋d.unop.len⦌ ⦋0⦌)) ≫
            coherentRealizationStdSimplexIso.hom.app
              (AugmentedSimplexCategory.tensorObjOf ⦋d.unop.len⦌ ⦋0⦌)) ≫
            collapseThickening F σ = walkingArrowPointFunctor F .target
        rw [coherentRealizationStdSimplexIso_hom_naturality, Category.assoc]
        unfold walkingArrowPointFunctor
        congr 1
        refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) (fun a b ↦ ?_)
        · have hi : ((cosimplicialThickening.{u}.map
              (AugmentedSimplexCategory.inr' ⦋d.unop.len⦌ ⦋0⦌)).obj i).as.down =
              Fin.last (d.unop.len + 1) := by
            rcases i with ⟨⟨i⟩⟩
            have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.1 i.isLt))
            subst hi0
            exact Fin.ext (by
              have h := AugmentedSimplexCategory.inr'_eval ⦋d.unop.len⦌ ⦋0⦌ 0
              change ((AugmentedSimplexCategory.inr' ⦋d.unop.len⦌ ⦋0⦌).toOrderHom 0).val =
                (Fin.last (d.unop.len + 1)).val
              simpa [Fin.val_last] using congrArg Fin.val h)
          change collapseObj F _ = .target
          dsimp only [collapseObj]
          rw [hi, Fin.val_last]
          simp
        · exact toUnit_unique _ _⟩
  naturality {d₁ d₂} θ := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply (simplicialOvercategorySimplexEquiv (walkingArrowPoint F .target) d₂.unop).injective
    apply Subtype.ext
    change (simplicialOvercategorySimplexEquiv (walkingArrowPoint F .target) d₂.unop
        ((simplicialOvercategorySimplexEquiv (walkingArrowPoint F .target) d₂.unop).symm _)).val =
      (simplicialOvercategorySimplexEquiv (walkingArrowPoint F .target) d₂.unop
        ((simplicialOvercategory (walkingArrowPoint F .target)).map θ.unop.op
          ((simplicialOvercategorySimplexEquiv (walkingArrowPoint F .target) d₁.unop).symm _))).val
    rw [simplicialOvercategorySimplexEquiv_naturality]
    change _ = simplicialJoinBifunctor.map (SSet.stdSimplex.map θ.unop ×ₘ 𝟙 Δ[0]) ≫ _
    simp only [Equiv.apply_symm_apply]
    have hnat := simplicialJoinStdIso_naturality (p := d₂.unop.len) (q := 0)
      (p' := d₁.unop.len) (q' := 0) θ.unop (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    rw [← Category.assoc, hnat, Category.assoc]
    congr 1
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
    change _ = (coherentRealization.map
        (SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf θ.unop (𝟙 ⦋0⦌))) ≫
        coherentRealizationStdSimplexIso.hom.app
          (AugmentedSimplexCategory.tensorObjOf d₁.unop ⦋0⦌)) ≫
        collapseThickening F σ
    rw [coherentRealizationStdSimplexIso_hom_naturality, Category.assoc]
    congr 1
    exact (collapseThickening_natural_simplicial F θ.unop σ).symm

/-- The map `simplicialRightCone F ⟶ N_Δ(walkingArrow F)` obtained from `toOverTarget F`. -/
private def rightConeToWalkingArrowNerve (F : SSet.{u}) :
    simplicialRightCone F ⟶ simplicialNerveFunctor.obj (walkingArrow.{u} F) :=
  (simplicialOvercategoryHomEquiv (walkingArrowPoint F .target) F (toOverTarget F)).val

private theorem rightConeToWalkingArrowNerve_stdSimplex (F : SSet.{u}) {n : ℕ} (σ : F _⦋n⦌) :
    simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm σ) ≫
        rightConeToWalkingArrowNerve F =
      (simplicialJoinStdIso n 0).hom ≫
        coherentRealizationAdjunction.homEquiv (Δ[n + 1] : SSet.{u}) (walkingArrow.{u} F)
          (coherentRealizationStdSimplexIso.hom.app ⦋n + 1⦌ ≫ collapseThickening F σ) := by
  have h1 := simplicialOvercategoryHomEquiv_naturality (walkingArrowPoint F .target)
    (SSet.yonedaEquiv.symm σ) (toOverTarget F)
  have h2 : (simplicialOvercategoryHomEquiv (walkingArrowPoint F .target) (Δ[n] : SSet.{u})
      (SSet.yonedaEquiv.symm σ ≫ toOverTarget F)).val =
      (simplicialOvercategorySimplexEquiv (walkingArrowPoint F .target) ⦋n⦌
        ((toOverTarget F).app (op ⦋n⦌) σ)).val := by
    rw [simplicialOvercategoryHomEquiv_stdSimplex]
    change (simplicialOvercategorySimplexEquiv _ _
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ ≫ toOverTarget F))).val = _
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm σ ×ₘ 𝟙 Δ[0]) ≫
      (simplicialOvercategoryHomEquiv (walkingArrowPoint F .target) F (toOverTarget F)).val = _
  rw [← h1, h2]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem rightConeDiagram_comp_rightConeToWalkingArrowNerve (F : SSet.{u}) :
    simplicialRightConeDiagram.app F ≫ rightConeToWalkingArrowNerve F =
      stdSimplex.isTerminalObj₀.from F ≫ walkingArrowPoint F .source := by
  apply NatTrans.ext; funext d; rcases d with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro σ
  change F _⦋n⦌ at σ
  have hstd : SSet.yonedaEquiv.symm σ ≫ simplicialRightConeDiagram.app F ≫
        rightConeToWalkingArrowNerve F =
      SSet.yonedaEquiv.symm σ ≫ stdSimplex.isTerminalObj₀.from F ≫
        walkingArrowPoint F .source := by
    have hnat : SSet.yonedaEquiv.symm σ ≫ simplicialRightConeDiagram.app F =
        simplicialRightConeDiagram.app (Δ[n] : SSet.{u}) ≫
          simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm σ) :=
      simplicialRightConeDiagram.naturality (SSet.yonedaEquiv.symm σ)
    rw [← Category.assoc, hnat, Category.assoc, rightConeToWalkingArrowNerve_stdSimplex]
    change simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫
        (simplicialJoinStdIso n 0).hom ≫ _ = _
    rw [← Category.assoc, simplicialJoinStdIso_inl, ← Adjunction.homEquiv_naturality_left]
    have hterm : SSet.yonedaEquiv.symm σ ≫ stdSimplex.isTerminalObj₀.from F =
        stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    conv_rhs => rw [← Category.assoc, hterm]
    unfold walkingArrowPoint
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
    have hfrom : stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hfrom]
    change (coherentRealization.map
        (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)) ≫
        coherentRealizationStdSimplexIso.hom.app
          (AugmentedSimplexCategory.tensorObjOf ⦋n⦌ ⦋0⦌)) ≫ collapseThickening F σ = _
    rw [coherentRealizationStdSimplexIso_hom_naturality, Category.assoc]
    unfold walkingArrowPointFunctor
    conv_rhs =>
      rw [← Category.assoc,
        coherentRealizationStdSimplexIso_hom_naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
        Category.assoc]
    congr 1
    refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) (fun a b ↦ ?_)
    · have hi : ((cosimplicialThickening.{u}.map
          (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)).obj i).as.down.val ≤ n := by
        have h := AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ i.as.down
        have hv : ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i.as.down).val =
            i.as.down.val := congrArg Fin.val h
        change ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i.as.down).val ≤ _
        rw [hv]; exact Nat.le_of_lt_succ i.as.down.isLt
      change collapseObj F _ = .source
      simp [collapseObj, hi]
    · exact toUnit_unique _ _
  have h := congrArg SSet.yonedaEquiv hstd
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  exact h

private theorem rightConeToWalkingArrowNerve_naturality {F G : SSet.{u}} (f : F ⟶ G) :
    rightConeToWalkingArrowNerve F ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f) =
      simplicialRightConeFunctor.map f ≫ rightConeToWalkingArrowNerve G := by
  have hsub : ∀ {n : ℕ} (σ : F _⦋n⦌),
      simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm σ) ≫
        rightConeToWalkingArrowNerve F ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f) =
      simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm σ) ≫
        simplicialRightConeFunctor.map f ≫ rightConeToWalkingArrowNerve G := by
    intro n σ
    rw [← Category.assoc, rightConeToWalkingArrowNerve_stdSimplex, Category.assoc,
      ← Adjunction.homEquiv_naturality_right]
    have hcomp : SSet.yonedaEquiv.symm σ ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋n⦌) σ) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← Category.assoc, ← simplicialRightConeFunctor.map_comp, hcomp,
      rightConeToWalkingArrowNerve_stdSimplex]
    congr 2
    rw [Category.assoc, collapseThickening_natural_sset]
  have hpL : simplicialJoinInr F Δ[0] ≫
      rightConeToWalkingArrowNerve F ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f) =
      walkingArrowPoint G .target := by
    rw [← Category.assoc]
    have h := (simplicialOvercategoryHomEquiv (walkingArrowPoint F .target) F
      (toOverTarget F)).property
    change simplicialJoinInr F Δ[0] ≫ rightConeToWalkingArrowNerve F = _ at h
    rw [h, walkingArrowPoint_naturality]
    rfl
  have hpR : simplicialJoinInr F Δ[0] ≫
      simplicialRightConeFunctor.map f ≫ rightConeToWalkingArrowNerve G =
      walkingArrowPoint G .target := by
    rw [← Category.assoc]
    have hnat : simplicialJoinInr F Δ[0] ≫ simplicialRightConeFunctor.map f =
        simplicialJoinInr G Δ[0] := by
      change simplicialJoinInr F Δ[0] ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) = _
      have h := simplicialJoinInr_naturality f (𝟙 (Δ[0] : SSet.{u}))
      simpa only [Category.id_comp] using h
    rw [hnat]
    exact (simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) G
      (toOverTarget G)).property
  have h_over : (simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) F).symm
        ⟨rightConeToWalkingArrowNerve F ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f), hpL⟩ =
      (simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) F).symm
        ⟨simplicialRightConeFunctor.map f ≫ rightConeToWalkingArrowNerve G, hpR⟩ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply (simplicialOvercategorySimplexEquiv (walkingArrowPoint G .target) d.unop).injective
    apply Subtype.ext
    have hL : (simplicialOvercategorySimplexEquiv (walkingArrowPoint G .target) d.unop
        (((simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) F).symm
          ⟨rightConeToWalkingArrowNerve F ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f), hpL⟩).app d σ)).val =
        simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm σ) ≫
          rightConeToWalkingArrowNerve F ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f) := by
      have h' := simplicialOvercategoryHomEquiv_naturality (walkingArrowPoint G .target)
        (SSet.yonedaEquiv.symm σ)
        ((simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) F).symm
          ⟨rightConeToWalkingArrowNerve F ≫ simplicialNerveFunctor.map (walkingArrowMap.{u} f), hpL⟩)
      rw [Equiv.apply_symm_apply] at h'
      rw [simplicialOvercategoryHomEquiv_stdSimplex] at h'
      change (simplicialOvercategorySimplexEquiv _ _
          (SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ ≫ _))).val = _ at h'
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact h'
    have hR : (simplicialOvercategorySimplexEquiv (walkingArrowPoint G .target) d.unop
        (((simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) F).symm
          ⟨simplicialRightConeFunctor.map f ≫ rightConeToWalkingArrowNerve G, hpR⟩).app d σ)).val =
        simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm σ) ≫
          simplicialRightConeFunctor.map f ≫ rightConeToWalkingArrowNerve G := by
      have h' := simplicialOvercategoryHomEquiv_naturality (walkingArrowPoint G .target)
        (SSet.yonedaEquiv.symm σ)
        ((simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) F).symm
          ⟨simplicialRightConeFunctor.map f ≫ rightConeToWalkingArrowNerve G, hpR⟩)
      rw [Equiv.apply_symm_apply] at h'
      rw [simplicialOvercategoryHomEquiv_stdSimplex] at h'
      change (simplicialOvercategorySimplexEquiv _ _
          (SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ ≫ _))).val = _ at h'
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact h'
    rw [hL, hR]
    exact hsub σ
  exact congrArg Subtype.val ((simplicialOvercategoryHomEquiv (walkingArrowPoint G .target) F).symm.injective h_over)

/-- The canonical comparison simplicial functor `C[directedSuspension F] ⟶ walkingArrow F`. -/
private def directedSuspensionToWalkingArrow (F : SSet.{u}) :
    coherentRealization.obj (directedSuspension F) ⟶ walkingArrow.{u} F :=
  (coherentRealizationAdjunction.homEquiv (directedSuspension F) (walkingArrow.{u} F)).symm
    (pushout.desc (rightConeToWalkingArrowNerve F) (walkingArrowPoint F .source)
      (rightConeDiagram_comp_rightConeToWalkingArrowNerve F))

private theorem directedSuspensionToWalkingArrow_naturality {F G : SSet.{u}} (f : F ⟶ G) :
    coherentRealization.map (directedSuspensionMap f) ≫ directedSuspensionToWalkingArrow G =
      directedSuspensionToWalkingArrow F ≫ walkingArrowMap.{u} f := by
  apply (coherentRealizationAdjunction.homEquiv (directedSuspension F) (walkingArrow.{u} G)).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  unfold directedSuspensionToWalkingArrow
  simp only [Equiv.apply_symm_apply]
  apply pushout.hom_ext
  · simp only [directedSuspensionMap, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
    exact (rightConeToWalkingArrowNerve_naturality f).symm
  · simp only [directedSuspensionMap, pushout.inr_desc_assoc, pushout.inr_desc, Category.id_comp]
    exact (walkingArrowPoint_naturality f .source).symm

private theorem overInterval_stdPoint (k : Fin 2)
    (x : coherentRealization.obj (Δ[0] : SSet.{u})) :
    ((overInterval (SSet.const (stdSimplex.obj₀Equiv.symm k) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).obj x).down = k := by
  have h1 : (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫
      SSet.const (stdSimplex.obj₀Equiv.symm k)) =
      SSet.const (stdSimplex.obj₀Equiv.symm k) := by
    have : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this, Category.id_comp]
  rw [← h1]
  exact overInterval_const_obj k x

private theorem directedSuspensionToWalkingArrow_source (F : SSet.{u}) :
    (directedSuspensionToWalkingArrow F).obj
        (twoVertexSource (directedSuspensionProj F) (directedSuspensionFiberZeroIso F)) =
      .source := by
  have h1 : (coherentRealizationAdjunction.homEquiv (Δ[0] : SSet.{u}) (walkingArrow.{u} F))
      (coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app F)
        (stdSimplex.isTerminalObj₀.from F)) ≫ directedSuspensionToWalkingArrow F) =
      walkingArrowPoint F .source := by
    rw [Adjunction.homEquiv_naturality_left]
    unfold directedSuspensionToWalkingArrow
    rw [Equiv.apply_symm_apply, pushout.inr_desc]
  have h2 : coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app F)
        (stdSimplex.isTerminalObj₀.from F)) ≫ directedSuspensionToWalkingArrow F =
      walkingArrowPointFunctor F .source :=
    (coherentRealizationAdjunction.homEquiv (Δ[0] : SSet.{u}) (walkingArrow.{u} F)).injective h1
  have hv : (coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app F)
        (stdSimplex.isTerminalObj₀.from F))).obj
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) =
      twoVertexSource (directedSuspensionProj F) (directedSuspensionFiberZeroIso F) := by
    apply eq_twoVertexSource_of_over_zero (directedSuspensionProj F) (directedSuspensionFiberZeroIso F)
    have hcomp := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ intervalCat.{u} ↦
      (K.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)).down)
      (overInterval_comp (pushout.inr (simplicialRightConeDiagram.app F)
        (stdSimplex.isTerminalObj₀.from F)) (directedSuspensionProj F))
    rw [directedSuspensionProj, pushout.inr_desc] at hcomp
    exact hcomp.trans (overInterval_stdPoint 0 _)
  rw [← hv]
  have hobj := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ walkingArrow.{u} F ↦
    K.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)) h2
  exact hobj.trans rfl

private theorem directedSuspensionToWalkingArrow_target (F : SSet.{u}) :
    (directedSuspensionToWalkingArrow F).obj
        (twoVertexTarget (directedSuspensionProj F) (directedSuspensionFiberOneIso F)) =
      .target := by
  let pt1 : (Δ[0] : SSet.{u}) ⟶ directedSuspension F :=
    simplicialRightConePoint.app F ≫
      pushout.inl (simplicialRightConeDiagram.app F) (stdSimplex.isTerminalObj₀.from F)
  have h1 : (coherentRealizationAdjunction.homEquiv (Δ[0] : SSet.{u}) (walkingArrow.{u} F))
      (coherentRealization.map pt1 ≫ directedSuspensionToWalkingArrow F) =
      walkingArrowPoint F .target := by
    rw [Adjunction.homEquiv_naturality_left]
    unfold directedSuspensionToWalkingArrow
    rw [Equiv.apply_symm_apply]
    dsimp only [pt1]
    rw [Category.assoc, pushout.inl_desc]
    exact (simplicialOvercategoryHomEquiv (walkingArrowPoint F .target) F (toOverTarget F)).property
  have h2 : coherentRealization.map pt1 ≫ directedSuspensionToWalkingArrow F =
      walkingArrowPointFunctor F .target :=
    (coherentRealizationAdjunction.homEquiv (Δ[0] : SSet.{u}) (walkingArrow.{u} F)).injective h1
  have hv : (coherentRealization.map pt1).obj
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) =
      twoVertexTarget (directedSuspensionProj F) (directedSuspensionFiberOneIso F) := by
    apply eq_twoVertexTarget_of_over_one (directedSuspensionProj F) (directedSuspensionFiberOneIso F)
    have hcomp := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ intervalCat.{u} ↦
      (K.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)).down)
      (overInterval_comp pt1 (directedSuspensionProj F))
    have hpt1 : pt1 ≫ directedSuspensionProj F =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      dsimp only [pt1, directedSuspensionProj]
      rw [Category.assoc, pushout.inl_desc, ← Category.assoc]
      have hnat : simplicialRightConePoint.app F ≫
          simplicialRightConeFunctor.map (stdSimplex.isTerminalObj₀.from F) =
          simplicialRightConePoint.app (Δ[0] : SSet.{u}) := by
        have h := simplicialRightConePoint.naturality (stdSimplex.isTerminalObj₀.from F)
        change 𝟙 _ ≫ simplicialRightConePoint.app (Δ[0] : SSet.{u}) = _ at h
        rw [Category.id_comp] at h
        exact h.symm
      rw [hnat]
      change simplicialJoinInr Δ[0] Δ[0] ≫ joinZeroZeroToOne = _
      dsimp only [joinZeroZeroToOne]
      rw [simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.obj₀Equiv.injective
      simp only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      apply Fin.ext
      change ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0).val = 1
      have h := AugmentedSimplexCategory.inr'_eval ⦋0⦌ ⦋0⦌ 0
      simpa using congrArg Fin.val h
    rw [hpt1] at hcomp
    exact hcomp.trans (overInterval_stdPoint 1 _)
  rw [← hv]
  have hobj := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ walkingArrow.{u} F ↦
    K.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)) h2
  exact hobj.trans rfl

/-- The natural comparison map `forwardHom F ⟶ F`. -/
private def forwardHomToSelf (F : SSet.{u}) : forwardHom F ⟶ F :=
  ((coherentRealizationDirectedSuspensionIso F).hom ≫
      directedSuspensionToWalkingArrow F).map .source .target ≫
    eqToHom (by
      change ((directedSuspensionToWalkingArrow F).obj
          (twoVertexSource (directedSuspensionProj F) (directedSuspensionFiberZeroIso F)) ⟶[SSet.{u}]
        (directedSuspensionToWalkingArrow F).obj
          (twoVertexTarget (directedSuspensionProj F) (directedSuspensionFiberOneIso F))) = F
      rw [directedSuspensionToWalkingArrow_source, directedSuspensionToWalkingArrow_target]
      rfl)

private theorem walkingArrowMap_forwardHomToSelf (F : SSet.{u}) :
    walkingArrowMap.{u} (forwardHomToSelf F) =
      (coherentRealizationDirectedSuspensionIso F).hom ≫ directedSuspensionToWalkingArrow F := by
  apply WalkingArrow.ext (forwardHom F)
    (directedSuspensionToWalkingArrow_source F).symm
    (directedSuspensionToWalkingArrow_target F).symm
  change forwardHomToSelf F ≫ eqToHom _ = _
  simp [forwardHomToSelf]

private theorem walkingArrowMap_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    walkingArrowMap.{u} (f ≫ g) = walkingArrowMap.{u} f ≫ walkingArrowMap.{u} g :=
  WalkingArrow.ext A rfl rfl (by change (f ≫ g) ≫ eqToHom rfl = f ≫ g; simp)

private theorem forwardHomToSelf_naturality {F G : SSet.{u}} (f : F ⟶ G) :
    forwardHomMap f ≫ forwardHomToSelf G = forwardHomToSelf F ≫ f := by
  have h : walkingArrowMap.{u} (forwardHomMap f ≫ forwardHomToSelf G) =
      walkingArrowMap.{u} (forwardHomToSelf F ≫ f) := by
    rw [walkingArrowMap_comp, walkingArrowMap_comp,
      walkingArrowMap_forwardHomToSelf, walkingArrowMap_forwardHomToSelf,
      ← Category.assoc, walkingArrowMap_forwardHomMap, Category.assoc,
      directedSuspensionToWalkingArrow_naturality, Category.assoc]
  have hm := enrichedFunctor_congr_map h Obj.source Obj.target
  change (forwardHomMap f ≫ forwardHomToSelf G) ≫ eqToHom rfl = forwardHomToSelf F ≫ f at hm
  simpa using hm

/-! ### Simplicial homotopy equivalence `forwardHom Δ[n] ≃ Δ[n]` -/

/-- The canonical simplicial functor `C[Δ[n + 1]] ⟶ walkingArrow (forwardHom Δ[n])`. -/
private def stdSimplexToForwardHom (n : ℕ) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ walkingArrow.{u} (forwardHom (Δ[n] : SSet.{u})) :=
  coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 1⦌ ≫
    coherentRealization.map ((simplicialJoinStdIso n 0).inv ≫
      pushout.inl (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))) ≫
    (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv

private theorem stdSimplexToForwardHom_comp_toSelf (n : ℕ) :
    stdSimplexToForwardHom n ≫ walkingArrowMap.{u} (forwardHomToSelf (Δ[n] : SSet.{u})) =
      collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) := by
  dsimp only [stdSimplexToForwardHom]
  rw [walkingArrowMap_forwardHomToSelf, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n + 1⦌)).1
  rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  apply (coherentRealizationAdjunction.homEquiv (Δ[n + 1] : SSet.{u})
    (walkingArrow.{u} (Δ[n] : SSet.{u}))).injective
  rw [Adjunction.homEquiv_naturality_left]
  unfold directedSuspensionToWalkingArrow
  rw [Equiv.apply_symm_apply, Category.assoc, pushout.inl_desc]
  have h := rightConeToWalkingArrowNerve_stdSimplex (Δ[n] : SSet.{u})
    (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  rw [Equiv.symm_apply_apply, simplicialRightConeFunctor.map_id, Category.id_comp] at h
  rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem stdSimplexToForwardHom_obj (n : ℕ)
    (i : cosimplicialThickening.{u}.obj ⦋n + 1⦌) :
    (stdSimplexToForwardHom n).obj i = collapseObj (forwardHom (Δ[n] : SSet.{u})) i := by
  have h := congrArg (fun K : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶
      walkingArrow.{u} (Δ[n] : SSet.{u}) ↦ K.obj i)
    (stdSimplexToForwardHom_comp_toSelf n)
  change (walkingArrowMap.{u} (forwardHomToSelf (Δ[n] : SSet.{u}))).obj
      ((stdSimplexToForwardHom n).obj i) = collapseObj (Δ[n] : SSet.{u}) i at h
  dsimp only [collapseObj] at h ⊢
  cases hval : (stdSimplexToForwardHom n).obj i <;>
    (rw [hval] at h; split_ifs at h ⊢ <;> first | rfl | cases h)

/-- The section poset functor `Fin (n + 1) ⥤ Hom_{C[Δ[n + 1]]}(0, n + 1)` sending `k` to
`{0, …, k, n + 1}`. -/
private def stdSimplexSectionOrderHom (n : ℕ) :
    ULift.{u} (Fin (n + 1)) ⥤
      ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ ⟨⟨Fin.last (n + 1)⟩⟩) where
  obj k :=
    { I := Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦
        r.down.val ≤ k.down.val ∨ r.down = Fin.last (n + 1)
      left := Or.inl (Nat.zero_le _)
      right := Or.inr rfl
      left_le := fun _ _ ↦ Nat.zero_le _
      le_right := fun r _ ↦ Fin.le_last r.down }
  map {k l} f :=
    ⟨ULift.up (PLift.up (fun r hr ↦ by
      rcases hr with h | h
      · exact Or.inl (le_trans h f.le)
      · exact Or.inr h))⟩

private theorem stdSimplexSectionOrderHom_comp_maxPrefix (n : ℕ) :
    stdSimplexSectionOrderHom n ⋙ maxPrefixOrderHom ⟨⟨0⟩⟩ (Nat.zero_le n) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  dsimp only [stdSimplexSectionOrderHom, maxPrefixOrderHom, maxPrefixVal]
  refine congrArg ULift.up (le_antisymm ?_ ?_)
  · apply Finset.max'_le
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr
    rcases hr with h | h
    · exact h
    · have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      omega
  · apply Finset.le_max'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact Or.inl (le_refl _)

/-- The section `Δ[n] ⟶ forwardHom Δ[n]` of `forwardHomToSelf Δ[n]`. -/
private def stdSimplexSection (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ forwardHom (Δ[n] : SSet.{u}) :=
  (stdSimplex.isoNerve n).hom ≫ nerveMap (stdSimplexSectionOrderHom n) ≫
    (stdSimplexToForwardHom n).map ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ ≫
    eqToHom (by
      rw [stdSimplexToForwardHom_obj n ⟨⟨0⟩⟩, stdSimplexToForwardHom_obj n ⟨⟨Fin.last (n + 1)⟩⟩]
      have h0 : collapseObj (n := n) (forwardHom (Δ[n] : SSet.{u})) ⟨⟨0⟩⟩ = .source := by
        simp [collapseObj]
      have h1 : collapseObj (n := n) (forwardHom (Δ[n] : SSet.{u})) ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
        simp [collapseObj]
      rw [h0, h1]; rfl)

private theorem stdSimplexSection_comp_forwardHomToSelf (n : ℕ) :
    stdSimplexSection n ≫ forwardHomToSelf (Δ[n] : SSet.{u}) = 𝟙 (Δ[n] : SSet.{u}) := by
  unfold stdSimplexSection
  have hm := enrichedFunctor_congr_map (stdSimplexToForwardHom_comp_toSelf n)
    ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩
  have h0 : (stdSimplexToForwardHom n).obj ⟨⟨0⟩⟩ = .source := by
    rw [stdSimplexToForwardHom_obj]; simp [collapseObj]
  have h1 : (stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
    rw [stdSimplexToForwardHom_obj]; simp [collapseObj]
  have hm' : ((stdSimplexToForwardHom n).map ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ ≫
        eqToHom (by rw [h0, h1]; rfl)) ≫ forwardHomToSelf (Δ[n] : SSet.{u}) =
      nerveMap (maxPrefixOrderHom ⟨⟨0⟩⟩ (Nat.zero_le n)) ≫ (stdSimplex.isoNerve n).inv := by
    have hcollapse : (collapseThickening (Δ[n] : SSet.{u})
          (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))).map ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ =
        (nerveMap (maxPrefixOrderHom ⟨⟨0⟩⟩ (Nat.zero_le n)) ≫ (stdSimplex.isoNerve n).inv) ≫
          eqToHom (by
            change ((Obj.source : Obj.{u} (Δ[n] : SSet.{u})) ⟶[SSet.{u}] Obj.target) =
              (collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨0⟩⟩ ⟶[SSet.{u}]
                collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨Fin.last (n + 1)⟩⟩)
            have hc0 : collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨0⟩⟩ = .source := by
              simp [collapseObj]
            have hc1 : collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
              simp [collapseObj]
            rw [hc0, hc1]) := by
      have hc0 : collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨0⟩⟩ = .source := by simp [collapseObj]
      have hc1 : collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
        simp [collapseObj]
      change collapseMapAux (Δ[n] : SSet.{u}) _ _ _ _ _ rfl rfl = _
      have haux : ∀ (u v : Obj.{u} (Δ[n] : SSet.{u}))
          (hu : collapseObj (Δ[n] : SSet.{u}) ⟨⟨0⟩⟩ = u)
          (hv : collapseObj (Δ[n] : SSet.{u}) ⟨⟨Fin.last (n + 1)⟩⟩ = v)
          (hu' : u = .source) (hv' : v = .target),
          collapseMapAux (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
            ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ u v hu hv =
          (nerveMap (maxPrefixOrderHom ⟨⟨0⟩⟩ (Nat.zero_le n)) ≫ (stdSimplex.isoNerve n).inv) ≫
            eqToHom (by rw [hu', hv']; rfl) := by
        rintro _ _ hu hv rfl rfl
        change eqToHom rfl ≫ nerveMap _ ≫ (stdSimplex.isoNerve n).inv ≫
            SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
          (nerveMap _ ≫ (stdSimplex.isoNerve n).inv) ≫ eqToHom rfl
        simp
      exact haux _ _ rfl rfl hc0 hc1
    have haux2 : ∀ (u v : Obj.{u} (forwardHom (Δ[n] : SSet.{u})))
        (hu : u = .source) (hv : v = .target),
        (walkingArrowMap.{u} (forwardHomToSelf (Δ[n] : SSet.{u}))).map u v ≫
          eqToHom (by rw [hu, hv]; rfl) =
        eqToHom (by rw [hu, hv]; rfl) ≫ forwardHomToSelf (Δ[n] : SSet.{u}) := by
      rintro _ _ rfl rfl
      change forwardHomToSelf (Δ[n] : SSet.{u}) ≫ eqToHom rfl = eqToHom rfl ≫ _
      simp
    have h3 := haux2 ((stdSimplexToForwardHom n).obj ⟨⟨0⟩⟩)
      ((stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩) h0 h1
    rw [hcollapse] at hm
    have hm2 : ((stdSimplexToForwardHom n).map ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ ≫
        (walkingArrowMap.{u} (forwardHomToSelf (Δ[n] : SSet.{u}))).map _ _) ≫
        eqToHom (by rw [h0, h1]; rfl) =
      nerveMap (maxPrefixOrderHom ⟨⟨0⟩⟩ (Nat.zero_le n)) ≫ (stdSimplex.isoNerve n).inv := by
      have hc0 : collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨0⟩⟩ = .source := by simp [collapseObj]
      have hc1 : collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
        simp [collapseObj]
      have := congrArg (· ≫ eqToHom (by
        change (collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨0⟩⟩ ⟶[SSet.{u}]
          collapseObj (n := n) (Δ[n] : SSet.{u}) ⟨⟨Fin.last (n + 1)⟩⟩) = Δ[n]
        rw [hc0, hc1]; rfl)) hm
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this
      exact this
    rw [Category.assoc, h3, ← Category.assoc] at hm2
    exact hm2
  rw [Category.assoc, Category.assoc, hm', ← Category.assoc]
  have hcomp_nerve : nerveMap (stdSimplexSectionOrderHom n) ≫
      nerveMap (maxPrefixOrderHom ⟨⟨0⟩⟩ (Nat.zero_le n)) = 𝟙 _ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact congrArg (fun F ↦ F.obj (s.obj a)) (stdSimplexSectionOrderHom_comp_maxPrefix n)
  rw [Category.assoc, ← Category.assoc (nerveMap _), hcomp_nerve, Category.id_comp, Iso.hom_inv_id]

/-- Simplicial map `nerve A ⊗ nerve B ⟶ nerve (A × B)` pairing functors componentwise. -/
private def nerveProdMap {A B : Type u} [Category.{u} A] [Category.{u} B] :
    nerve A ⊗ nerve B ⟶ nerve (A × B) where
  app _ := TypeCat.ofHom fun pq ↦ pq.1.prod' pq.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨p, q⟩
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)

/-- Poset homotopy `[1] × Hom_{C[Δ[n + 1]]}(i, n + 1) ⥤ Hom_{C[Δ[n + 1]]}(0, n + 1)`
sending `(0, q)` to `{0, …, i} ∪ q` and `(1, q)` to `{0, …, maxPrefix q, n + 1}`. -/
private def homotopyPathFunctor {n : ℕ}
    (i : SimplicialThickening (ULift.{u} (Fin (n + 2)))) (hi : i.as.down.val ≤ n) :
    ULift.{u} (Fin 2) ×
      (i ⟶ (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))) ⥤
      ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ ⟨⟨Fin.last (n + 1)⟩⟩) where
  obj tq :=
    if tq.1.down = 0 then
      { I := (Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦ r.down.val ≤ i.as.down.val) ∪ tq.2.I
        left := Or.inl (Nat.zero_le _)
        right := Or.inr tq.2.right
        left_le := fun _ _ ↦ Nat.zero_le _
        le_right := fun r _ ↦ Fin.le_last r.down }
    else
      (stdSimplexSectionOrderHom n).obj (ULift.up (maxPrefixVal i hi tq.2))
  map {a b} f :=
    ⟨ULift.up (PLift.up (fun r hr ↦ by
      dsimp only at hr ⊢
      have hle_t : a.1.down ≤ b.1.down := f.1.le
      have hle_q : a.2.I ⊆ b.2.I := f.2.hom.down.down
      by_cases ha : a.1.down = 0
      · by_cases hb : b.1.down = 0
        · simp only [ha, hb, ↓reduceIte, Set.mem_union] at hr ⊢
          exact hr.imp id (fun h ↦ hle_q h)
        · simp only [ha, hb, ↓reduceIte, Set.mem_union] at hr ⊢
          change r.down.val ≤ (maxPrefixVal i hi b.2).val ∨ r.down = Fin.last (n + 1)
          rcases hr with hr | hr
          · left
            have hi_le : (⟨i.as.down.val, by omega⟩ : Fin (n + 1)) ≤ maxPrefixVal i hi b.2 := by
              dsimp only [maxPrefixVal]
              apply Finset.le_max'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have : (⟨(⟨i.as.down.val, by omega⟩ : Fin (n + 1)).castSucc⟩ : ULift.{u} (Fin (n + 2))) =
                  i.as := by rcases i with ⟨⟨i⟩⟩; exact congrArg ULift.up (Fin.ext rfl)
              rw [this]; exact b.2.left
            exact le_trans hr hi_le
          · by_cases hrl : r.down = Fin.last (n + 1)
            · exact Or.inr hrl
            · left
              have hr_lt : r.down.val < n + 1 := by
                have := r.down.isLt
                have hne : r.down.val ≠ n + 1 := fun h ↦ hrl (Fin.ext (by simp [Fin.val_last, h]))
                omega
              have hmem : (⟨r.down.val, hr_lt⟩ : Fin (n + 1)) ∈
                  Finset.univ.filter (fun k : Fin (n + 1) ↦
                    (⟨k.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ b.2.I) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have : (⟨(⟨r.down.val, hr_lt⟩ : Fin (n + 1)).castSucc⟩ : ULift.{u} (Fin (n + 2))) =
                    r := by rcases r with ⟨r⟩; exact congrArg ULift.up (Fin.ext rfl)
                rw [this]; exact hle_q hr
              exact Finset.le_max' _ _ hmem
      · have hb : b.1.down ≠ 0 := by
          intro hb0
          have h1 : a.1.down ≤ 0 := hb0 ▸ hle_t
          exact ha (Fin.ext (Nat.eq_zero_of_le_zero h1))
        simp only [ha, hb, ↓reduceIte] at hr ⊢
        have hm : maxPrefixVal i hi a.2 ≤ maxPrefixVal i hi b.2 :=
          ((maxPrefixOrderHom i hi).map f.2).le
        exact ((stdSimplexSectionOrderHom n).map (homOfLE hm)).hom.down.down hr))⟩

private theorem homotopyPathFunctor_obj_I_zero {n : ℕ}
    (i : SimplicialThickening (ULift.{u} (Fin (n + 2)))) (hi : i.as.down.val ≤ n)
    (t : ULift.{u} (Fin 2)) (ht : t.down = 0)
    (q : i ⟶ (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))) :
    ((homotopyPathFunctor i hi).obj (t, q)).I =
      (Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦ r.down.val ≤ i.as.down.val) ∪ q.I := by
  dsimp only [homotopyPathFunctor]; simp only [ht, ↓reduceIte]

private theorem homotopyPathFunctor_obj_I_ne_zero {n : ℕ}
    (i : SimplicialThickening (ULift.{u} (Fin (n + 2)))) (hi : i.as.down.val ≤ n)
    (t : ULift.{u} (Fin 2)) (ht : t.down ≠ 0)
    (q : i ⟶ (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))) :
    ((homotopyPathFunctor i hi).obj (t, q)).I =
      Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦
        r.down.val ≤ (maxPrefixVal i hi q).val ∨ r.down = Fin.last (n + 1) := by
  dsimp only [homotopyPathFunctor]; simp only [ht, ↓reduceIte]; rfl

private theorem interval_union_iff {k m r l : ℕ} (hkm : k ≤ m) (hkl : k ≤ l) :
    (r ≤ k ∨ (k ≤ r ∧ (r ≤ m ∨ r = l))) ↔ (r ≤ m ∨ r = l) := by
  constructor
  · rintro (h | ⟨_, h | h⟩)
    · exact Or.inl (le_trans h hkm)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · by_cases hrk : r ≤ k
      · exact Or.inl hrk
      · exact Or.inr ⟨by omega, Or.inl h⟩
    · exact Or.inr ⟨h ▸ hkl, Or.inr h⟩

/-- Left-cylinder homotopy edge map `Δ[1] ⊗ Hom_{C[Δ[n + 1]]}(i, n + 1) ⟶ forwardHom Δ[n]`. -/
private def homotopyEdgeMap {n : ℕ}
    (i : SimplicialThickening (ULift.{u} (Fin (n + 2)))) (hi : i.as.down.val ≤ n) :
    (Δ[1] : SSet.{u}) ⊗
      (i ⟶[SSet.{u}] (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))) ⟶
      forwardHom (Δ[n] : SSet.{u}) :=
  ((stdSimplex.isoNerve 1).hom ⊗ₘ 𝟙 _) ≫
    nerveProdMap ≫
    nerveMap (homotopyPathFunctor i hi) ≫
    (stdSimplexToForwardHom n).map ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ ≫
    eqToHom (by
      rw [stdSimplexToForwardHom_obj n ⟨⟨0⟩⟩, stdSimplexToForwardHom_obj n ⟨⟨Fin.last (n + 1)⟩⟩]
      have h0 : collapseObj (n := n) (forwardHom (Δ[n] : SSet.{u})) ⟨⟨0⟩⟩ = .source := by
        simp [collapseObj]
      have h1 : collapseObj (n := n) (forwardHom (Δ[n] : SSet.{u})) ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
        simp [collapseObj]
      rw [h0, h1]; rfl)

private def homotopyU {n : ℕ}
    {i k : SimplicialThickening (ULift.{u} (Fin (n + 2)))}
    {d : SimplexCategoryᵒᵖ}
    (tN : (nerve (ULift.{u} (Fin 2))).obj d)
    (p : (i ⟶[SSet.{u}] k).obj d) :
    (nerve (((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ k))).obj d where
  obj a :=
    if (tN.obj a).down = 0 then
      { I := (Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦ r.down.val ≤ i.as.down.val) ∪ (p.obj a).I
        left := Or.inl (Nat.zero_le _)
        right := Or.inr (p.obj a).right
        left_le := fun _ _ ↦ Nat.zero_le _
        le_right := fun r hr ↦ by
          rcases hr with h | h
          · exact le_trans h (SimplicialThickening.Path.le (p.obj a))
          · exact (p.obj a).le_right r h }
    else
      { I := Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦ r.down.val ≤ k.as.down.val
        left := Nat.zero_le _
        right := show k.as.down.val ≤ k.as.down.val from le_refl _
        left_le := fun _ _ ↦ Nat.zero_le _
        le_right := fun _ hr ↦ hr }
  map {a b} f :=
    ⟨ULift.up (PLift.up (fun r hr ↦ by
      have hle_t : (tN.obj a).down ≤ (tN.obj b).down := (tN.map f).le
      by_cases ha : (tN.obj a).down = 0
      · by_cases hb : (tN.obj b).down = 0
        · simp only [ha, hb, ↓reduceIte, Set.mem_union] at hr ⊢
          exact hr.imp id (fun h ↦ (p.map f).hom.down.down h)
        · simp only [ha, hb, ↓reduceIte, Set.mem_union] at hr ⊢
          rcases hr with h | h
          · exact le_trans h (SimplicialThickening.Path.le (p.obj a))
          · exact (p.obj a).le_right r h
      · have hb : (tN.obj b).down ≠ 0 := by
          intro hb0
          have h1 : (tN.obj a).down ≤ 0 := hb0 ▸ hle_t
          exact ha (Fin.ext (Nat.eq_zero_of_le_zero h1))
        simp only [ha, hb, ↓reduceIte] at hr ⊢
        exact hr))⟩

private def homotopyU' {n : ℕ}
    (k : SimplicialThickening (ULift.{u} (Fin (n + 2))))
    (d : SimplexCategoryᵒᵖ) :
    (nerve (((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ k))).obj d where
  obj _ :=
    { I := Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦ r.down.val ≤ k.as.down.val
      left := Nat.zero_le _
      right := show k.as.down.val ≤ k.as.down.val from le_refl _
      left_le := fun _ _ ↦ Nat.zero_le _
      le_right := fun _ hr ↦ hr }
  map _ := ⟨ULift.up (PLift.up (fun _ h ↦ h))⟩

private def homotopyV {n : ℕ}
    {k : SimplicialThickening (ULift.{u} (Fin (n + 2)))} (hk : k.as.down.val ≤ n)
    {d : SimplexCategoryᵒᵖ}
    (tN : (nerve (ULift.{u} (Fin 2))).obj d)
    (q : (k ⟶[SSet.{u}] (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))).obj d) :
    (nerve (k ⟶ (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))))).obj d where
  obj a :=
    if (tN.obj a).down = 0 then q.obj a
    else
      { I := Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦
          k.as.down.val ≤ r.down.val ∧
            (r.down.val ≤ (maxPrefixVal k hk (q.obj a)).val ∨ r.down = Fin.last (n + 1))
        left := ⟨le_refl _, Or.inl (by
          dsimp only [maxPrefixVal]
          have hkmem : (⟨k.as.down.val, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ∈
              Finset.univ.filter (fun m : Fin (n + 1) ↦
                (⟨m.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ (q.obj a).I) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have : (⟨(⟨k.as.down.val, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc⟩ :
                ULift.{u} (Fin (n + 2))) = k.as := by
              rcases k with ⟨⟨k⟩⟩; exact congrArg ULift.up (Fin.ext rfl)
            rw [this]; exact (q.obj a).left
          exact Finset.le_max' _ _ hkmem)⟩
        right := ⟨by simp [Fin.val_last]; omega, Or.inr rfl⟩
        left_le := fun _ hr ↦ hr.1
        le_right := fun r _ ↦ Fin.le_last r.down }
  map {a b} f :=
    ⟨ULift.up (PLift.up (fun r hr ↦ by
      have hle_t : (tN.obj a).down ≤ (tN.obj b).down := (tN.map f).le
      by_cases ha : (tN.obj a).down = 0
      · by_cases hb : (tN.obj b).down = 0
        · simp only [ha, hb, ↓reduceIte] at hr ⊢
          exact (q.map f).hom.down.down hr
        · simp only [ha, hb, ↓reduceIte, Set.mem_ofPred_eq] at hr ⊢
          refine ⟨(q.obj a).left_le r hr, ?_⟩
          by_cases hrl : r.down = Fin.last (n + 1)
          · exact Or.inr hrl
          · left
            have hr_lt : r.down.val < n + 1 := by
              have := r.down.isLt
              have hne : r.down.val ≠ n + 1 := fun h ↦ hrl (Fin.ext (by simp [Fin.val_last, h]))
              omega
            have hmem : (⟨r.down.val, hr_lt⟩ : Fin (n + 1)) ∈
                Finset.univ.filter (fun m : Fin (n + 1) ↦
                  (⟨m.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ (q.obj b).I) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have : (⟨(⟨r.down.val, hr_lt⟩ : Fin (n + 1)).castSucc⟩ : ULift.{u} (Fin (n + 2))) =
                  r := by rcases r with ⟨r⟩; exact congrArg ULift.up (Fin.ext rfl)
              rw [this]; exact (q.map f).hom.down.down hr
            exact Finset.le_max' _ _ hmem
      · have hb : (tN.obj b).down ≠ 0 := by
          intro hb0
          have h1 : (tN.obj a).down ≤ 0 := hb0 ▸ hle_t
          exact ha (Fin.ext (Nat.eq_zero_of_le_zero h1))
        simp only [ha, hb, ↓reduceIte, Set.mem_ofPred_eq] at hr ⊢
        refine ⟨hr.1, hr.2.imp (fun h ↦ le_trans h ?_) id⟩
        exact ((maxPrefixOrderHom k hk).map (q.map f)).le))⟩

private theorem homotopyEdgeMap_comp_left {n : ℕ}
    {i k : SimplicialThickening (ULift.{u} (Fin (n + 2)))}
    (hi : i.as.down.val ≤ n) (hk : k.as.down.val ≤ n)
    (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj d)
    (p : (i ⟶[SSet.{u}] k).obj d)
    (q : (k ⟶[SSet.{u}] (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))).obj d) :
    (homotopyEdgeMap i hi).app d (t, (eComp SSet.{u} i k ⟨⟨Fin.last (n + 1)⟩⟩).app d (p, q)) =
      (homotopyEdgeMap k hk).app d (t, q) := by
  let j : SimplicialThickening (ULift.{u} (Fin (n + 2))) := ⟨⟨Fin.last (n + 1)⟩⟩
  let z0 : SimplicialThickening (ULift.{u} (Fin (n + 2))) := ⟨⟨0⟩⟩
  have hz0 : (stdSimplexToForwardHom n).obj z0 = .source := by
    rw [stdSimplexToForwardHom_obj]; simp [collapseObj, z0]
  have hk0 : (stdSimplexToForwardHom n).obj k = .source := by
    rw [stdSimplexToForwardHom_obj]; simp [collapseObj, hk]
  let tN : (nerve (ULift.{u} (Fin 2))).obj d := (stdSimplex.isoNerve 1).hom.app d t
  let u := homotopyU tN p
  let u' := homotopyU' k d
  let v := homotopyV hk tN q
  have hk_le_all : ∀ a, k.as.down.val ≤ (maxPrefixVal k hk (q.obj a)).val := by
    intro a
    dsimp only [maxPrefixVal]
    have hkmem : (⟨k.as.down.val, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ∈
        Finset.univ.filter (fun m : Fin (n + 1) ↦
          (⟨m.castSucc⟩ : ULift.{u} (Fin (n + 2))) ∈ (q.obj a).I) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : (⟨(⟨k.as.down.val, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc⟩ :
          ULift.{u} (Fin (n + 2))) = k.as := by
        rcases k with ⟨⟨k⟩⟩; exact congrArg ULift.up (Fin.ext rfl)
      rw [this]; exact (q.obj a).left
    exact Finset.le_max' _ _ hkmem
  have hcomp_L : (eComp SSet.{u} z0 k j).app d (u, v) =
      (nerveMap (homotopyPathFunctor i hi)).app d
        (tN.prod' ((eComp SSet.{u} i k j).app d (p, q))) := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_)
      (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
    apply SimplicialThickening.Path.ext
    ext ⟨r⟩
    have hmp : maxPrefixVal i hi (p.obj a ≫ q.obj a) = maxPrefixVal k hk (q.obj a) :=
      congrArg ULift.down (maxPrefixOrderHom_comp_left hi hk (p.obj a) (q.obj a))
    have hcomp_obj : ((eComp SSet.{u} i k j).app d (p, q)).obj a = p.obj a ≫ q.obj a := rfl
    change ⟨r⟩ ∈ (u.obj a).I ∪ (v.obj a).I ↔
      ⟨r⟩ ∈ ((homotopyPathFunctor i hi).obj (tN.obj a, ((eComp SSet.{u} i k j).app d (p, q)).obj a)).I
    rw [hcomp_obj]
    by_cases ht : (tN.obj a).down = 0
    · rw [homotopyPathFunctor_obj_I_zero i hi _ ht]
      have huI : (u.obj a).I = (Set.ofPred fun s : ULift.{u} (Fin (n + 2)) ↦ s.down.val ≤ i.as.down.val) ∪ (p.obj a).I := by
        dsimp only [u, homotopyU]; simp only [ht, ↓reduceIte]
      have hvI : (v.obj a).I = (q.obj a).I := by
        dsimp only [v, homotopyV]; simp only [ht, ↓reduceIte]
      rw [huI, hvI]
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      change (r.val ≤ i.as.down.val ∨ ⟨r⟩ ∈ (p.obj a).I) ∨ ⟨r⟩ ∈ (q.obj a).I ↔
        r.val ≤ i.as.down.val ∨ ⟨r⟩ ∈ (p.obj a).I ∨ ⟨r⟩ ∈ (q.obj a).I
      tauto
    · rw [homotopyPathFunctor_obj_I_ne_zero i hi _ ht]
      have huI : (u.obj a).I = Set.ofPred fun s : ULift.{u} (Fin (n + 2)) ↦ s.down.val ≤ k.as.down.val := by
        dsimp only [u, homotopyU]; simp only [ht, ↓reduceIte]
      have hvI : (v.obj a).I = Set.ofPred fun s : ULift.{u} (Fin (n + 2)) ↦
          k.as.down.val ≤ s.down.val ∧ (s.down.val ≤ (maxPrefixVal k hk (q.obj a)).val ∨ s.down = Fin.last (n + 1)) := by
        dsimp only [v, homotopyV]; simp only [ht, ↓reduceIte]
      rw [huI, hvI]
      simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_last]
      rw [congrArg Fin.val hmp]
      exact interval_union_iff (hk_le_all a) (le_trans hk (Nat.le_succ n))
  have hcomp_R : (eComp SSet.{u} z0 k j).app d (u', v) =
      (nerveMap (homotopyPathFunctor k hk)).app d (tN.prod' q) := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_)
      (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
    apply SimplicialThickening.Path.ext
    ext ⟨r⟩
    change ⟨r⟩ ∈ (u'.obj a).I ∪ (v.obj a).I ↔
      ⟨r⟩ ∈ ((homotopyPathFunctor k hk).obj (tN.obj a, q.obj a)).I
    by_cases ht : (tN.obj a).down = 0
    · rw [homotopyPathFunctor_obj_I_zero k hk _ ht]
      have hvI : (v.obj a).I = (q.obj a).I := by dsimp only [v, homotopyV]; simp only [ht, ↓reduceIte]
      rw [hvI]; rfl
    · rw [homotopyPathFunctor_obj_I_ne_zero k hk _ ht]
      have hu'I : (u'.obj a).I = Set.ofPred fun s : ULift.{u} (Fin (n + 2)) ↦ s.down.val ≤ k.as.down.val := rfl
      have hvI : (v.obj a).I = Set.ofPred fun s : ULift.{u} (Fin (n + 2)) ↦
          k.as.down.val ≤ s.down.val ∧ (s.down.val ≤ (maxPrefixVal k hk (q.obj a)).val ∨ s.down = Fin.last (n + 1)) := by
        dsimp only [v, homotopyV]; simp only [ht, ↓reduceIte]
      rw [hu'I, hvI]
      simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_last]
      exact interval_union_iff (hk_le_all a) (le_trans hk (Nat.le_succ n))
  have hmc := (stdSimplexToForwardHom n).map_comp z0 k j
  have hm_u : ((stdSimplexToForwardHom n).map z0 k).app d u =
      ((stdSimplexToForwardHom n).map z0 k).app d u' := by
    have hsub : Subsingleton (((stdSimplexToForwardHom n).obj z0 ⟶[SSet.{u}]
        (stdSimplexToForwardHom n).obj k).obj d) := by
      rw [hz0, hk0]
      exact ⟨fun x y ↦ by
        have hx : SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm y := toUnit_unique _ _
        exact SSet.yonedaEquiv.symm.injective hx⟩
    exact Subsingleton.elim _ _
  have hval_eq : ((stdSimplexToForwardHom n).map z0 j).app d ((eComp SSet.{u} z0 k j).app d (u, v)) =
      ((stdSimplexToForwardHom n).map z0 j).app d ((eComp SSet.{u} z0 k j).app d (u', v)) := by
    have h1 := congrArg (fun F ↦ F.app d (u, v)) hmc
    have h2 := congrArg (fun F ↦ F.app d (u', v)) hmc
    change ((stdSimplexToForwardHom n).map z0 j).app d ((eComp SSet.{u} z0 k j).app d (u, v)) =
      (eComp SSet.{u} _ _ _).app d (((stdSimplexToForwardHom n).map z0 k).app d u,
        ((stdSimplexToForwardHom n).map k j).app d v) at h1
    change ((stdSimplexToForwardHom n).map z0 j).app d ((eComp SSet.{u} z0 k j).app d (u', v)) =
      (eComp SSet.{u} _ _ _).app d (((stdSimplexToForwardHom n).map z0 k).app d u',
        ((stdSimplexToForwardHom n).map k j).app d v) at h2
    rw [h1, h2, hm_u]
  have hj1 : (stdSimplexToForwardHom n).obj j = .target := by
    rw [stdSimplexToForwardHom_obj]; simp [collapseObj, j]
  change (eqToHom (by rw [hz0, hj1]; rfl) :
      ((stdSimplexToForwardHom n).obj z0 ⟶[SSet.{u}] (stdSimplexToForwardHom n).obj j) ⟶ _).app d
      (((stdSimplexToForwardHom n).map z0 j).app d
        ((nerveMap (homotopyPathFunctor i hi)).app d
          (tN.prod' ((eComp SSet.{u} i k j).app d (p, q))))) =
    (eqToHom (by rw [hz0, hj1]; rfl) :
      ((stdSimplexToForwardHom n).obj z0 ⟶[SSet.{u}] (stdSimplexToForwardHom n).obj j) ⟶ _).app d
      (((stdSimplexToForwardHom n).map z0 j).app d
        ((nerveMap (homotopyPathFunctor k hk)).app d (tN.prod' q)))
  rw [← hcomp_L, ← hcomp_R, hval_eq]

private abbrev homotopyTarget (n : ℕ) : SSet.{u} :=
  (ihom (Δ[1] : SSet.{u})).obj (forwardHom (Δ[n] : SSet.{u}))

private def stdSimplexHomotopyMapAux (n : ℕ)
    (i j : cosimplicialThickening.{u}.obj ⦋n + 1⦌)
    (u v : Obj.{u} (homotopyTarget.{u} n))
    (hu : collapseObj (homotopyTarget.{u} n) i = u)
    (hv : collapseObj (homotopyTarget.{u} n) j = v) :
    (i ⟶[SSet.{u}] j) ⟶ (u ⟶[SSet.{u}] v) :=
  match u, v, hu, hv with
  | .source, .source, _, _ => toUnit _
  | .source, .target, hi, hj =>
      eqToHom (by rw [eq_last_of_not_le j (not_le_of_collapseObj_eq_target hj)]) ≫
        MonoidalClosed.curry (homotopyEdgeMap i (le_of_collapseObj_eq_source hi))
  | .target, .source, hi, hj =>
      have hlt : j.as < i.as := by
        have h1 := not_le_of_collapseObj_eq_target hi
        have h2 := le_of_collapseObj_eq_source hj
        change j.as.down.val < i.as.down.val; omega
      (simplicialThickening_isInitial_of_lt i j hlt).to _
  | .target, .target, _, _ => toUnit _

/-- Simplicial functor `C[Δ[n + 1]] ⟶ walkingArrow ((ihom Δ[1]).obj (forwardHom Δ[n]))`
encoding the homotopy from `𝟙 (forwardHom Δ[n])` to `forwardHomToSelf Δ[n] ≫ stdSimplexSection n`. -/
private def stdSimplexHomotopyThickening (n : ℕ) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ walkingArrow.{u} (homotopyTarget.{u} n) where
  obj := collapseObj (homotopyTarget.{u} n)
  map i j := stdSimplexHomotopyMapAux n i j
    (collapseObj (homotopyTarget.{u} n) i) (collapseObj (homotopyTarget.{u} n) j) rfl rfl
  map_id i := by
    have haux : ∀ (u : Obj.{u} (homotopyTarget.{u} n)) (hu : collapseObj (homotopyTarget.{u} n) i = u),
        eId SSet.{u} i ≫ stdSimplexHomotopyMapAux n i i u u hu hu = eId SSet.{u} u := by
      intro u hu; cases u <;> exact toUnit_unique _ _
    exact haux (collapseObj (homotopyTarget.{u} n) i) rfl
  map_comp i k j := by
    let T := homotopyTarget.{u} n
    have haux : ∀ (u w v : Obj.{u} T)
        (hu : collapseObj T i = u) (hw : collapseObj T k = w) (hv : collapseObj T j = v),
        eComp SSet.{u} i k j ≫ stdSimplexHomotopyMapAux n i j u v hu hv =
          (stdSimplexHomotopyMapAux n i k u w hu hw ⊗ₘ
            stdSimplexHomotopyMapAux n k j w v hw hv) ≫ eComp SSet.{u} u w v := by
      rintro u w v hu hw hv
      cases u <;> cases w <;> cases v
      · exact toUnit_unique _ _
      · have hi := le_of_collapseObj_eq_source hu
        have hk := le_of_collapseObj_eq_source hw
        have hj := not_le_of_collapseObj_eq_target hv
        have hj_last := eq_last_of_not_le j hj
        subst hj_last
        change eComp SSet.{u} i k ⟨⟨Fin.last (n + 1)⟩⟩ ≫
            (eqToHom rfl ≫ MonoidalClosed.curry (homotopyEdgeMap i hi)) =
          (toUnit _ ⊗ₘ (eqToHom rfl ≫ MonoidalClosed.curry (homotopyEdgeMap k hk))) ≫
            (λ_ T).hom
        simp only [eqToHom_refl, Category.id_comp]
        have hR_simp : (toUnit (i ⟶[SSet.{u}] k) ⊗ₘ MonoidalClosed.curry (homotopyEdgeMap k hk)) ≫
            (λ_ T).hom = snd (i ⟶[SSet.{u}] k) _ ≫ MonoidalClosed.curry (homotopyEdgeMap k hk) := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl
        rw [hR_simp]
        rw [← MonoidalClosed.curry_uncurry (eComp SSet.{u} i k ⟨⟨Fin.last (n + 1)⟩⟩ ≫ _),
          ← MonoidalClosed.curry_uncurry (snd (i ⟶[SSet.{u}] k) _ ≫ _)]
        congr 1
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨p, q⟩⟩
        exact homotopyEdgeMap_comp_left hi hk d t p q
      · have hlt : j.as < k.as := by
          have h1 := not_le_of_collapseObj_eq_target hw
          have h2 := le_of_collapseObj_eq_source hv
          change j.as.down.val < k.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorLeft _) _
          (simplicialThickening_isInitial_of_lt k j hlt)).hom_ext _ _
      · have hi := le_of_collapseObj_eq_source hu
        have hk := not_le_of_collapseObj_eq_target hw
        have hj := not_le_of_collapseObj_eq_target hv
        have hk_last := eq_last_of_not_le k hk
        have hj_last := eq_last_of_not_le j hj
        subst hk_last; subst hj_last
        change eComp SSet.{u} i ⟨⟨Fin.last (n + 1)⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ ≫
            (eqToHom rfl ≫ MonoidalClosed.curry (homotopyEdgeMap i hi)) =
          ((eqToHom rfl ≫ MonoidalClosed.curry (homotopyEdgeMap i hi)) ⊗ₘ toUnit _) ≫
            (ρ_ T).hom
        simp only [eqToHom_refl, Category.id_comp]
        let l : SimplicialThickening (ULift.{u} (Fin (n + 2))) := ⟨⟨Fin.last (n + 1)⟩⟩
        have hR_simp : (MonoidalClosed.curry (homotopyEdgeMap i hi) ⊗ₘ toUnit _) ≫
            (ρ_ T).hom =
            fst (i ⟶[SSet.{u}] l) (l ⟶[SSet.{u}] l) ≫
              MonoidalClosed.curry (homotopyEdgeMap i hi) := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl
        rw [hR_simp]
        rw [← MonoidalClosed.curry_uncurry (eComp SSet.{u} i ⟨⟨Fin.last (n + 1)⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩ ≫ _),
          ← MonoidalClosed.curry_uncurry (fst _ _ ≫ _)]
        congr 1
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨p, q⟩⟩
        have hq_eq : ∀ a, (q.obj a).I = {(⟨Fin.last (n + 1)⟩ : ULift.{u} (Fin (n + 2)))} := fun a ↦ by
          ext ⟨r⟩
          constructor
          · intro hr
            exact Set.mem_singleton_iff.2 (congrArg ULift.up
              (le_antisymm ((q.obj a).le_right ⟨r⟩ hr) ((q.obj a).left_le ⟨r⟩ hr)))
          · intro hr; rw [Set.mem_singleton_iff.1 hr]; exact (q.obj a).left
        have hpq : (eComp SSet.{u} i
              (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))
              (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2))))).app d (p, q) = p := by
          refine CategoryTheory.Functor.ext (fun a ↦ ?_)
            (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
          apply SimplicialThickening.Path.ext
          ext r
          change r ∈ (p.obj a).I ∪ (q.obj a).I ↔ r ∈ (p.obj a).I
          simp only [Set.mem_union, hq_eq a, Set.mem_singleton_iff, or_iff_left_iff_imp]
          intro hr; rw [hr]; exact (p.obj a).right
        change (homotopyEdgeMap i hi).app d
            (t, (eComp SSet.{u} i ⟨⟨Fin.last (n + 1)⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩).app d (p, q)) =
          (homotopyEdgeMap i hi).app d (t, p)
        rw [hpq]
      · have hlt : k.as < i.as := by
          have h1 := not_le_of_collapseObj_eq_target hu
          have h2 := le_of_collapseObj_eq_source hw
          change k.as.down.val < i.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorRight _) _
          (simplicialThickening_isInitial_of_lt i k hlt)).hom_ext _ _
      · have hlt : k.as < i.as := by
          have h1 := not_le_of_collapseObj_eq_target hu
          have h2 := le_of_collapseObj_eq_source hw
          change k.as.down.val < i.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorRight _) _
          (simplicialThickening_isInitial_of_lt i k hlt)).hom_ext _ _
      · have hlt : j.as < k.as := by
          have h1 := not_le_of_collapseObj_eq_target hw
          have h2 := le_of_collapseObj_eq_source hv
          change j.as.down.val < k.as.down.val; omega
        exact (IsInitial.isInitialObj (tensorLeft _) _
          (simplicialThickening_isInitial_of_lt k j hlt)).hom_ext _ _
      · exact toUnit_unique _ _
    exact haux (collapseObj T i) (collapseObj T k) (collapseObj T j) rfl rfl rfl

/-- `forwardHomToSelf Δ[n]` has a simplicial homotopy inverse, hence is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_forwardHomToSelf_stdSimplex (n : ℕ) :
    simplicialGeometricWeakEquivalences (forwardHomToSelf (Δ[n] : SSet.{u})) := by
  let H := forwardHom (Δ[n] : SSet.{u})
  let T : SSet.{u} := homotopyTarget.{u} n
  have hpush : IsPushout
      (coherentRealization.map (simplicialRightConeDiagram.app (Δ[n] : SSet.{u})))
      (coherentRealization.map (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))
      (coherentRealization.map (pushout.inl (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))))
      (coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))) := by
    have : PreservesColimits coherentRealization.{u} :=
      coherentRealizationAdjunction.leftAdjoint_preservesColimits
    exact coherentRealization.map_isPushout (IsPushout.of_hasPushout _ _)
  let topMap : coherentRealization.obj (simplicialRightCone (Δ[n] : SSet.{u})) ⟶ walkingArrow.{u} T :=
    coherentRealization.map (simplicialJoinStdIso n 0).hom ≫
      coherentRealizationStdSimplexIso.{u}.hom.app ⦋n + 1⦌ ≫
      stdSimplexHomotopyThickening n
  let botMap : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ walkingArrow.{u} T :=
    walkingArrowPointFunctor T .source
  have hsq : coherentRealization.map (simplicialRightConeDiagram.app (Δ[n] : SSet.{u})) ≫ topMap =
      coherentRealization.map (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) ≫ botMap := by
    dsimp only [topMap, botMap]
    rw [← Category.assoc, ← coherentRealization.map_comp]
    change coherentRealization.map (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫
        (simplicialJoinStdIso n 0).hom) ≫ _ = _
    rw [simplicialJoinStdIso_inl]
    have hfrom : stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hfrom]
    change (coherentRealization.map
        (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)) ≫
        coherentRealizationStdSimplexIso.hom.app
          (AugmentedSimplexCategory.tensorObjOf ⦋n⦌ ⦋0⦌)) ≫ stdSimplexHomotopyThickening n = _
    rw [coherentRealizationStdSimplexIso_hom_naturality, Category.assoc]
    unfold walkingArrowPointFunctor
    conv_rhs =>
      rw [← Category.assoc,
        coherentRealizationStdSimplexIso_hom_naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
        Category.assoc]
    congr 1
    refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) (fun _ _ ↦ ?_)
    · have hi : ((cosimplicialThickening.{u}.map
          (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)).obj i).as.down.val ≤ n := by
        have hv : ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i.as.down).val =
            i.as.down.val := congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ i.as.down)
        change ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i.as.down).val ≤ n
        rw [hv]; exact Nat.le_of_lt_succ i.as.down.isLt
      change collapseObj T _ = .source
      simp [collapseObj, hi]
    · exact toUnit_unique _ _
  let descF : coherentRealization.obj (directedSuspension (Δ[n] : SSet.{u})) ⟶ walkingArrow.{u} T :=
    hpush.desc topMap botMap hsq
  let wF : walkingArrow.{u} H ⟶ walkingArrow.{u} T :=
    (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).hom ≫ descF
  have hv_src : (coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))).obj
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) =
      twoVertexSource (directedSuspensionProj (Δ[n] : SSet.{u}))
        (directedSuspensionFiberZeroIso (Δ[n] : SSet.{u})) := by
    apply eq_twoVertexSource_of_over_zero
    have hcomp := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ intervalCat.{u} ↦
      (K.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)).down)
      (overInterval_comp (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))
        (directedSuspensionProj (Δ[n] : SSet.{u})))
    rw [directedSuspensionProj, pushout.inr_desc] at hcomp
    exact hcomp.trans (overInterval_stdPoint 0 _)
  have hw_src : wF.obj .source = .source := by
    have h1 : coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))) ≫ descF = botMap :=
      hpush.inr_desc topMap botMap hsq
    change descF.obj (twoVertexSource _ _) = Obj.source
    rw [← hv_src]
    have := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ walkingArrow.{u} T ↦
      K.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)) h1
    exact this.trans rfl
  have hw_tgt : wF.obj .target = .target := by
    have hcomp : stdSimplexToForwardHom n ≫ wF = stdSimplexHomotopyThickening n := by
      dsimp only [stdSimplexToForwardHom, wF]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        coherentRealization.map_comp, Category.assoc, hpush.inl_desc]
      dsimp only [topMap]
      rw [← coherentRealization.map_comp_assoc, Iso.inv_hom_id, coherentRealization.map_id,
        Category.id_comp, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have h := congrArg (fun K : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ walkingArrow.{u} T ↦
      K.obj ⟨⟨Fin.last (n + 1)⟩⟩) hcomp
    have h1 : (stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
      rw [stdSimplexToForwardHom_obj]; simp [collapseObj]
    change wF.obj ((stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩) =
      collapseObj T ⟨⟨Fin.last (n + 1)⟩⟩ at h
    rw [h1] at h
    exact h.trans (by simp [collapseObj])
  let hCurry : H ⟶ T :=
    wF.map .source .target ≫ eqToHom (by rw [hw_src, hw_tgt]; rfl)
  have hwF_eq : wF = walkingArrowMap.{u} hCurry := by
    apply WalkingArrow.ext H hw_src hw_tgt
    change wF.map .source .target ≫ eqToHom _ = hCurry
    rfl
  have hcomp_wF : stdSimplexToForwardHom n ≫ walkingArrowMap.{u} hCurry =
      stdSimplexHomotopyThickening n := by
    rw [← hwF_eq]
    dsimp only [stdSimplexToForwardHom, wF]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      coherentRealization.map_comp, Category.assoc, hpush.inl_desc]
    dsimp only [topMap]
    rw [← coherentRealization.map_comp_assoc, Iso.inv_hom_id, coherentRealization.map_id,
      Category.id_comp, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  let hMap : H ⊗ (Δ[1] : SSet.{u}) ⟶ H :=
    (β_ H (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry hCurry
  let pt (eps : Fin 2) : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ eps)
  let ev (eps : Fin 2) : T ⟶ H :=
    (λ_ T).inv ≫ (pt eps ⊗ₘ 𝟙 T) ≫ (ihom.ev (Δ[1] : SSet.{u})).app H
  have h_end (eps : Fin 2) :
      (if eps = 0 then SSet.ι₀ else SSet.ι₁) ≫ hMap = hCurry ≫ ev eps := by
    dsimp only [hMap, ev]
    have hpt : (if eps = 0 then (SSet.ι₀ : H ⟶ H ⊗ Δ[1]) else SSet.ι₁) ≫
          (β_ H (Δ[1] : SSet.{u})).hom =
        (λ_ H).inv ≫ (pt eps ⊗ₘ 𝟙 H) := by
      fin_cases eps <;> (apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl)
    rw [← Category.assoc, hpt]
    change ((λ_ H).inv ≫ (pt eps ⊗ₘ 𝟙 H)) ≫
        (Δ[1] ◁ hCurry) ≫ (ihom.ev (Δ[1] : SSet.{u})).app H = _
    rw [Category.assoc, ← id_tensorHom, ← Category.assoc (pt eps ⊗ₘ 𝟙 H),
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    have hnat : (λ_ H).inv ≫ (pt eps ⊗ₘ hCurry) =
        hCurry ≫ (λ_ T).inv ≫ (pt eps ⊗ₘ 𝟙 T) := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc, hnat]
    simp only [Category.assoc]
  have hcur_ev {X : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⊗ X ⟶ H) (eps : Fin 2) :
      MonoidalClosed.curry g ≫ ev eps =
        (λ_ X).inv ≫ (pt eps ⊗ₘ 𝟙 X) ≫ g := by
    dsimp only [ev]
    have hnat : (λ_ X).inv ≫ (pt eps ⊗ₘ MonoidalClosed.curry g) =
        MonoidalClosed.curry g ≫ (λ_ T).inv ≫ (pt eps ⊗ₘ 𝟙 T) := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc (λ_ T).inv, ← Category.assoc (MonoidalClosed.curry g), ← hnat,
      Category.assoc]
    congr 1
    conv_rhs => rw [← MonoidalClosed.uncurry_curry g]
    change (pt eps ⊗ₘ MonoidalClosed.curry g) ≫ (ihom.ev (Δ[1] : SSet.{u})).app H =
      (pt eps ⊗ₘ 𝟙 X) ≫ (Δ[1] ◁ MonoidalClosed.curry g) ≫ (ihom.ev (Δ[1] : SSet.{u})).app H
    rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
  have h0_eq : SSet.ι₀ ≫ hMap = 𝟙 H := by
    have he0 : SSet.ι₀ ≫ hMap = hCurry ≫ ev 0 := h_end 0
    rw [he0]
    suffices hw : walkingArrowMap.{u} (hCurry ≫ ev 0) = 𝟙 (walkingArrow.{u} H) by
      have hm := enrichedFunctor_congr_map hw Obj.source Obj.target
      change (hCurry ≫ ev 0) ≫ eqToHom rfl = 𝟙 H at hm
      simpa using hm
    apply (cancel_epi (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv).1
    rw [Category.comp_id]
    apply hpush.hom_ext
    · apply (cancel_epi (coherentRealization.map (simplicialJoinStdIso n 0).inv)).1
      apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 1⦌)).1
      have hL : coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 1⦌ ≫
          coherentRealization.map (simplicialJoinStdIso n 0).inv ≫
          coherentRealization.map (pushout.inl (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))) ≫
          (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv =
          stdSimplexToForwardHom n := by
        dsimp only [stdSimplexToForwardHom]
        rw [coherentRealization.map_comp, Category.assoc]
      have hLHS_rw : coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 1⦌ ≫
          coherentRealization.map (simplicialJoinStdIso n 0).inv ≫
          coherentRealization.map (pushout.inl (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))) ≫
          (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv ≫
          walkingArrowMap.{u} (hCurry ≫ ev 0) =
          stdSimplexToForwardHom n ≫ walkingArrowMap.{u} (hCurry ≫ ev 0) := by
        rw [← hL]; simp only [Category.assoc]
      rw [hLHS_rw, hL, walkingArrowMap_comp hCurry (ev 0), ← Category.assoc, hcomp_wF]
      have hobj_eq : ∀ i : cosimplicialThickening.{u}.obj ⦋n + 1⦌,
          (stdSimplexHomotopyThickening n ≫ walkingArrowMap.{u} (ev 0)).obj i =
            (stdSimplexToForwardHom n).obj i := fun i ↦ by
        rw [stdSimplexToForwardHom_obj]
        change (walkingArrowMap.{u} (ev 0)).obj (collapseObj T i) = collapseObj H i
        dsimp only [collapseObj]; split_ifs <;> rfl
      refine EnrichedFunctor.ext SSet.{u} hobj_eq (fun i j ↦ ?_)
      have hsub_src : ∀ {A : SSet.{u}} (x y : Obj.{u} H) (hx : x = .source) (hy : y = .source)
          (g₁ g₂ : A ⟶ (x ⟶[SSet.{u}] y)), g₁ = g₂ := by
        rintro _ _ _ rfl rfl g₁ g₂; exact toUnit_unique g₁ g₂
      have hsub_tgt : ∀ {A : SSet.{u}} (x y : Obj.{u} H) (hx : x = .target) (hy : y = .target)
          (g₁ g₂ : A ⟶ (x ⟶[SSet.{u}] y)), g₁ = g₂ := by
        rintro _ _ _ rfl rfl g₁ g₂; exact toUnit_unique g₁ g₂
      have haux : ∀ (u v : Obj.{u} T) (hu : collapseObj T i = u) (hv : collapseObj T j = v),
          ((stdSimplexHomotopyThickening n ≫ walkingArrowMap.{u} (ev 0)).map i j) ≫
            eqToHom (by rw [hobj_eq i, hobj_eq j]) = (stdSimplexToForwardHom n).map i j := by
        intro u v hu hv
        cases u <;> cases v
        · have hi0 : (stdSimplexToForwardHom n).obj i = .source := by
            rw [stdSimplexToForwardHom_obj]; dsimp only [collapseObj] at hu ⊢
            split_ifs at hu ⊢; rfl
          have hj0 : (stdSimplexToForwardHom n).obj j = .source := by
            rw [stdSimplexToForwardHom_obj]; dsimp only [collapseObj] at hv ⊢
            split_ifs at hv ⊢; rfl
          exact hsub_src _ _ hi0 hj0 _ _
        · have hi := le_of_collapseObj_eq_source hu
          have hj := not_le_of_collapseObj_eq_target hv
          have hj_last := eq_last_of_not_le j hj
          subst hj_last
          have hi0 : (stdSimplexToForwardHom n).obj i = .source := by
            rw [stdSimplexToForwardHom_obj]; simp [collapseObj, hi]
          have hj1 : (stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
            rw [stdSimplexToForwardHom_obj]; simp [collapseObj]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro q
          let z0 : SimplicialThickening (ULift.{u} (Fin (n + 2))) := ⟨⟨0⟩⟩
          let u_const : (nerve (z0 ⟶ i)).obj d :=
            { obj := fun _ ↦
                { I := Set.ofPred fun r : ULift.{u} (Fin (n + 2)) ↦ r.down.val ≤ i.as.down.val
                  left := Nat.zero_le _
                  right := show i.as.down.val ≤ i.as.down.val from le_refl _
                  left_le := fun _ _ ↦ Nat.zero_le _
                  le_right := fun _ h ↦ h }
              map := fun _ ↦ ⟨ULift.up (PLift.up (fun _ h ↦ h))⟩ }
          have hmc := (stdSimplexToForwardHom n).map_comp z0 i ⟨⟨Fin.last (n + 1)⟩⟩
          have h1 := congrArg (fun F ↦ F.app d (u_const, q)) hmc
          have hcomp_eq : (eComp SSet.{u} z0 i ⟨⟨Fin.last (n + 1)⟩⟩).app d (u_const, q) =
              (nerveMap (homotopyPathFunctor i hi)).app d
                (((stdSimplex.isoNerve 1).hom.app d
                    ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app d
                      ((stdSimplex.isTerminalObj₀.from _).app d q))).prod' q) := by
            refine CategoryTheory.Functor.ext (fun a ↦ ?_)
              (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
            apply SimplicialThickening.Path.ext
            ext r; rfl
          have hstep : (stdSimplexHomotopyThickening n ≫ walkingArrowMap.{u} (ev 0)).map i
                ⟨⟨Fin.last (n + 1)⟩⟩ =
              (MonoidalClosed.curry (homotopyEdgeMap i hi) ≫ ev 0) ≫
                eqToHom (by
                  have h1' : (walkingArrowMap.{u} (ev 0)).obj (collapseObj T i) = .source := by
                    rw [hu]; rfl
                  have h2' : (walkingArrowMap.{u} (ev 0)).obj
                      (collapseObj T ⟨⟨Fin.last (n + 1)⟩⟩) = .target := by
                    rw [hv]; rfl
                  change H = ((walkingArrowMap.{u} (ev 0)).obj (collapseObj T i) ⟶[SSet.{u}]
                    (walkingArrowMap.{u} (ev 0)).obj (collapseObj T ⟨⟨Fin.last (n + 1)⟩⟩))
                  rw [h1', h2']; rfl) := by
            change stdSimplexHomotopyMapAux n i ⟨⟨Fin.last (n + 1)⟩⟩ _ _ rfl rfl ≫
              (walkingArrowMap.{u} (ev 0)).map _ _ = _
            have haux_s : ∀ (a b : Obj.{u} T)
                (ha : collapseObj T i = a) (hb : collapseObj T ⟨⟨Fin.last (n + 1)⟩⟩ = b)
                (ha' : a = .source) (hb' : b = .target),
                stdSimplexHomotopyMapAux n i ⟨⟨Fin.last (n + 1)⟩⟩ a b ha hb ≫
                  (walkingArrowMap.{u} (ev 0)).map a b =
                (MonoidalClosed.curry (homotopyEdgeMap i hi) ≫ ev 0) ≫
                  eqToHom (by rw [ha', hb']; rfl) := by
              rintro _ _ ha hb rfl rfl
              change (eqToHom rfl ≫ MonoidalClosed.curry (homotopyEdgeMap i hi)) ≫ ev 0 =
                (MonoidalClosed.curry (homotopyEdgeMap i hi) ≫ ev 0) ≫ eqToHom rfl
              simp
            exact haux_s _ _ rfl rfl hu hv
          rw [hstep, Category.assoc, eqToHom_trans, hcur_ev]
          have hz0 : (stdSimplexToForwardHom n).obj z0 = .source := by
            rw [stdSimplexToForwardHom_obj]; simp [collapseObj, z0]
          have hLHS : (((λ_ (i ⟶[SSet.{u}] (⟨⟨Fin.last (n + 1)⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))))).inv ≫
              (pt 0 ⊗ₘ 𝟙 _) ≫
              homotopyEdgeMap i hi) ≫
              (eqToHom (by rw [hi0, hj1]; rfl) : H ⟶ ((stdSimplexToForwardHom n).obj i ⟶[SSet.{u}]
                (stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩))).app d q =
              (eqToHom (by rw [hz0, hi0, hj1]) :
                ((stdSimplexToForwardHom n).obj z0 ⟶[SSet.{u}] (stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩) ⟶
                ((stdSimplexToForwardHom n).obj i ⟶[SSet.{u}] (stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩)).app d
                (((stdSimplexToForwardHom n).map z0 ⟨⟨Fin.last (n + 1)⟩⟩).app d
                  ((eComp SSet.{u} z0 i ⟨⟨Fin.last (n + 1)⟩⟩).app d (u_const, q))) := by
            change (eqToHom (by rw [hi0, hj1]; rfl) : H ⟶ _).app d ((homotopyEdgeMap i hi).app d (_, q)) = _
            dsimp only [homotopyEdgeMap]
            rw [hcomp_eq]
            have hcc : ∀ (a b c : Obj.{u} H) (ha : a = .source) (hb : b = .source) (hc : c = .target)
                (x : (a ⟶[SSet.{u}] c).obj d),
                (eqToHom (by rw [hb, hc]; rfl) : H ⟶ (b ⟶[SSet.{u}] c)).app d
                  ((eqToHom (by rw [ha, hc]; rfl) : (a ⟶[SSet.{u}] c) ⟶ H).app d x) =
                (eqToHom (by rw [ha, hb, hc]) : (a ⟶[SSet.{u}] c) ⟶ (b ⟶[SSet.{u}] c)).app d x := by
              rintro _ _ _ rfl rfl rfl x; rfl
            exact hcc _ _ _ hz0 hi0 hj1 _
          rw [Category.assoc (λ_ _).inv]
          erw [hLHS]
          have h_id_comp := e_id_comp SSet.{u} (C := walkingArrow.{u} H) .source .target
          have hfinal : ∀ (a b c : Obj.{u} H) (ha : a = .source) (hb : b = .source) (hc : c = .target)
              (x : (a ⟶[SSet.{u}] b).obj d) (y : (b ⟶[SSet.{u}] c).obj d),
              (eqToHom (by rw [ha, hb, hc]) : (a ⟶[SSet.{u}] c) ⟶ (b ⟶[SSet.{u}] c)).app d
                ((eComp SSet.{u} a b c).app d (x, y)) = y := by
            rintro _ _ _ rfl rfl rfl x y
            have hx : x = (eId SSet.{u} (C := walkingArrow.{u} H) .source).app d PUnit.unit :=
              SSet.yonedaEquiv.symm.injective (toUnit_unique _ _)
            subst hx
            have h := congrArg (fun F ↦ F.app d y) h_id_comp
            exact h
          rw [show ((stdSimplexToForwardHom n).map z0 ⟨⟨Fin.last (n + 1)⟩⟩).app d
              ((eComp SSet.{u} z0 i ⟨⟨Fin.last (n + 1)⟩⟩).app d (u_const, q)) =
              (eComp SSet.{u} _ _ _).app d (((stdSimplexToForwardHom n).map z0 i).app d u_const,
                ((stdSimplexToForwardHom n).map i ⟨⟨Fin.last (n + 1)⟩⟩).app d q) from h1]
          exact hfinal _ _ _ hz0 hi0 hj1 _ _
        · have hlt : j.as < i.as := by
            have h1 := not_le_of_collapseObj_eq_target hu
            have h2 := le_of_collapseObj_eq_source hv
            change j.as.down.val < i.as.down.val; omega
          exact (simplicialThickening_isInitial_of_lt i j hlt).hom_ext _ _
        · have hi1 : (stdSimplexToForwardHom n).obj i = .target := by
            rw [stdSimplexToForwardHom_obj]; dsimp only [collapseObj] at hu ⊢
            split_ifs at hu ⊢; rfl
          have hj1 : (stdSimplexToForwardHom n).obj j = .target := by
            rw [stdSimplexToForwardHom_obj]; dsimp only [collapseObj] at hv ⊢
            split_ifs at hv ⊢; rfl
          exact hsub_tgt _ _ hi1 hj1 _ _
      exact haux (collapseObj T i) (collapseObj T j) rfl rfl
    · apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌)).1
      refine EnrichedFunctor.ext SSet.{u} (fun a ↦ ?_) (fun a b ↦ ?_)
      · let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
        have ha : a = (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) := Subsingleton.elim _ _
        subst ha
        change (walkingArrowMap.{u} (hCurry ≫ ev 0)).obj
            ((coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv.obj
              ((coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
                (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))).obj
                ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩))) =
          (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv.obj
            ((coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
              (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))).obj
              ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩))
        generalize (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv.obj
            ((coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
              (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))).obj
              ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)) = u
        cases u <;> rfl
      · let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
        have ha : a = (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) := Subsingleton.elim _ _
        have hb : b = (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) := Subsingleton.elim _ _
        subst ha; subst hb
        have hsub : ∀ {A : SSet.{u}} (u : Obj.{u} H) (g₁ g₂ : A ⟶ (u ⟶[SSet.{u}] u)),
            g₁ = g₂ := fun u g₁ g₂ ↦ by cases u <;> exact toUnit_unique g₁ g₂
        exact hsub _ _ _
  have h1_eq : SSet.ι₁ ≫ hMap = forwardHomToSelf (Δ[n] : SSet.{u}) ≫ stdSimplexSection n := by
    have he1 : SSet.ι₁ ≫ hMap = hCurry ≫ ev 1 := h_end 1
    rw [he1]
    suffices hw : walkingArrowMap.{u} (hCurry ≫ ev 1) =
        walkingArrowMap.{u} (forwardHomToSelf (Δ[n] : SSet.{u}) ≫ stdSimplexSection n) by
      have hm := enrichedFunctor_congr_map hw Obj.source Obj.target
      change (hCurry ≫ ev 1) ≫ eqToHom rfl =
        forwardHomToSelf (Δ[n] : SSet.{u}) ≫ stdSimplexSection n at hm
      simpa using hm
    apply (cancel_epi (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv).1
    apply hpush.hom_ext
    · apply (cancel_epi (coherentRealization.map (simplicialJoinStdIso n 0).inv)).1
      apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 1⦌)).1
      have hL : coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 1⦌ ≫
          coherentRealization.map (simplicialJoinStdIso n 0).inv ≫
          coherentRealization.map (pushout.inl (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))) ≫
          (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv =
          stdSimplexToForwardHom n := by
        dsimp only [stdSimplexToForwardHom]
        rw [coherentRealization.map_comp, Category.assoc]
      have hLHS_rw : ∀ (K : walkingArrow.{u} H ⟶ walkingArrow.{u} H),
          coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 1⦌ ≫
          coherentRealization.map (simplicialJoinStdIso n 0).inv ≫
          coherentRealization.map (pushout.inl (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))) ≫
          (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv ≫ K =
          stdSimplexToForwardHom n ≫ K := fun K ↦ by
        rw [← hL, Category.assoc, Category.assoc, Category.assoc]
      rw [hLHS_rw, hLHS_rw, walkingArrowMap_comp hCurry (ev 1),
        walkingArrowMap_comp (forwardHomToSelf (Δ[n] : SSet.{u})) (stdSimplexSection n),
        ← Category.assoc, ← Category.assoc, hcomp_wF, stdSimplexToForwardHom_comp_toSelf]
      have hobj_eq : ∀ i : cosimplicialThickening.{u}.obj ⦋n + 1⦌,
          (stdSimplexHomotopyThickening n ≫ walkingArrowMap.{u} (ev 1)).obj i =
            (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj i := fun i ↦ by
        change (walkingArrowMap.{u} (ev 1)).obj (collapseObj T i) =
          (walkingArrowMap.{u} (stdSimplexSection n) : walkingArrow.{u} (Δ[n] : SSet.{u}) ⟶
            walkingArrow.{u} H).obj (collapseObj (Δ[n] : SSet.{u}) i)
        dsimp only [collapseObj]; split_ifs <;> rfl
      refine EnrichedFunctor.ext SSet.{u} hobj_eq (fun i j ↦ ?_)
      have hsub_src : ∀ {A : SSet.{u}} (x y : Obj.{u} H) (hx : x = .source) (hy : y = .source)
          (g₁ g₂ : A ⟶ (x ⟶[SSet.{u}] y)), g₁ = g₂ := by
        rintro _ _ _ rfl rfl g₁ g₂; exact toUnit_unique g₁ g₂
      have hsub_tgt : ∀ {A : SSet.{u}} (x y : Obj.{u} H) (hx : x = .target) (hy : y = .target)
          (g₁ g₂ : A ⟶ (x ⟶[SSet.{u}] y)), g₁ = g₂ := by
        rintro _ _ _ rfl rfl g₁ g₂; exact toUnit_unique g₁ g₂
      have haux : ∀ (u v : Obj.{u} T) (hu : collapseObj T i = u) (hv : collapseObj T j = v),
          ((stdSimplexHomotopyThickening n ≫ walkingArrowMap.{u} (ev 1)).map i j) ≫
            eqToHom (by rw [hobj_eq i, hobj_eq j]) =
          (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
            walkingArrowMap.{u} (stdSimplexSection n)).map i j := by
        intro u v hu hv
        cases u <;> cases v
        · have hi0 : (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj i = .source := by
            rw [← hobj_eq]; change (walkingArrowMap.{u} (ev 1)).obj (collapseObj T i) = .source
            rw [hu]; rfl
          have hj0 : (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj j = .source := by
            rw [← hobj_eq]; change (walkingArrowMap.{u} (ev 1)).obj (collapseObj T j) = .source
            rw [hv]; rfl
          exact hsub_src _ _ hi0 hj0 _ _
        · have hi := le_of_collapseObj_eq_source hu
          have hj := not_le_of_collapseObj_eq_target hv
          have hj_last := eq_last_of_not_le j hj
          subst hj_last
          have h1' : (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj i = .source := by
            rw [← hobj_eq]; change (walkingArrowMap.{u} (ev 1)).obj (collapseObj T i) = .source
            rw [hu]; rfl
          have h2' : (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
            rw [← hobj_eq]; change (walkingArrowMap.{u} (ev 1)).obj (collapseObj T _) = .target
            rw [hv]; rfl
          have hL1 : (stdSimplexHomotopyThickening n ≫ walkingArrowMap.{u} (ev 1)).map i
                ⟨⟨Fin.last (n + 1)⟩⟩ ≫ eqToHom (by rw [hobj_eq i, hobj_eq ⟨⟨Fin.last (n + 1)⟩⟩]) =
              (MonoidalClosed.curry (homotopyEdgeMap i hi) ≫ ev 1) ≫ eqToHom (by
                rw [h1', h2']; rfl) := by
            have haux_s : ∀ (a b : Obj.{u} T)
                (ha : collapseObj T i = a) (hb : collapseObj T ⟨⟨Fin.last (n + 1)⟩⟩ = b)
                (ha' : a = .source) (hb' : b = .target),
                stdSimplexHomotopyMapAux n i ⟨⟨Fin.last (n + 1)⟩⟩ a b ha hb ≫
                  (walkingArrowMap.{u} (ev 1)).map a b =
                (MonoidalClosed.curry (homotopyEdgeMap i hi) ≫ ev 1) ≫
                  eqToHom (by rw [ha', hb']; rfl) := by
              rintro _ _ ha hb rfl rfl
              change (eqToHom rfl ≫ MonoidalClosed.curry (homotopyEdgeMap i hi)) ≫ ev 1 =
                (MonoidalClosed.curry (homotopyEdgeMap i hi) ≫ ev 1) ≫ eqToHom rfl
              simp
            have hs := haux_s _ _ rfl rfl hu hv
            change (stdSimplexHomotopyMapAux n i ⟨⟨Fin.last (n + 1)⟩⟩ _ _ rfl rfl ≫
                (walkingArrowMap.{u} (ev 1)).map _ _) ≫ eqToHom _ = _
            rw [hs, Category.assoc, eqToHom_trans]
          have hR1 : (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
                walkingArrowMap.{u} (stdSimplexSection n)).map i ⟨⟨Fin.last (n + 1)⟩⟩ =
              (nerveMap (maxPrefixOrderHom i hi) ≫ (stdSimplex.isoNerve n).inv ≫
                stdSimplexSection n) ≫ eqToHom (by
                change H = _
                rw [h1', h2']; rfl) := by
            have haux_r : ∀ (a b : Obj.{u} (Δ[n] : SSet.{u}))
                (ha : collapseObj (Δ[n] : SSet.{u}) i = a)
                (hb : collapseObj (Δ[n] : SSet.{u}) ⟨⟨Fin.last (n + 1)⟩⟩ = b)
                (ha' : a = .source) (hb' : b = .target),
                collapseMapAux (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
                  i ⟨⟨Fin.last (n + 1)⟩⟩ a b ha hb ≫
                  (walkingArrowMap.{u} (stdSimplexSection n) : walkingArrow.{u} (Δ[n] : SSet.{u}) ⟶
                    walkingArrow.{u} H).map a b =
                (nerveMap (maxPrefixOrderHom i hi) ≫ (stdSimplex.isoNerve n).inv ≫
                  stdSimplexSection n) ≫ eqToHom (by
                    change H = ((walkingArrowMap.{u} (stdSimplexSection n) :
                        walkingArrow.{u} (Δ[n] : SSet.{u}) ⟶ walkingArrow.{u} H).obj a ⟶[SSet.{u}]
                      (walkingArrowMap.{u} (stdSimplexSection n) :
                        walkingArrow.{u} (Δ[n] : SSet.{u}) ⟶ walkingArrow.{u} H).obj b)
                    rw [ha', hb']; rfl) := by
              rintro _ _ ha hb rfl rfl
              change (eqToHom rfl ≫ nerveMap _ ≫ (stdSimplex.isoNerve n).inv ≫
                  SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) ≫
                  stdSimplexSection n =
                (nerveMap _ ≫ (stdSimplex.isoNerve n).inv ≫ stdSimplexSection n) ≫ eqToHom rfl
              simp
            exact haux_r _ _ rfl rfl (by simp [collapseObj, hi]) (by simp [collapseObj])
          rw [hL1, hR1, hcur_ev]
          unfold stdSimplexSection
          rw [Category.assoc, Category.assoc, ← Category.assoc (stdSimplex.isoNerve n).inv,
            Iso.inv_hom_id, Category.id_comp]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro q
          let eH : H ⟶ ((collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj i ⟶[SSet.{u}]
              (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj ⟨⟨Fin.last (n + 1)⟩⟩) :=
            eqToHom (by rw [h1', h2']; rfl)
          let e0 : ((stdSimplexToForwardHom n).obj ⟨⟨0⟩⟩ ⟶[SSet.{u}]
              (stdSimplexToForwardHom n).obj ⟨⟨Fin.last (n + 1)⟩⟩) ⟶ H :=
            eqToHom (by
              rw [stdSimplexToForwardHom_obj n ⟨⟨0⟩⟩, stdSimplexToForwardHom_obj n ⟨⟨Fin.last (n + 1)⟩⟩]
              have h0' : collapseObj (n := n) H ⟨⟨0⟩⟩ = .source := by simp [collapseObj]
              have h1'' : collapseObj (n := n) H ⟨⟨Fin.last (n + 1)⟩⟩ = .target := by
                simp [collapseObj]
              rw [h0', h1'']; rfl)
          change eH.app d ((homotopyEdgeMap i hi).app d (_, q)) =
            eH.app d (e0.app d (((stdSimplexToForwardHom n).map ⟨⟨0⟩⟩ ⟨⟨Fin.last (n + 1)⟩⟩).app d
              ((nerveMap (stdSimplexSectionOrderHom n)).app d
                ((nerveMap (maxPrefixOrderHom i hi)).app d q))))
          dsimp only [homotopyEdgeMap]
          congr 3
        · have hlt : j.as < i.as := by
            have h1 := not_le_of_collapseObj_eq_target hu
            have h2 := le_of_collapseObj_eq_source hv
            change j.as.down.val < i.as.down.val; omega
          exact (simplicialThickening_isInitial_of_lt i j hlt).hom_ext _ _
        · have hi1 : (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj i = .target := by
            rw [← hobj_eq]; change (walkingArrowMap.{u} (ev 1)).obj (collapseObj T i) = .target
            rw [hu]; rfl
          have hj1 : (collapseThickening (Δ[n] : SSet.{u}) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ≫
              walkingArrowMap.{u} (stdSimplexSection n)).obj j = .target := by
            rw [← hobj_eq]; change (walkingArrowMap.{u} (ev 1)).obj (collapseObj T j) = .target
            rw [hv]; rfl
          exact hsub_tgt _ _ hi1 hj1 _ _
      exact haux (collapseObj T i) (collapseObj T j) rfl rfl
    · apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌)).1
      refine EnrichedFunctor.ext SSet.{u} (fun a ↦ ?_) (fun a b ↦ ?_)
      · let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
        have ha : a = ⟨⟨0⟩⟩ := Subsingleton.elim a ⟨⟨0⟩⟩
        subst ha
        cases (coherentRealizationDirectedSuspensionIso (Δ[n] : SSet.{u})).inv.obj
            ((coherentRealization.map (pushout.inr (simplicialRightConeDiagram.app (Δ[n] : SSet.{u}))
              (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})))).obj
              ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)) <;> rfl
      · let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
        have ha : a = (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) := Subsingleton.elim _ _
        have hb : b = (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) := Subsingleton.elim _ _
        subst ha; subst hb
        have hsub : ∀ {A : SSet.{u}} (u : Obj.{u} H) (g₁ g₂ : A ⟶ (u ⟶[SSet.{u}] u)),
            g₁ = g₂ := fun u g₁ g₂ ↦ by cases u <;> exact toUnit_unique g₁ g₂
        exact hsub _ _ _
  let hSimp : SSet.Homotopy (𝟙 H) (forwardHomToSelf (Δ[n] : SSet.{u}) ≫ stdSimplexSection n) :=
    ⟨hMap, h0_eq, h1_eq,
      (IsInitial.isInitialObj (tensorRight (Δ[1] : SSet.{u})) _ Subcomplex.isInitialBot).hom_ext _ _⟩
  apply isWeakHomotopyEquivalence_of_homotopyInverse
    (toTop.map (forwardHomToSelf (Δ[n] : SSet.{u}))).hom (toTop.map (stdSimplexSection n)).hom
  · have h := (realizeHomotopy hSimp).symm
    rw [toTop.map_comp, toTop.map_id] at h
    exact h
  · have h : (toTop.map (forwardHomToSelf (Δ[n] : SSet.{u}))).hom.comp
        (toTop.map (stdSimplexSection n)).hom = ContinuousMap.id _ := by
      have h1 := congrArg (fun k ↦ (toTop.map k).hom) (stdSimplexSection_comp_forwardHomToSelf n)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1
      exact h1
    rw [h]
    exact ContinuousMap.Homotopy.refl _

/-! ### Kan–Quillen gluing lemma and `forwardHom F ⟶ F` for all finite `F` -/

/-- Gluing lemma in the Kan–Quillen model structure: a morphism between two pushout squares
whose left legs are monomorphisms and whose three span components are geometric weak equivalences
induces a geometric weak equivalence on pushouts. -/
private theorem simplicialGeometricWeakEquivalences_pushoutMap_of_mono
    {A A₀ A₁ P B B₀ B₁ Q : SSet.{u}}
    {i : A ⟶ A₀} {j : A ⟶ A₁} {l : A₀ ⟶ P} {r : A₁ ⟶ P}
    {i' : B ⟶ B₀} {j' : B ⟶ B₁} {l' : B₀ ⟶ Q} {r' : B₁ ⟶ Q}
    (sq₁ : IsPushout i j l r) (sq₂ : IsPushout i' j' l' r')
    [Mono j] [Mono j']
    (f : A ⟶ B) (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (fP : P ⟶ Q)
    (hi : i ≫ f₀ = f ≫ i') (hj : j ≫ f₁ = f ≫ j')
    (hl : l ≫ fP = f₀ ≫ l') (hr : r ≫ fP = f₁ ≫ r')
    (hf : simplicialGeometricWeakEquivalences f)
    (hf₀ : simplicialGeometricWeakEquivalences f₀)
    (hf₁ : simplicialGeometricWeakEquivalences f₁) :
    simplicialGeometricWeakEquivalences fP := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory
  have : Cofibration j := (SSet.modelCategoryQuillen.cofibration_iff j).2 inferInstance
  have : Cofibration j' := (SSet.modelCategoryQuillen.cofibration_iff j').2 inferInstance
  have : WeakEquivalence f := (HomotopicalAlgebra.weakEquivalence_iff f).2 hf
  have : WeakEquivalence f₀ := (HomotopicalAlgebra.weakEquivalence_iff f₀).2 hf₀
  have : WeakEquivalence f₁ := (HomotopicalAlgebra.weakEquivalence_iff f₁).2 hf₁
  let R := CofibrantSpanResolution.ofSpan i j
  have := R.cofibrant_apex
  have := R.cofibration_i
  have := R.cofibration_j
  have := R.weakEquivalence_π
  have := R.weakEquivalence_π₀
  have := R.weakEquivalence_π₁
  let R' : CofibrantSpanResolution i' j' :=
    { apex := R.apex
      left := R.left
      right := R.right
      i := R.i
      j := R.j
      π := R.π ≫ f
      π₀ := R.π₀ ≫ f₀
      π₁ := R.π₁ ≫ f₁
      i_π₀ := by rw [← Category.assoc, R.i_π₀, Category.assoc, hi, ← Category.assoc]
      j_π₁ := by rw [← Category.assoc, R.j_π₁, Category.assoc, hj, ← Category.assoc]
      cofibrant_apex := R.cofibrant_apex
      cofibration_i := R.cofibration_i
      cofibration_j := R.cofibration_j
      weakEquivalence_π := inferInstance
      weakEquivalence_π₀ := inferInstance
      weakEquivalence_π₁ := inferInstance }
  have h1 : WeakEquivalence (R.comparison sq₁.toCommSq) :=
    (isHomotopyPushout_iff sq₁.toCommSq R).1
      (isHomotopyPushout_of_isPushout sq₁ (Or.inr KanModelStructure.leftProper))
  have h2 : WeakEquivalence (R'.comparison sq₂.toCommSq) :=
    (isHomotopyPushout_iff sq₂.toCommSq R').1
      (isHomotopyPushout_of_isPushout sq₂ (Or.inr KanModelStructure.leftProper))
  have hcomp : R.comparison sq₁.toCommSq ≫ fP = R'.comparison sq₂.toCommSq := by
    apply pushout.hom_ext
    · rw [CofibrantSpanResolution.inl_comparison_assoc, hl, ← Category.assoc]
      exact (R'.inl_comparison sq₂.toCommSq).symm
    · rw [CofibrantSpanResolution.inr_comparison_assoc, hr, ← Category.assoc]
      exact (R'.inr_comparison sq₂.toCommSq).symm
  have hfP : WeakEquivalence fP := by
    have : WeakEquivalence (R.comparison sq₁.toCommSq ≫ fP) := by rw [hcomp]; exact h2
    exact weakEquivalence_of_precomp_of_fac (rfl : R.comparison sq₁.toCommSq ≫ fP = _)
  exact (HomotopicalAlgebra.weakEquivalence_iff fP).1 hfP

private theorem simplicialGeometricWeakEquivalences_of_isIso {A B : SSet.{u}}
    (f : A ⟶ B) [IsIso f] : simplicialGeometricWeakEquivalences f := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory
  exact (HomotopicalAlgebra.weakEquivalence_iff f).1 inferInstance

/-- For every finite simplicial set `F`, the natural comparison map `forwardHom F ⟶ F` is a
geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_forwardHomToSelf (F : SSet.{u}) [F.Finite] :
    simplicialGeometricWeakEquivalences (forwardHomToSelf F) := by
  refine finite_induction (P := fun X ↦ simplicialGeometricWeakEquivalences (forwardHomToSelf X))
    ?_ ?_ ?_ ?_ F inferInstance
  · intro X Y e hX
    have hnat := forwardHomToSelf_naturality e.hom
    have : IsIso (forwardHomMap e.hom) := by
      refine ⟨forwardHomMap e.inv, ?_, ?_⟩
      · have h1 : walkingArrowMap.{u} (forwardHomMap e.hom ≫ forwardHomMap e.inv) =
            𝟙 (walkingArrow.{u} (forwardHom X)) := by
          rw [walkingArrowMap_comp, ← cancel_mono (coherentRealizationDirectedSuspensionIso X).hom,
            Category.assoc, walkingArrowMap_forwardHomMap, ← Category.assoc,
            walkingArrowMap_forwardHomMap, Category.assoc, ← coherentRealization.map_comp]
          change (coherentRealizationDirectedSuspensionIso X).hom ≫
            coherentRealization.map (directedSuspensionFunctor.map e.hom ≫
              directedSuspensionFunctor.map e.inv) = _
          rw [← directedSuspensionFunctor.map_comp, e.hom_inv_id, directedSuspensionFunctor.map_id]
          change (coherentRealizationDirectedSuspensionIso X).hom ≫
            coherentRealization.map (𝟙 (directedSuspension X)) = _
          rw [coherentRealization.map_id, Category.comp_id, Category.id_comp]
        have hm := enrichedFunctor_congr_map h1 Obj.source Obj.target
        change (forwardHomMap e.hom ≫ forwardHomMap e.inv) ≫ eqToHom rfl = 𝟙 _ at hm
        simpa using hm
      · have h1 : walkingArrowMap.{u} (forwardHomMap e.inv ≫ forwardHomMap e.hom) =
            𝟙 (walkingArrow.{u} (forwardHom Y)) := by
          rw [walkingArrowMap_comp, ← cancel_mono (coherentRealizationDirectedSuspensionIso Y).hom,
            Category.assoc, walkingArrowMap_forwardHomMap, ← Category.assoc,
            walkingArrowMap_forwardHomMap, Category.assoc, ← coherentRealization.map_comp]
          change (coherentRealizationDirectedSuspensionIso Y).hom ≫
            coherentRealization.map (directedSuspensionFunctor.map e.inv ≫
              directedSuspensionFunctor.map e.hom) = _
          rw [← directedSuspensionFunctor.map_comp, e.inv_hom_id, directedSuspensionFunctor.map_id]
          change (coherentRealizationDirectedSuspensionIso Y).hom ≫
            coherentRealization.map (𝟙 (directedSuspension Y)) = _
          rw [coherentRealization.map_id, Category.comp_id, Category.id_comp]
        have hm := enrichedFunctor_congr_map h1 Obj.source Obj.target
        change (forwardHomMap e.inv ≫ forwardHomMap e.hom) ≫ eqToHom rfl = 𝟙 _ at hm
        simpa using hm
    let _ : ModelCategory SSet.{u} := kanQuillenModelCategory
    have : WeakEquivalence (forwardHomToSelf X) := (HomotopicalAlgebra.weakEquivalence_iff _).2 hX
    have : WeakEquivalence (forwardHomToSelf X ≫ e.hom) := inferInstance
    rw [← hnat] at this
    exact (HomotopicalAlgebra.weakEquivalence_iff _).1
      (weakEquivalence_of_precomp_of_fac (rfl : forwardHomMap e.hom ≫ forwardHomToSelf Y = _))
  · -- Empty simplicial set: both `forwardHom ⊥` and `⊥` are initial
    have hInit_fwd : IsInitial (forwardHom (⊥_ SSet.{u})) := by
      let eR := simplicialJoinLeftUnitIso (E := (⊥_ SSet.{u})) initialIsInitial (Δ[0] : SSet.{u})
      let e : directedSuspension (⊥_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}) :=
        { hom := pushout.desc (eR.inv ≫ coprod.inl) coprod.inr (initialIsInitial.hom_ext _ _)
          inv := coprod.desc (eR.hom ≫ pushout.inl _ _) (pushout.inr _ _)
          hom_inv_id := by
            apply pushout.hom_ext
            · simp [Category.assoc]
            · simp
          inv_hom_id := by
            apply coprod.hom_ext
            · simp [Category.assoc]
            · simp }
      have hIso : walkingArrow.{u} (forwardHom (⊥_ SSet.{u})) ≅ walkingArrow.{u} (⊥_ SSet.{u}) := by
        have : PreservesColimits coherentRealization.{u} :=
          coherentRealizationAdjunction.leftAdjoint_preservesColimits
        have hC : coherentRealization.obj ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ≅
            walkingArrow.{u} (⊥_ SSet.{u}) := by
          let hcolim := isColimitOfPreserves coherentRealization.{u}
            (coprodIsCoprod (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))
          let coc : Cocone (pair (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⋙ coherentRealization.{u}) :=
            { pt := walkingArrow.{u} (⊥_ SSet.{u})
              ι :=
                { app := fun j ↦ by
                    rcases j with ⟨_ | _⟩
                    · exact walkingArrowPointFunctor (⊥_ SSet.{u}) .source
                    · exact walkingArrowPointFunctor (⊥_ SSet.{u}) .target
                  naturality := fun j k f ↦ by
                    rcases j with ⟨j⟩; rcases k with ⟨k⟩
                    rcases Discrete.eq_of_hom f with rfl
                    have hf : f = 𝟙 _ := Subsingleton.elim _ _
                    rw [hf]; simp } }
          let homC : coherentRealization.obj ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ⟶
              walkingArrow.{u} (⊥_ SSet.{u}) :=
            hcolim.desc coc
          have hfac_l : coherentRealization.map (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC =
              walkingArrowPointFunctor (⊥_ SSet.{u}) .source := by
            simpa [coc] using hcolim.fac coc ⟨WalkingPair.left⟩
          have hfac_r : coherentRealization.map (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC =
              walkingArrowPointFunctor (⊥_ SSet.{u}) .target := by
            simpa [coc] using hcolim.fac coc ⟨WalkingPair.right⟩
          let invC : walkingArrow.{u} (⊥_ SSet.{u}) ⟶
              coherentRealization.obj ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) :=
            WalkingArrow.desc.{u} (⊥_ SSet.{u})
              ((coherentRealization.map (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _)).obj
                ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩))
              ((coherentRealization.map (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _)).obj
                ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩))
              (initialIsInitial.to _)
          have hThick0_eq : ∀ {C : SmallSimplicialCategory.{u}}
              (F G : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ C),
              F.obj ⟨⟨0⟩⟩ = G.obj ⟨⟨0⟩⟩ → F = G := by
            intro C F G h0
            let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
            have hid : IsIso (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌)) := by
              have : IsIso (toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩)) :=
                isIso_toUnit_thickZero _ _
              have h' : eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ≫
                  toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩) = 𝟙 _ :=
                toUnit_unique _ _
              have : IsIso (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ≫
                  toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩)) := by
                rw [h']; infer_instance
              exact IsIso.of_isIso_comp_right
                (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌))
                (toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩))
            refine EnrichedFunctor.ext SSet.{u} (fun a ↦ by
              have ha : a = ⟨⟨0⟩⟩ := Subsingleton.elim a ⟨⟨0⟩⟩; subst ha; exact h0) (fun a b ↦ by
              have ha : a = ⟨⟨0⟩⟩ := Subsingleton.elim a ⟨⟨0⟩⟩
              have hb : b = ⟨⟨0⟩⟩ := Subsingleton.elim b ⟨⟨0⟩⟩
              subst ha; subst hb
              apply (cancel_epi (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌))).1
              rw [← Category.assoc (eId SSet.{u} _), EnrichedFunctor.map_id, EnrichedFunctor.map_id]
              have haux : ∀ (u₁ u₂ : C) (hu : u₁ = u₂),
                  eId SSet.{u} u₁ ≫ eqToHom (by rw [hu]) = eId SSet.{u} u₂ := by
                rintro _ _ rfl; simp
              exact haux _ _ h0)
          refine ⟨homC, invC, ?_, ?_⟩
          · apply hcolim.hom_ext
            rintro ⟨_ | _⟩
            · dsimp [BinaryCofan.mk]
              rw [Category.comp_id, ← Category.assoc, hfac_l]
              apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌)).1
              exact hThick0_eq _ _ rfl
            · dsimp [BinaryCofan.mk]
              rw [Category.comp_id, ← Category.assoc, hfac_r]
              apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌)).1
              exact hThick0_eq _ _ rfl
          · have hs_eq : (invC ≫ homC).obj .source = .source := by
              change (coherentRealization.map (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC).obj
                ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) = .source
              rw [hfac_l]; rfl
            have ht_eq : (invC ≫ homC).obj .target = .target := by
              change (coherentRealization.map (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC).obj
                ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) = .target
              rw [hfac_r]; rfl
            refine EnrichedFunctor.ext SSet.{u} (fun x ↦ by cases x; exact hs_eq; exact ht_eq)
              (fun a b ↦ by
                cases a <;> cases b
                · exact toUnit_unique _ _
                · exact initialIsInitial.hom_ext _ _
                · exact initialIsInitial.hom_ext _ _
                · exact toUnit_unique _ _)
        exact coherentRealizationDirectedSuspensionIso (⊥_ SSet.{u}) ≪≫
          coherentRealization.mapIso e ≪≫ hC
      have hs : hIso.inv.obj (hIso.hom.obj .source) = .source :=
        congrArg (fun F : walkingArrow.{u} (forwardHom (⊥_ SSet.{u})) ⟶ _ ↦ F.obj .source) hIso.hom_inv_id
      have ht : hIso.inv.obj (hIso.hom.obj .target) = .target :=
        congrArg (fun F : walkingArrow.{u} (forwardHom (⊥_ SSet.{u})) ⟶ _ ↦ F.obj .target) hIso.hom_inv_id
      have hhom_iso : forwardHom (⊥_ SSet.{u}) ≅
          (hIso.hom.obj .source ⟶[SSet.{u}] hIso.hom.obj .target) :=
        { hom := hIso.hom.map .source .target
          inv := hIso.inv.map (hIso.hom.obj .source) (hIso.hom.obj .target) ≫
            eqToHom (by rw [hs, ht]; rfl)
          hom_inv_id := by
            have h := enrichedFunctor_congr_map hIso.hom_inv_id Obj.source Obj.target
            change (hIso.hom.map Obj.source Obj.target ≫
                hIso.inv.map (hIso.hom.obj Obj.source) (hIso.hom.obj Obj.target)) ≫
              eqToHom (by rw [hs, ht]; rfl) = 𝟙 (forwardHom (⊥_ SSet.{u})) at h
            simpa only [Category.assoc] using h
          inv_hom_id := by
            have h := enrichedFunctor_congr_map hIso.inv_hom_id (hIso.hom.obj .source) (hIso.hom.obj .target)
            have hmap : ∀ (u v : Obj.{u} (forwardHom (⊥_ SSet.{u}))) (hu : u = .source) (hv : v = .target),
                eqToHom (by rw [hu, hv]) ≫ hIso.hom.map .source .target =
                  hIso.hom.map u v ≫ eqToHom (by rw [hu, hv]) := by
              rintro _ _ rfl rfl; simp
            rw [Category.assoc, hmap _ _ hs ht, ← Category.assoc]
            change (hIso.inv.map (hIso.hom.obj .source) (hIso.hom.obj .target) ≫
                hIso.hom.map (hIso.inv.obj (hIso.hom.obj .source))
                  (hIso.inv.obj (hIso.hom.obj .target))) ≫ eqToHom _ = 𝟙 _ at h
            exact h }
      have hne : hIso.hom.obj .source ≠ hIso.hom.obj .target := by
        intro heq
        have h1 := congrArg hIso.inv.obj heq
        rw [hs, ht] at h1; cases h1
      cases hs' : hIso.hom.obj .source <;> cases ht' : hIso.hom.obj .target
      · rw [hs', ht'] at hne; exact False.elim (hne rfl)
      · rw [hs', ht'] at hhom_iso; exact initialIsInitial.ofIso hhom_iso.symm
      · rw [hs', ht'] at hhom_iso; exact initialIsInitial.ofIso hhom_iso.symm
      · rw [hs', ht'] at hne; exact False.elim (hne rfl)
    have : IsIso (forwardHomToSelf (⊥_ SSet.{u})) :=
      ⟨initialIsInitial.to _, hInit_fwd.hom_ext _ _, initialIsInitial.hom_ext _ _⟩
    exact simplicialGeometricWeakEquivalences_of_isIso (forwardHomToSelf (⊥_ SSet.{u}))
  · intro n
    exact simplicialGeometricWeakEquivalences_forwardHomToSelf_stdSimplex n
  · intro n A B f l r hpo hA hbd hstd
    have hpo_fwd := forwardHom_preservesPushout hpo
    have : Mono (forwardHomMap (SSet.boundary n).ι) := forwardHom_preservesMono (SSet.boundary n).ι
    exact simplicialGeometricWeakEquivalences_pushoutMap_of_mono
      hpo_fwd.flip hpo.flip
      (forwardHomToSelf (∂Δ[n] : SSet.{u})) (forwardHomToSelf A)
      (forwardHomToSelf (Δ[n] : SSet.{u})) (forwardHomToSelf B)
      (forwardHomToSelf_naturality f) (forwardHomToSelf_naturality (SSet.boundary n).ι)
      (forwardHomToSelf_naturality r) (forwardHomToSelf_naturality l)
      hbd hA hstd

/-- For every finite simplicial set `F`, `directedSuspensionToWalkingArrow F` is a Bergner /
Dwyer–Kan weak equivalence `C[directedSuspension F] ⟶ walkingArrow F`. -/
private theorem directedSuspensionToWalkingArrow_isGeometricEquivalence (F : SSet.{u}) [F.Finite] :
    SimplicialFunctor.IsGeometricEquivalence (directedSuspensionToWalkingArrow F) := by
  rw [← JoyalBergner.bergnerWeakEquivalences_iff]
  have h1 : JoyalBergner.bergnerWeakEquivalences (walkingArrowMap.{u} (forwardHomToSelf F)) := by
    refine ⟨?_, ⟨fun y ↦ ?_⟩⟩
    · intro a b
      cases a <;> cases b
      · exact simplicialGeometricWeakEquivalences_of_isIso (𝟙 _)
      · exact simplicialGeometricWeakEquivalences_forwardHomToSelf F
      · have : (walkingArrowMap.{u} (forwardHomToSelf F)).map .target .source = 𝟙 (⊥_ SSet.{u}) :=
          initialIsInitial.hom_ext _ _
        rw [this]
        exact simplicialGeometricWeakEquivalences_of_isIso (𝟙 _)
      · exact simplicialGeometricWeakEquivalences_of_isIso (𝟙 _)
    · cases y
      · exact ⟨.source, ⟨Iso.refl _⟩⟩
      · exact ⟨.target, ⟨Iso.refl _⟩⟩
  have hIso : JoyalBergner.bergnerWeakEquivalences
      (coherentRealizationDirectedSuspensionIso F).inv := by
    refine ⟨fun a b ↦ ?_, ⟨fun y ↦ ?_⟩⟩
    · have : IsIso ((coherentRealizationDirectedSuspensionIso F).inv.map a b) := by
        let e := (coherentRealizationDirectedSuspensionIso F).symm
        have ha : e.inv.obj (e.hom.obj a) = a :=
          congrArg (fun K : coherentRealization.obj (directedSuspension F) ⟶
              coherentRealization.obj (directedSuspension F) ↦ K.obj a) e.hom_inv_id
        have hb : e.inv.obj (e.hom.obj b) = b :=
          congrArg (fun K : coherentRealization.obj (directedSuspension F) ⟶
              coherentRealization.obj (directedSuspension F) ↦ K.obj b) e.hom_inv_id
        refine ⟨e.inv.map (e.hom.obj a) (e.hom.obj b) ≫ eqToHom (by rw [ha, hb]), ?_, ?_⟩
        · have h := enrichedFunctor_congr_map e.hom_inv_id a b
          change ((coherentRealizationDirectedSuspensionIso F).inv.map a b ≫
            e.inv.map (e.hom.obj a) (e.hom.obj b)) ≫ eqToHom (by rw [ha, hb]) = 𝟙 _ at h
          simpa only [Category.assoc] using h
        · have h := enrichedFunctor_congr_map e.inv_hom_id (e.hom.obj a) (e.hom.obj b)
          have hmap : ∀ (u v : coherentRealization.obj (directedSuspension F))
              (hu : u = a) (hv : v = b),
              eqToHom (by rw [hu, hv]) ≫ e.hom.map a b =
                e.hom.map u v ≫ eqToHom (by rw [hu, hv]) := by
            rintro _ _ rfl rfl; simp
          change (e.inv.map (e.hom.obj a) (e.hom.obj b) ≫ eqToHom (by rw [ha, hb])) ≫
            e.hom.map a b = 𝟙 _
          rw [Category.assoc, hmap _ _ ha hb, ← Category.assoc]
          change (e.inv.map (e.hom.obj a) (e.hom.obj b) ≫
            e.hom.map (e.inv.obj (e.hom.obj a)) (e.inv.obj (e.hom.obj b))) ≫ eqToHom _ = 𝟙 _ at h
          exact h
      exact simplicialGeometricWeakEquivalences_of_isIso _
    · refine ⟨(coherentRealizationDirectedSuspensionIso F).hom.obj y, ⟨eqToIso ?_⟩⟩
      exact congrArg (fun K : walkingArrow.{u} (forwardHom F) ⟶ _ ↦ K.obj y)
        (coherentRealizationDirectedSuspensionIso F).hom_inv_id
  have h2 : JoyalBergner.bergnerWeakEquivalences
      ((coherentRealizationDirectedSuspensionIso F).inv ≫
        walkingArrowMap.{u} (forwardHomToSelf F)) :=
    MorphismProperty.comp_mem _ _ _ hIso h1
  rw [walkingArrowMap_forwardHomToSelf, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h2
  exact h2

end DirectedSuspension

/-! ## Section 3: Direction 2 — finite presentation implies finite CW morphism space -/

section ConverseDirection

/-! ### Part 3a: Isomorphisms in `SimplicialGeometricHomotopyCategory` and component isomorphisms -/

/-- An isomorphism in `SimplicialGeometricHomotopyCategory` between two simplicial sets yields a
continuous homotopy equivalence between their geometric realizations. -/
private theorem homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory
    {A B : SSet.{u}}
    (e : toSimplicialGeometricHomotopyCategory.obj A ≅
      toSimplicialGeometricHomotopyCategory.obj B) :
    Nonempty (ContinuousMap.HomotopyEquiv |A| |B|) := by
  let e₁ : CWComplexHomotopyCategory.toGeometricHomotopyCategoryFunctor.obj
      (CWComplexHomotopyCategory.ofRealization A) ≅
      CWComplexHomotopyCategory.toGeometricHomotopyCategoryFunctor.obj
      (CWComplexHomotopyCategory.ofRealization B) :=
    (cgRealizationLocalizationIso.app A).symm ≪≫
      cgRealizationOnHomotopyCategory.mapIso e ≪≫
      cgRealizationLocalizationIso.app B
  let e₂ : CWComplexHomotopyCategory.ofRealization A ≅
      CWComplexHomotopyCategory.ofRealization B :=
    CWComplexHomotopyCategory.homotopyCategoryOfSpacesEquivGeometric.fullyFaithfulFunctor.preimageIso e₁
  obtain ⟨f, hf⟩ := Quot.exists_rep
    (CWComplexHomotopyCategory.homEquivHomotopyClasses
      (CWComplexHomotopyCategory.ofRealization A)
      (CWComplexHomotopyCategory.ofRealization B) e₂.hom)
  have hcls : CWComplexHomotopyCategory.homClass f = e₂.hom := by
    apply (CWComplexHomotopyCategory.homEquivHomotopyClasses _ _).injective
    rw [CWComplexHomotopyCategory.homEquivHomotopyClasses_homClass]
    exact hf
  have hiso : IsIso (CWComplexHomotopyCategory.homClass f) := by
    rw [hcls]; infer_instance
  obtain ⟨e, _⟩ := (CWComplexHomotopyCategory.isIso_homClass_iff_homotopyEquiv f).1 hiso
  exact ⟨e⟩

private def enrichedPrecomp {V : Type*} [Category* V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] {a b : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (z : C) :
    (b ⟶[V] z) ⟶ (a ⟶[V] z) :=
  (λ_ (b ⟶[V] z)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ 𝟙 (b ⟶[V] z)) ≫ eComp V a b z

private theorem enrichedPrecomp_id {V : Type*} [Category* V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] (a z : C) :
    enrichedPrecomp (𝟙 (ForgetEnrichment.of V a)) z = 𝟙 (a ⟶[V] z) := by
  unfold enrichedPrecomp
  have h1 : ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V a)) = eId V a := by
    rw [← ForgetEnrichment.homOf_eId (W := V) a, ForgetEnrichment.homTo_homOf]
  rw [h1, tensorHom_id, e_id_comp]

private theorem enrichedPrecomp_comp {V : Type*} [Category* V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] {a b c : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) (z : C) :
    enrichedPrecomp (f ≫ g) z = enrichedPrecomp g z ≫ enrichedPrecomp f z := by
  unfold enrichedPrecomp
  let f' : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f
  let g' : 𝟙_ V ⟶ (b ⟶[V] c) := ForgetEnrichment.homTo V g
  have hfg : ForgetEnrichment.homTo V (f ≫ g) =
      (λ_ (𝟙_ V)).inv ≫ (f' ⊗ₘ g') ≫ eComp V a b c := by
    have hf : f = ForgetEnrichment.homOf V f' := (ForgetEnrichment.homOf_homTo V f).symm
    have hg : g = ForgetEnrichment.homOf V g' := (ForgetEnrichment.homOf_homTo V g).symm
    conv_lhs => rw [hf, hg, ← ForgetEnrichment.homOf_comp]
    rw [ForgetEnrichment.homTo_homOf]
  rw [hfg]
  have hsplit : (((λ_ (𝟙_ V)).inv ≫ (f' ⊗ₘ g') ≫ eComp V a b c) ⊗ₘ 𝟙 (c ⟶[V] z)) =
      ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ ((f' ⊗ₘ g') ⊗ₘ 𝟙 (c ⟶[V] z)) ≫
        (eComp V a b c ⊗ₘ 𝟙 (c ⟶[V] z)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
  have htri : ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ (α_ (𝟙_ V) (𝟙_ V) (c ⟶[V] z)).hom =
      𝟙 (𝟙_ V) ⊗ₘ (λ_ (c ⟶[V] z)).inv := by
    rw [tensorHom_id, id_tensorHom]
    rw [← cancel_epi ((λ_ (𝟙_ V)).hom ▷ (c ⟶[V] z)), ← Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    rw [← cancel_mono (𝟙_ V ◁ (λ_ (c ⟶[V] z)).hom), Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    have ht := triangle (𝟙_ V) (c ⟶[V] z)
    rw [← unitors_equal] at ht
    exact ht
  have hassoc : (eComp V a b c ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ eComp V a c z =
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] z)).hom ≫
        (𝟙 (a ⟶[V] b) ⊗ₘ eComp V b c z) ≫ eComp V a b z := by
    rw [tensorHom_id, id_tensorHom]
    exact (Iso.inv_comp_eq (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] z))).1 (e_assoc V a b c z)
  have h4 : (f' ⊗ₘ (g' ⊗ₘ 𝟙 (c ⟶[V] z))) ≫ (𝟙 (a ⟶[V] b) ⊗ₘ eComp V b c z) =
      f' ⊗ₘ ((g' ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ eComp V b c z) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  calc
    (λ_ (c ⟶[V] z)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (f' ⊗ₘ g') ≫ eComp V a b c) ⊗ₘ 𝟙 (c ⟶[V] z)) ≫
        eComp V a c z
      = (λ_ (c ⟶[V] z)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (c ⟶[V] z)) ≫
          ((f' ⊗ₘ g') ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ (eComp V a b c ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ eComp V a c z := by
        rw [hsplit]; simp only [Category.assoc]
    _ = (λ_ (c ⟶[V] z)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (c ⟶[V] z)) ≫
          ((f' ⊗ₘ g') ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] z)).hom ≫
          (𝟙 (a ⟶[V] b) ⊗ₘ eComp V b c z) ≫ eComp V a b z := by
        rw [hassoc]
    _ = (λ_ (c ⟶[V] z)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (c ⟶[V] z)) ≫
          (α_ (𝟙_ V) (𝟙_ V) (c ⟶[V] z)).hom ≫ (f' ⊗ₘ (g' ⊗ₘ 𝟙 (c ⟶[V] z))) ≫
          (𝟙 (a ⟶[V] b) ⊗ₘ eComp V b c z) ≫ eComp V a b z := by
        rw [← Category.assoc ((f' ⊗ₘ g') ⊗ₘ _), associator_naturality]
        simp only [Category.assoc]
    _ = (λ_ (c ⟶[V] z)).inv ≫ (𝟙 (𝟙_ V) ⊗ₘ (λ_ (c ⟶[V] z)).inv) ≫
          (f' ⊗ₘ ((g' ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ eComp V b c z)) ≫ eComp V a b z := by
        rw [← Category.assoc ((λ_ (𝟙_ V)).inv ⊗ₘ _), htri,
          ← Category.assoc (f' ⊗ₘ (g' ⊗ₘ 𝟙 (c ⟶[V] z))), h4]
    _ = (λ_ (c ⟶[V] z)).inv ≫ (g' ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ eComp V b c z ≫
          (λ_ (b ⟶[V] z)).inv ≫ (f' ⊗ₘ 𝟙 (b ⟶[V] z)) ≫ eComp V a b z := by
        let u := (g' ⊗ₘ 𝟙 (c ⟶[V] z)) ≫ eComp V b c z
        have hstep1 : (𝟙 (𝟙_ V) ⊗ₘ (λ_ (c ⟶[V] z)).inv) ≫ (f' ⊗ₘ u) =
            (𝟙 (𝟙_ V) ⊗ₘ ((λ_ (c ⟶[V] z)).inv ≫ u)) ≫ (f' ⊗ₘ 𝟙 (b ⟶[V] z)) := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
        have hgoal : (λ_ (c ⟶[V] z)).inv ≫ (𝟙 (𝟙_ V) ⊗ₘ (λ_ (c ⟶[V] z)).inv) ≫
            (f' ⊗ₘ u) ≫ eComp V a b z =
          (λ_ (c ⟶[V] z)).inv ≫ u ≫ (λ_ (b ⟶[V] z)).inv ≫
            (f' ⊗ₘ 𝟙 (b ⟶[V] z)) ≫ eComp V a b z := by
          rw [← Category.assoc (𝟙 (𝟙_ V) ⊗ₘ _), hstep1, Category.assoc,
            ← Category.assoc (λ_ (c ⟶[V] z)).inv, id_tensorHom, ← leftUnitor_inv_naturality]
          simp only [Category.assoc]
        simpa only [u, Category.assoc] using hgoal
    _ = enrichedPrecomp g z ≫ enrichedPrecomp f z := by
        unfold enrichedPrecomp; simp only [f', g', Category.assoc]

private def enrichedPostcomp {V : Type*} [Category* V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] (z : C) {a b : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    (z ⟶[V] a) ⟶ (z ⟶[V] b) :=
  (ρ_ (z ⟶[V] a)).inv ≫ (𝟙 (z ⟶[V] a) ⊗ₘ ForgetEnrichment.homTo V f) ≫ eComp V z a b

private theorem enrichedPostcomp_id {V : Type*} [Category* V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] (z a : C) :
    enrichedPostcomp z (𝟙 (ForgetEnrichment.of V a)) = 𝟙 (z ⟶[V] a) := by
  unfold enrichedPostcomp
  have h1 : ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V a)) = eId V a := by
    rw [← ForgetEnrichment.homOf_eId (W := V) a, ForgetEnrichment.homTo_homOf]
  rw [h1, id_tensorHom, e_comp_id]

private theorem enrichedPostcomp_comp {V : Type*} [Category* V] [MonoidalCategory V]
    {C : Type*} [EnrichedCategory V C] (z : C) {a b c : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    enrichedPostcomp z (f ≫ g) = enrichedPostcomp z f ≫ enrichedPostcomp z g := by
  unfold enrichedPostcomp
  let f' : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f
  let g' : 𝟙_ V ⟶ (b ⟶[V] c) := ForgetEnrichment.homTo V g
  have hfg : ForgetEnrichment.homTo V (f ≫ g) =
      (λ_ (𝟙_ V)).inv ≫ (f' ⊗ₘ g') ≫ eComp V a b c := by
    have hf : f = ForgetEnrichment.homOf V f' := (ForgetEnrichment.homOf_homTo V f).symm
    have hg : g = ForgetEnrichment.homOf V g' := (ForgetEnrichment.homOf_homTo V g).symm
    conv_lhs => rw [hf, hg, ← ForgetEnrichment.homOf_comp]
    rw [ForgetEnrichment.homTo_homOf]
  rw [hfg]
  have hsplit : (𝟙 (z ⟶[V] a) ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ (f' ⊗ₘ g') ≫ eComp V a b c)) =
      (𝟙 (z ⟶[V] a) ⊗ₘ (λ_ (𝟙_ V)).inv) ≫ (𝟙 (z ⟶[V] a) ⊗ₘ (f' ⊗ₘ g')) ≫
        (𝟙 (z ⟶[V] a) ⊗ₘ eComp V a b c) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
  have htri : (𝟙 (z ⟶[V] a) ⊗ₘ (λ_ (𝟙_ V)).inv) ≫ (α_ (z ⟶[V] a) (𝟙_ V) (𝟙_ V)).inv =
      (ρ_ (z ⟶[V] a)).inv ⊗ₘ 𝟙 (𝟙_ V) := by
    rw [id_tensorHom, tensorHom_id]
    rw [← cancel_mono (α_ (z ⟶[V] a) (𝟙_ V) (𝟙_ V)).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [← cancel_mono ((z ⟶[V] a) ◁ (λ_ (𝟙_ V)).hom), ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, whiskerLeft_id, Category.assoc]
    rw [triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  have hassoc : (𝟙 (z ⟶[V] a) ⊗ₘ eComp V a b c) ≫ eComp V z a c =
      (α_ (z ⟶[V] a) (a ⟶[V] b) (b ⟶[V] c)).inv ≫
        (eComp V z a b ⊗ₘ 𝟙 (b ⟶[V] c)) ≫ eComp V z b c := by
    rw [id_tensorHom, tensorHom_id]
    exact (e_assoc V z a b c).symm
  have h4 : ((𝟙 (z ⟶[V] a) ⊗ₘ f') ⊗ₘ g') ≫ (eComp V z a b ⊗ₘ 𝟙 (b ⟶[V] c)) =
      ((𝟙 (z ⟶[V] a) ⊗ₘ f') ≫ eComp V z a b) ⊗ₘ g' := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  calc
    (ρ_ (z ⟶[V] a)).inv ≫ (𝟙 (z ⟶[V] a) ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ (f' ⊗ₘ g') ≫ eComp V a b c)) ≫
        eComp V z a c
      = (ρ_ (z ⟶[V] a)).inv ≫ (𝟙 (z ⟶[V] a) ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
          (𝟙 (z ⟶[V] a) ⊗ₘ (f' ⊗ₘ g')) ≫ (𝟙 (z ⟶[V] a) ⊗ₘ eComp V a b c) ≫ eComp V z a c := by
        rw [hsplit]; simp only [Category.assoc]
    _ = (ρ_ (z ⟶[V] a)).inv ≫ (𝟙 (z ⟶[V] a) ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
          (𝟙 (z ⟶[V] a) ⊗ₘ (f' ⊗ₘ g')) ≫ (α_ (z ⟶[V] a) (a ⟶[V] b) (b ⟶[V] c)).inv ≫
          (eComp V z a b ⊗ₘ 𝟙 (b ⟶[V] c)) ≫ eComp V z b c := by
        rw [hassoc]
    _ = (ρ_ (z ⟶[V] a)).inv ≫ (𝟙 (z ⟶[V] a) ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
          (α_ (z ⟶[V] a) (𝟙_ V) (𝟙_ V)).inv ≫ ((𝟙 (z ⟶[V] a) ⊗ₘ f') ⊗ₘ g') ≫
          (eComp V z a b ⊗ₘ 𝟙 (b ⟶[V] c)) ≫ eComp V z b c := by
        rw [← Category.assoc (𝟙 (z ⟶[V] a) ⊗ₘ (f' ⊗ₘ g')), associator_inv_naturality]
        simp only [Category.assoc]
    _ = (ρ_ (z ⟶[V] a)).inv ≫ ((ρ_ (z ⟶[V] a)).inv ⊗ₘ 𝟙 (𝟙_ V)) ≫
          (((𝟙 (z ⟶[V] a) ⊗ₘ f') ≫ eComp V z a b) ⊗ₘ g') ≫ eComp V z b c := by
        rw [← Category.assoc (𝟙 (z ⟶[V] a) ⊗ₘ (λ_ (𝟙_ V)).inv), htri,
          ← Category.assoc ((𝟙 (z ⟶[V] a) ⊗ₘ f') ⊗ₘ g'), h4]
    _ = (ρ_ (z ⟶[V] a)).inv ≫ (𝟙 (z ⟶[V] a) ⊗ₘ f') ≫ eComp V z a b ≫
          (ρ_ (z ⟶[V] b)).inv ≫ (𝟙 (z ⟶[V] b) ⊗ₘ g') ≫ eComp V z b c := by
        let u := (𝟙 (z ⟶[V] a) ⊗ₘ f') ≫ eComp V z a b
        have hstep1 : ((ρ_ (z ⟶[V] a)).inv ⊗ₘ 𝟙 (𝟙_ V)) ≫ (u ⊗ₘ g') =
            (((ρ_ (z ⟶[V] a)).inv ≫ u) ⊗ₘ 𝟙 (𝟙_ V)) ≫ (𝟙 (z ⟶[V] b) ⊗ₘ g') := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
        have hgoal : (ρ_ (z ⟶[V] a)).inv ≫ ((ρ_ (z ⟶[V] a)).inv ⊗ₘ 𝟙 (𝟙_ V)) ≫
            (u ⊗ₘ g') ≫ eComp V z b c =
          (ρ_ (z ⟶[V] a)).inv ≫ u ≫ (ρ_ (z ⟶[V] b)).inv ≫
            (𝟙 (z ⟶[V] b) ⊗ₘ g') ≫ eComp V z b c := by
          rw [← Category.assoc ((ρ_ (z ⟶[V] a)).inv ⊗ₘ _), hstep1, Category.assoc,
            ← Category.assoc (ρ_ (z ⟶[V] a)).inv, tensorHom_id, ← rightUnitor_inv_naturality]
          simp only [Category.assoc]
        simpa only [u, Category.assoc] using hgoal
    _ = enrichedPostcomp z f ≫ enrichedPostcomp z g := by
        unfold enrichedPostcomp; simp only [f', g', Category.assoc]

private def enrichedHomIso_of_componentIso {D : Type*} [EnrichedCategory SSet.{u} D]
    {y₁ y₂ x₁ x₂ : D}
    (e₁ : LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} y₁ ≅
      LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} y₂)
    (e₂ : LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} x₁ ≅
      LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} x₂) :
    toSimplicialGeometricHomotopyCategory.obj (y₁ ⟶[SSet.{u}] x₁) ≅
      toSimplicialGeometricHomotopyCategory.obj (y₂ ⟶[SSet.{u}] x₂) := by
  let H := SimplicialGeometricHomotopyCategory.{u}
  let y₁' : simplicialGeometricHomotopyEnrichment D := y₁
  let y₂' : simplicialGeometricHomotopyEnrichment D := y₂
  let x₁' : simplicialGeometricHomotopyEnrichment D := x₁
  let x₂' : simplicialGeometricHomotopyEnrichment D := x₂
  let e₁' : ForgetEnrichment.of H y₁' ≅ ForgetEnrichment.of H y₂' :=
    (HigherToposTheory.SimplicialFunctor.geometricComponentComparison D).mapIso e₁
  let e₂' : ForgetEnrichment.of H x₁' ≅ ForgetEnrichment.of H x₂' :=
    (HigherToposTheory.SimplicialFunctor.geometricComponentComparison D).mapIso e₂
  let isoL : (y₁' ⟶[H] x₁') ≅ (y₂' ⟶[H] x₁') :=
    { hom := enrichedPrecomp (V := H) (C := simplicialGeometricHomotopyEnrichment D) e₁'.inv x₁'
      inv := enrichedPrecomp (V := H) (C := simplicialGeometricHomotopyEnrichment D) e₁'.hom x₁'
      hom_inv_id := by
        rw [← enrichedPrecomp_comp, e₁'.hom_inv_id, enrichedPrecomp_id]
      inv_hom_id := by
        rw [← enrichedPrecomp_comp, e₁'.inv_hom_id, enrichedPrecomp_id] }
  let isoR : (y₂' ⟶[H] x₁') ≅ (y₂' ⟶[H] x₂') :=
    { hom := enrichedPostcomp (V := H) (C := simplicialGeometricHomotopyEnrichment D) y₂' e₂'.hom
      inv := enrichedPostcomp (V := H) (C := simplicialGeometricHomotopyEnrichment D) y₂' e₂'.inv
      hom_inv_id := by
        rw [← enrichedPostcomp_comp, e₂'.hom_inv_id, enrichedPostcomp_id]
      inv_hom_id := by
        rw [← enrichedPostcomp_comp, e₂'.inv_hom_id, enrichedPostcomp_id] }
  exact isoL ≪≫ isoR

/-! ### Part 3b: Finite forward Hom for any finite two-vertex simplicial set over `Δ[1]` -/

/-- `walkingArrowMap m` is right-cancellative whenever `m` is a monomorphism. -/
private theorem walkingArrowMap_mono_right_cancel {A B : SSet.{u}} (m : A ⟶ B) [Mono m]
    {C : SmallSimplicialCategory.{u}} {F G : C ⟶ walkingArrow.{u} A}
    (h : F ≫ walkingArrowMap.{u} m = G ≫ walkingArrowMap.{u} m) : F = G := by
  have hobj : ∀ x : C, F.obj x = G.obj x := fun x ↦ by
    have hx := congrArg (fun K : C ⟶ walkingArrow.{u} B ↦ K.obj x) h
    change (walkingArrowMap.{u} m).obj (F.obj x) = (walkingArrowMap.{u} m).obj (G.obj x) at hx
    cases hFx : F.obj x <;> cases hGx : G.obj x
    · rfl
    · rw [hFx, hGx] at hx; cases hx
    · rw [hFx, hGx] at hx; cases hx
    · rfl
  refine EnrichedFunctor.ext SSet.{u} hobj (fun a b ↦ ?_)
  have hm := enrichedFunctor_congr_map h a b
  have haux : ∀ (u v : Obj.{u} A) (hu : F.obj a = u) (hv : F.obj b = v)
      (hu' : G.obj a = u) (hv' : G.obj b = v)
      (f g : (a ⟶[SSet.{u}] b) ⟶ (u ⟶[SSet.{u}] v)),
      f ≫ (walkingArrowMap.{u} m).map u v = g ≫ (walkingArrowMap.{u} m).map u v → f = g := by
    rintro u v _ _ _ _ f g hfg
    cases u <;> cases v
    · exact toUnit_unique f g
    · exact (cancel_mono m).1 hfg
    · have h1 : (walkingArrowMap.{u} m).map .target .source = 𝟙 (⊥_ SSet.{u}) :=
        initialIsInitial.hom_ext _ _
      change f ≫ (walkingArrowMap.{u} m).map .target .source =
        g ≫ (walkingArrowMap.{u} m).map .target .source at hfg
      rw [h1] at hfg
      exact (Category.comp_id f).symm.trans (hfg.trans (Category.comp_id g))
    · exact toUnit_unique f g
  have hcast : ∀ (u₁ u₂ v₁ v₂ : Obj.{u} A) (hu : u₁ = u₂) (hv : v₁ = v₂)
      (f : (a ⟶[SSet.{u}] b) ⟶ (u₁ ⟶[SSet.{u}] v₁)),
      (f ≫ eqToHom (congrArg₂ (fun x y : Obj.{u} A ↦ (x ⟶[SSet.{u}] y)) hu hv)) ≫
          (walkingArrowMap.{u} m).map u₂ v₂ =
        (f ≫ (walkingArrowMap.{u} m).map u₁ v₁) ≫
          eqToHom (congrArg₂ (fun x y : Obj.{u} A ↦
            ((walkingArrowMap.{u} m).obj x ⟶[SSet.{u}] (walkingArrowMap.{u} m).obj y)) hu hv) := by
    rintro _ _ _ _ rfl rfl f; simp
  apply haux (G.obj a) (G.obj b) (hobj a) (hobj b) rfl rfl
  exact (hcast _ _ _ _ (hobj a) (hobj b) (F.map a b)).trans hm

private theorem pullback_app_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {d : SimplexCategoryᵒᵖ} {x y : (pullback f g).obj d}
    (hfst : (pullback.fst f g).app d x = (pullback.fst f g).app d y)
    (hsnd : (pullback.snd f g).app d x = (pullback.snd f g).app d y) : x = y := by
  let eLim := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
    (pullbackIsPullback f g)
  have hpb := (Types.isPullback_iff _ _ _ _).1
    (IsPullback.of_isLimit ((isLimitMapConePullbackConeEquiv _ _).1 eLim))
  exact hpb.2.1 x y ⟨hfst, hsnd⟩

private theorem subsingleton_stdPoint_obj (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj d) :=
  ⟨fun a b ↦ stdSimplex.objEquiv.injective (by
    ext i
    have ha : ((stdSimplex.objEquiv a).toOrderHom i).val < 1 :=
      (stdSimplex.objEquiv a).toOrderHom i |>.isLt
    have hb : ((stdSimplex.objEquiv b).toOrderHom i).val < 1 :=
      (stdSimplex.objEquiv b).toOrderHom i |>.isLt
    exact (Nat.lt_one_iff.1 ha).trans (Nat.lt_one_iff.1 hb).symm)⟩

private theorem isEmpty_of_isInitial_sset {X : SSet.{u}} (h : IsInitial X)
    (d : SimplexCategoryᵒᵖ) : IsEmpty (X.obj d) := by
  have h0 : IsInitial (X.obj d) :=
    IsInitial.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) _ h
  exact (Types.initial_iff_empty (X.obj d)).1 ⟨h0⟩

/-- For any subcomplex `A` of `S` containing `S.skeleton 1`, if `correspondenceFiber p k ≅ Δ[0]`,
then the restricted fiber `correspondenceFiber (A.ι ≫ p) k` is canonically isomorphic to
`correspondenceFiber p k` (hence also `≅ Δ[0]`). -/
private def correspondenceFiberSubcomplexIso {S : SSet.{u}} (p : S ⟶ (Δ[1] : SSet.{u}))
    (k : Fin 2) (ek : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p k)
    (A : S.Subcomplex) (hsk : S.skeleton 1 ≤ A) :
    correspondenceFiber (A.ι ≫ p) k ≅ correspondenceFiber p k := by
  let vk : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm k)
  let f : correspondenceFiber (A.ι ≫ p) k ⟶ correspondenceFiber p k :=
    pullback.lift (pullback.fst (A.ι ≫ p) vk ≫ A.ι) (pullback.snd (A.ι ≫ p) vk)
      (by rw [Category.assoc, pullback.condition])
  have hf : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    let _ := subsingleton_stdPoint_obj.{u} d
    rw [isIso_iff_bijective]
    constructor
    · intro x y hxy
      have h1 : (pullback.fst (A.ι ≫ p) vk ≫ A.ι).app d x =
          (pullback.fst (A.ι ≫ p) vk ≫ A.ι).app d y := by
        have := congrArg ((pullback.fst p vk).app d) hxy
        rw [sset_comp_app_eq (pullback.lift_fst _ _ _) x,
          sset_comp_app_eq (pullback.lift_fst _ _ _) y] at this
        exact this
      have hfst : (pullback.fst (A.ι ≫ p) vk).app d x = (pullback.fst (A.ι ≫ p) vk).app d y :=
        injective_of_mono (A.ι.app d) h1
      have hsnd : (pullback.snd (A.ι ≫ p) vk).app d x = (pullback.snd (A.ι ≫ p) vk).app d y :=
        Subsingleton.elim _ _
      exact pullback_app_ext hfst hsnd
    · intro z
      let s : S.obj d := (pullback.fst p vk).app d z
      -- Since `correspondenceFiber p k ≅ Δ[0]`, `z` is degenerate on a 0-simplex.
      let z0 : (Δ[0] : SSet.{u}).obj d := ek.inv.app d z
      let c : d.unop ⟶ ⦋0⦌ := SimplexCategory.const d.unop ⦋0⦌ 0
      have hz0_eq : z0 = (Δ[0] : SSet.{u}).map c.op (stdSimplex.obj₀Equiv.symm 0) :=
        Subsingleton.elim _ _
      have hz_eq : z = (correspondenceFiber p k).map c.op
          (ek.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        have h1 : ek.hom.app d z0 = z := sset_comp_app_eq ek.inv_hom_id z
        rw [← h1, hz0_eq]
        exact congrArg (fun φ : (Δ[0] : SSet.{u}).obj (op ⦋0⦌) ⟶ (correspondenceFiber p k).obj d ↦
          φ (stdSimplex.obj₀Equiv.symm 0)) (ek.hom.naturality c.op)
      have hs_mem : s ∈ A.obj d := by
        have hs_eq : s = S.map c.op ((pullback.fst p vk).app (op ⦋0⦌)
            (ek.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
          dsimp only [s]
          rw [hz_eq]
          exact ConcreteCategory.congr_hom ((pullback.fst p vk).naturality c.op) _
        rw [hs_eq]
        exact A.map c.op (hsk (op ⦋0⦌) (S.mem_skeleton _ (Nat.zero_lt_one)))
      let eLim := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
        (pullbackIsPullback (A.ι ≫ p) vk)
      have hcond : (A.ι ≫ p).app d ⟨s, hs_mem⟩ = vk.app d ((pullback.snd p vk).app d z) :=
        pullback_app_eq (f := p) (g := vk) z
      obtain ⟨w, hw1, hw2⟩ := Types.exists_of_isPullback
        (IsPullback.of_isLimit ((isLimitMapConePullbackConeEquiv _ _).1 eLim))
        (⟨s, hs_mem⟩ : A.toSSet.obj d) ((pullback.snd p vk).app d z) hcond
      refine ⟨w, pullback_app_ext ?_ ?_⟩
      · change (f ≫ pullback.fst p vk).app d w = (pullback.fst p vk).app d z
        rw [pullback.lift_fst]
        exact congrArg Subtype.val hw1
      · change (f ≫ pullback.snd p vk).app d w = (pullback.snd p vk).app d z
        rw [pullback.lift_snd]
        exact hw2
  exact asIso f

/-- `C[Δ[0] ⨿ Δ[0]] ≅ walkingArrow ⊥`. -/
private def coherentRealizationCoprodPointIso :
    coherentRealization.obj ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ≅
      walkingArrow.{u} (⊥_ SSet.{u}) := by
  have : PreservesColimits coherentRealization.{u} :=
    coherentRealizationAdjunction.leftAdjoint_preservesColimits
  let hcolim := isColimitOfPreserves coherentRealization.{u}
    (coprodIsCoprod (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))
  let coc : Cocone (pair (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⋙ coherentRealization.{u}) :=
    { pt := walkingArrow.{u} (⊥_ SSet.{u})
      ι :=
        { app := fun j ↦ by
            rcases j with ⟨_ | _⟩
            · exact walkingArrowPointFunctor (⊥_ SSet.{u}) .source
            · exact walkingArrowPointFunctor (⊥_ SSet.{u}) .target
          naturality := fun j k f ↦ by
            rcases j with ⟨j⟩; rcases k with ⟨k⟩
            rcases Discrete.eq_of_hom f with rfl
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            rw [hf]; simp } }
  let homC : coherentRealization.obj ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ⟶
      walkingArrow.{u} (⊥_ SSet.{u}) :=
    hcolim.desc coc
  have hfac_l : coherentRealization.map (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC =
      walkingArrowPointFunctor (⊥_ SSet.{u}) .source := by
    simpa [coc] using hcolim.fac coc ⟨WalkingPair.left⟩
  have hfac_r : coherentRealization.map (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC =
      walkingArrowPointFunctor (⊥_ SSet.{u}) .target := by
    simpa [coc] using hcolim.fac coc ⟨WalkingPair.right⟩
  let invC : walkingArrow.{u} (⊥_ SSet.{u}) ⟶
      coherentRealization.obj ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) :=
    WalkingArrow.desc.{u} (⊥_ SSet.{u})
      ((coherentRealization.map (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _)).obj
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩))
      ((coherentRealization.map (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _)).obj
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩))
      (initialIsInitial.to _)
  have hThick0_eq : ∀ {C : SmallSimplicialCategory.{u}}
      (F G : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ C),
      F.obj ⟨⟨0⟩⟩ = G.obj ⟨⟨0⟩⟩ → F = G := by
    intro C F G h0
    let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
    have hid : IsIso (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌)) := by
      have : IsIso (toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩)) :=
        isIso_toUnit_thickZero _ _
      have h' : eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ≫
          toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩) = 𝟙 _ :=
        toUnit_unique _ _
      have : IsIso (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ≫
          toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩)) := by
        rw [h']; infer_instance
      exact IsIso.of_isIso_comp_right
        (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌))
        (toUnit ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌) ⟶[SSet.{u}] ⟨⟨0⟩⟩))
    refine EnrichedFunctor.ext SSet.{u} (fun a ↦ by
      have ha : a = ⟨⟨0⟩⟩ := Subsingleton.elim a ⟨⟨0⟩⟩; subst ha; exact h0) (fun a b ↦ by
      have ha : a = ⟨⟨0⟩⟩ := Subsingleton.elim a ⟨⟨0⟩⟩
      have hb : b = ⟨⟨0⟩⟩ := Subsingleton.elim b ⟨⟨0⟩⟩
      subst ha; subst hb
      apply (cancel_epi (eId SSet.{u} (⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋0⦌))).1
      have h1 := F.map_id ⟨⟨0⟩⟩
      have h2 := G.map_id ⟨⟨0⟩⟩
      have haux : ∀ (u₁ u₂ : C) (hu : u₁ = u₂),
          eId SSet.{u} u₁ ≫ eqToHom (by rw [hu]) = eId SSet.{u} u₂ := by
        rintro _ _ rfl; simp
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ eqToHom (by rw [h0])) h1).trans ((haux _ _ h0).trans h2.symm)))
  refine ⟨homC, invC, ?_, ?_⟩
  · apply hcolim.hom_ext
    rintro ⟨_ | _⟩
    · dsimp [BinaryCofan.mk]
      rw [Category.comp_id, ← Category.assoc, hfac_l]
      apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌)).1
      exact hThick0_eq _ _ rfl
    · dsimp [BinaryCofan.mk]
      rw [Category.comp_id, ← Category.assoc, hfac_r]
      apply (cancel_epi (coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌)).1
      exact hThick0_eq _ _ rfl
  · have hs_eq : (invC ≫ homC).obj .source = .source := by
      change (coherentRealization.map (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC).obj
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) = .source
      rw [hfac_l]; rfl
    have ht_eq : (invC ≫ homC).obj .target = .target := by
      change (coherentRealization.map (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _) ≫ homC).obj
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) = .target
      rw [hfac_r]; rfl
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ by cases x; exact hs_eq; exact ht_eq)
      (fun a b ↦ by
        cases a <;> cases b
        · exact toUnit_unique _ _
        · exact initialIsInitial.hom_ext _ _
        · exact initialIsInitial.hom_ext _ _
        · exact toUnit_unique _ _)

/-- A finite union of finite subcomplexes is finite. -/
private theorem finite_sup_subcomplex {X : SSet.{u}} (A B : X.Subcomplex)
    [A.toSSet.Finite] [B.toSSet.Finite] : ((A ⊔ B : X.Subcomplex) : SSet.{u}).Finite := by
  let f : (A : SSet.{u}) ⨿ (B : SSet.{u}) ⟶ (A ⊔ B : X.Subcomplex) :=
    coprod.desc (SSet.Subcomplex.homOfLE le_sup_left) (SSet.Subcomplex.homOfLE le_sup_right)
  have hf : Epi f := by
    rw [NatTrans.epi_iff_epi_app]
    intro d
    rw [CategoryTheory.epi_iff_surjective]
    rintro ⟨x, hx | hx⟩
    · exact ⟨(coprod.inl : (A : SSet.{u}) ⟶ _).app d ⟨x, hx⟩,
        sset_comp_app_eq
          (coprod.inl_desc (SSet.Subcomplex.homOfLE (le_sup_left (a := A) (b := B)))
            (SSet.Subcomplex.homOfLE le_sup_right))
          (⟨x, hx⟩ : (A : SSet.{u}).obj d)⟩
    · exact ⟨(coprod.inr : (B : SSet.{u}) ⟶ _).app d ⟨x, hx⟩,
        sset_comp_app_eq
          (coprod.inr_desc (SSet.Subcomplex.homOfLE (le_sup_left (a := A) (b := B)))
            (SSet.Subcomplex.homOfLE le_sup_right))
          (⟨x, hx⟩ : (B : SSet.{u}).obj d)⟩
  exact SSet.finite_of_epi f

private theorem finite_biSup_subcomplex {X : SSet.{u}} {ι : Type*}
    (s : Finset ι) (F : ι → X.Subcomplex) (hF : ∀ i ∈ s, ((F i : X.Subcomplex) : SSet.{u}).Finite) :
    ((⨆ i ∈ s, F i : X.Subcomplex) : SSet.{u}).Finite := by
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), F i : X.Subcomplex) = ⊥ := by simp
    rw [hbot]
    exact SSet.finite_of_iso (initialIsoIsInitial Subcomplex.isInitialBot)
  | insert a s ha ih =>
    have hfin_s : ((⨆ i ∈ s, F i : X.Subcomplex) : SSet.{u}).Finite :=
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    have hfin_a : ((F a : X.Subcomplex) : SSet.{u}).Finite :=
      hF a (Finset.mem_insert_self a s)
    have hsup : (⨆ i ∈ insert a s, F i : X.Subcomplex) = F a ⊔ ⨆ i ∈ s, F i := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    rw [hsup]
    exact finite_sup_subcomplex (F a) (⨆ i ∈ s, F i)

private theorem walkingArrow_hom_st {H : SSet.{u}} {a b : Obj.{u} H}
    (ha : a = .source) (hb : b = .target) : (a ⟶[SSet.{u}] b) = H := by
  subst ha; subst hb; rfl

private def liftWalkingObj {C : Type u} [EnrichedCategory SSet.{u} C] {H : SSet.{u}}
    (E : H.Subcomplex) (φ : EnrichedFunctor SSet.{u} C (Obj.{u} H)) (i : C) : Obj.{u} (E : SSet.{u}) :=
  match φ.obj i with
  | .source => .source
  | .target => .target

private theorem liftWalkingObj_comp {C : Type u} [EnrichedCategory SSet.{u} C] {H : SSet.{u}}
    (E : H.Subcomplex) (φ : EnrichedFunctor SSet.{u} C (Obj.{u} H)) (i : C) :
    (walkingArrowMap.{u} E.ι).obj (liftWalkingObj E φ i) = φ.obj i := by
  dsimp only [liftWalkingObj]; cases φ.obj i <;> rfl

private def liftWalkingMapAux {C : Type u} [EnrichedCategory SSet.{u} C] {H : SSet.{u}}
    (E : H.Subcomplex) (φ : EnrichedFunctor SSet.{u} C (Obj.{u} H))
    (hle : ∀ (i k : C) (hi : φ.obj i = .source) (hk : φ.obj k = .target),
      SSet.Subcomplex.range (φ.map i k ≫ eqToHom (walkingArrow_hom_st hi hk)) ≤ E)
    (i k : C) (u v : Obj.{u} (E : SSet.{u}))
    (hu : liftWalkingObj E φ i = u) (hv : liftWalkingObj E φ k = v) :
    (i ⟶[SSet.{u}] k) ⟶ (u ⟶[SSet.{u}] v) :=
  match u, v, hu, hv with
  | .source, .source, _, _ => toUnit _
  | .source, .target, hi, hk =>
      have hi' : φ.obj i = .source := by rw [← liftWalkingObj_comp E φ i, hi]; rfl
      have hk' : φ.obj k = .target := by rw [← liftWalkingObj_comp E φ k, hk]; rfl
      SSet.Subcomplex.lift (φ.map i k ≫ eqToHom (walkingArrow_hom_st hi' hk')) (hle i k hi' hk')
  | .target, .source, hi, hk =>
      have hi' : φ.obj i = .target := by rw [← liftWalkingObj_comp E φ i, hi]; rfl
      have hk' : φ.obj k = .source := by rw [← liftWalkingObj_comp E φ k, hk]; rfl
      φ.map i k ≫ eqToHom (by rw [hi', hk']; rfl)
  | .target, .target, _, _ => toUnit _

private theorem hom_to_initial_sset_unique {A : SSet.{u}} (f g : A ⟶ (⊥_ SSet.{u})) : f = g := by
  ext d x
  exact False.elim ((isEmpty_of_isInitial_sset (initialIsInitial (C := SSet.{u})) d).false (f.app d x))

private theorem liftWalkingMapAux_comp {C : Type u} [EnrichedCategory SSet.{u} C] {H : SSet.{u}}
    (E : H.Subcomplex) (φ : EnrichedFunctor SSet.{u} C (Obj.{u} H))
    (hle : ∀ (i k : C) (hi : φ.obj i = .source) (hk : φ.obj k = .target),
      SSet.Subcomplex.range (φ.map i k ≫ eqToHom (walkingArrow_hom_st hi hk)) ≤ E)
    (i k : C) :
    liftWalkingMapAux E φ hle i k (liftWalkingObj E φ i) (liftWalkingObj E φ k) rfl rfl ≫
      (walkingArrowMap.{u} E.ι).map (liftWalkingObj E φ i) (liftWalkingObj E φ k) ≫
      eqToHom (by rw [liftWalkingObj_comp E φ i, liftWalkingObj_comp E φ k]; rfl) = φ.map i k := by
  have haux : ∀ (u v : Obj.{u} (E : SSet.{u}))
      (hu : liftWalkingObj E φ i = u) (hv : liftWalkingObj E φ k = v),
      liftWalkingMapAux E φ hle i k u v hu hv ≫ (walkingArrowMap.{u} E.ι).map u v ≫
        eqToHom (by rw [← liftWalkingObj_comp E φ i, ← liftWalkingObj_comp E φ k, hu, hv]; rfl) =
      φ.map i k := by
    rintro u v hu hv
    cases u <;> cases v
    · have hi' : φ.obj i = .source := by rw [← liftWalkingObj_comp E φ i, hu]; rfl
      have hk' : φ.obj k = .source := by rw [← liftWalkingObj_comp E φ k, hv]; rfl
      have hsub : ∀ {A : SSet.{u}} (a b : Obj.{u} H) (ha : a = .source) (hb : b = .source)
          (g₁ g₂ : A ⟶ (a ⟶[SSet.{u}] b)), g₁ = g₂ := by
        rintro _ _ _ rfl rfl g₁ g₂; exact toUnit_unique g₁ g₂
      exact hsub _ _ hi' hk' _ _
    · have hi' : φ.obj i = .source := by rw [← liftWalkingObj_comp E φ i, hu]; rfl
      have hk' : φ.obj k = .target := by rw [← liftWalkingObj_comp E φ k, hv]; rfl
      have h_eq := walkingArrow_hom_st hi' hk'
      have hsub_st : (SSet.Subcomplex.lift (φ.map i k ≫ eqToHom h_eq) (hle i k hi' hk') ≫
          E.ι) ≫ eqToHom h_eq.symm = φ.map i k := by
        rw [SSet.Subcomplex.lift_ι, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact (Category.assoc _ _ _).symm.trans hsub_st
    · have hi' : φ.obj i = .target := by rw [← liftWalkingObj_comp E φ i, hu]; rfl
      have hk' : φ.obj k = .source := by rw [← liftWalkingObj_comp E φ k, hv]; rfl
      have hsub : ∀ {A : SSet.{u}} (a b : Obj.{u} H) (ha : a = .target) (hb : b = .source)
          (g₁ g₂ : A ⟶ (a ⟶[SSet.{u}] b)), g₁ = g₂ := by
        rintro _ _ _ rfl rfl g₁ g₂; exact hom_to_initial_sset_unique g₁ g₂
      exact hsub _ _ hi' hk' _ _
    · have hi' : φ.obj i = .target := by rw [← liftWalkingObj_comp E φ i, hu]; rfl
      have hk' : φ.obj k = .target := by rw [← liftWalkingObj_comp E φ k, hv]; rfl
      have hsub : ∀ {A : SSet.{u}} (a b : Obj.{u} H) (ha : a = .target) (hb : b = .target)
          (g₁ g₂ : A ⟶ (a ⟶[SSet.{u}] b)), g₁ = g₂ := by
        rintro _ _ _ rfl rfl g₁ g₂; exact toUnit_unique g₁ g₂
      exact hsub _ _ hi' hk' _ _
  exact haux (liftWalkingObj E φ i) (liftWalkingObj E φ k) rfl rfl

private theorem liftWalkingMapAux_map_comp {C : Type u} [EnrichedCategory SSet.{u} C] {H : SSet.{u}}
    (E : H.Subcomplex) (φ : EnrichedFunctor SSet.{u} C (Obj.{u} H))
    (hle : ∀ (i k : C) (hi : φ.obj i = .source) (hk : φ.obj k = .target),
      SSet.Subcomplex.range (φ.map i k ≫ eqToHom (walkingArrow_hom_st hi hk)) ≤ E)
    (i k l : C) :
    eComp SSet.{u} i k l ≫
        liftWalkingMapAux E φ hle i l (liftWalkingObj E φ i) (liftWalkingObj E φ l) rfl rfl =
      (liftWalkingMapAux E φ hle i k (liftWalkingObj E φ i) (liftWalkingObj E φ k) rfl rfl ⊗ₘ
          liftWalkingMapAux E φ hle k l (liftWalkingObj E φ k) (liftWalkingObj E φ l) rfl rfl) ≫
        eComp SSet.{u} (liftWalkingObj E φ i) (liftWalkingObj E φ k) (liftWalkingObj E φ l) := by
  have haux : ∀ (u v w : Obj.{u} (E : SSet.{u}))
      (hu : liftWalkingObj E φ i = u) (hv : liftWalkingObj E φ k = v)
      (hw : liftWalkingObj E φ l = w),
      eComp SSet.{u} i k l ≫ liftWalkingMapAux E φ hle i l u w hu hw =
        (liftWalkingMapAux E φ hle i k u v hu hv ⊗ₘ liftWalkingMapAux E φ hle k l v w hv hw) ≫
          eComp SSet.{u} u v w := by
    rintro u v w hu hv hw
    cases u <;> cases w
    · exact toUnit_unique _ _
    · -- `(u, w) = (.source, .target)`: cancel `E.ι` and compare with `φ.map_comp i k l`.
      apply (cancel_mono E.ι).1
      have hi' : φ.obj i = .source := by rw [← liftWalkingObj_comp E φ i, hu]; rfl
      have hl' : φ.obj l = .target := by rw [← liftWalkingObj_comp E φ l, hw]; rfl
      have hlhs : (eComp SSet.{u} i k l ≫
            SSet.Subcomplex.lift (φ.map i l ≫ eqToHom (walkingArrow_hom_st hi' hl'))
              (hle i l hi' hl')) ≫ E.ι =
          (φ.map i k ⊗ₘ φ.map k l) ≫ eComp SSet.{u} (φ.obj i) (φ.obj k) (φ.obj l) ≫
            eqToHom (walkingArrow_hom_st hi' hl') := by
        rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, φ.map_comp i k l, Category.assoc]
      refine hlhs.trans ?_
      cases v with
      | source =>
        have hk' : φ.obj k = .source := by rw [← liftWalkingObj_comp E φ k, hv]; rfl
        have hstep : ∀ (a b c : Obj.{u} H) (ha : a = .source) (hb : b = .source) (hc : c = .target)
            (f₁ : (i ⟶[SSet.{u}] k) ⟶ (a ⟶[SSet.{u}] b))
            (f₂ : (k ⟶[SSet.{u}] l) ⟶ (b ⟶[SSet.{u}] c))
            (hf₂ : SSet.Subcomplex.range (f₂ ≫ eqToHom (walkingArrow_hom_st hb hc)) ≤ E),
            (f₁ ⊗ₘ f₂) ≫ eComp SSet.{u} a b c ≫ eqToHom (walkingArrow_hom_st ha hc) =
              ((toUnit (i ⟶[SSet.{u}] k) ⊗ₘ
                  SSet.Subcomplex.lift (f₂ ≫ eqToHom (walkingArrow_hom_st hb hc)) hf₂) ≫
                eComp SSet.{u} (Obj.source : Obj.{u} (E : SSet.{u})) .source .target) ≫ E.ι := by
          rintro _ _ _ rfl rfl rfl f₁ f₂ hf₂
          have hf₁ : f₁ = toUnit (i ⟶[SSet.{u}] k) := toUnit_unique _ _
          subst hf₁
          let g₂ : (k ⟶[SSet.{u}] l) ⟶ H := f₂
          have hg₂ : SSet.Subcomplex.range (g₂ ≫ 𝟙 H) ≤ E := hf₂
          change (toUnit (i ⟶[SSet.{u}] k) ⊗ₘ g₂) ≫ (λ_ H).hom ≫ 𝟙 H =
            ((toUnit (i ⟶[SSet.{u}] k) ⊗ₘ SSet.Subcomplex.lift (g₂ ≫ 𝟙 H) hg₂) ≫
              (λ_ (E : SSet.{u})).hom) ≫ E.ι
          rw [Category.comp_id, Category.assoc, ← leftUnitor_naturality, ← Category.assoc,
            ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, SSet.Subcomplex.lift_ι,
            Category.comp_id]
        exact hstep _ _ _ hi' hk' hl' (φ.map i k) (φ.map k l) (hle k l hk' hl')
      | target =>
        have hk' : φ.obj k = .target := by rw [← liftWalkingObj_comp E φ k, hv]; rfl
        have hstep : ∀ (a b c : Obj.{u} H) (ha : a = .source) (hb : b = .target) (hc : c = .target)
            (f₁ : (i ⟶[SSet.{u}] k) ⟶ (a ⟶[SSet.{u}] b))
            (f₂ : (k ⟶[SSet.{u}] l) ⟶ (b ⟶[SSet.{u}] c))
            (hf₁ : SSet.Subcomplex.range (f₁ ≫ eqToHom (walkingArrow_hom_st ha hb)) ≤ E),
            (f₁ ⊗ₘ f₂) ≫ eComp SSet.{u} a b c ≫ eqToHom (walkingArrow_hom_st ha hc) =
              ((SSet.Subcomplex.lift (f₁ ≫ eqToHom (walkingArrow_hom_st ha hb)) hf₁ ⊗ₘ
                  toUnit (k ⟶[SSet.{u}] l)) ≫
                eComp SSet.{u} (Obj.source : Obj.{u} (E : SSet.{u})) .target .target) ≫ E.ι := by
          rintro _ _ _ rfl rfl rfl f₁ f₂ hf₁
          have hf₂ : f₂ = toUnit (k ⟶[SSet.{u}] l) := toUnit_unique _ _
          subst hf₂
          let g₁ : (i ⟶[SSet.{u}] k) ⟶ H := f₁
          have hg₁ : SSet.Subcomplex.range (g₁ ≫ 𝟙 H) ≤ E := hf₁
          change (g₁ ⊗ₘ toUnit (k ⟶[SSet.{u}] l)) ≫ (ρ_ H).hom ≫ 𝟙 H =
            ((SSet.Subcomplex.lift (g₁ ≫ 𝟙 H) hg₁ ⊗ₘ toUnit (k ⟶[SSet.{u}] l)) ≫
              (ρ_ (E : SSet.{u})).hom) ≫ E.ι
          rw [Category.comp_id, Category.assoc, ← rightUnitor_naturality, ← Category.assoc,
            ← tensorHom_id, tensorHom_comp_tensorHom, SSet.Subcomplex.lift_ι,
            Category.comp_id, Category.comp_id]
        exact hstep _ _ _ hi' hk' hl' (φ.map i k) (φ.map k l) (hle i k hi' hk')
    · exact hom_to_initial_sset_unique _ _
    · exact toUnit_unique _ _
  exact haux (liftWalkingObj E φ i) (liftWalkingObj E φ k) (liftWalkingObj E φ l) rfl rfl rfl

/-- Lifting an enriched functor `φ : C ⟶ walkingArrow H` to a subcomplex `E ≤ H` that contains
the image of every `source ⟶ target` hom-map of `φ`. -/
private def liftFunctorToWalkingArrowSubcomplex {C : Type u} [EnrichedCategory SSet.{u} C]
    {H : SSet.{u}} (E : H.Subcomplex) (φ : EnrichedFunctor SSet.{u} C (Obj.{u} H))
    (hle : ∀ (i k : C) (hi : φ.obj i = .source) (hk : φ.obj k = .target),
      SSet.Subcomplex.range (φ.map i k ≫ eqToHom (walkingArrow_hom_st hi hk)) ≤ E) :
    EnrichedFunctor SSet.{u} C (Obj.{u} (E : SSet.{u})) where
  obj := liftWalkingObj E φ
  map i k := liftWalkingMapAux E φ hle i k (liftWalkingObj E φ i) (liftWalkingObj E φ k) rfl rfl
  map_id i := by
    have haux : ∀ (u : Obj.{u} (E : SSet.{u})) (hu : liftWalkingObj E φ i = u),
        eId SSet.{u} i ≫ liftWalkingMapAux E φ hle i i u u hu hu = eId SSet.{u} u := fun u hu ↦ by
      cases u <;> exact toUnit_unique _ _
    exact haux (liftWalkingObj E φ i) rfl
  map_comp := liftWalkingMapAux_map_comp E φ hle

private theorem liftFunctorToWalkingArrowSubcomplex_comp {C : SmallSimplicialCategory.{u}}
    {H : SSet.{u}} (E : H.Subcomplex) (φ : C ⟶ walkingArrow.{u} H)
    (hle : ∀ (i k : C) (hi : φ.obj i = .source) (hk : φ.obj k = .target),
      SSet.Subcomplex.range (φ.map i k ≫ eqToHom (walkingArrow_hom_st hi hk)) ≤ E) :
    (liftFunctorToWalkingArrowSubcomplex (C := C) E φ hle : C ⟶ walkingArrow.{u} E) ≫
      walkingArrowMap.{u} E.ι = φ := by
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ liftWalkingObj_comp E φ i) (fun i k ↦ ?_)
  exact (Category.assoc
    (liftWalkingMapAux E φ hle i k (liftWalkingObj E φ i) (liftWalkingObj E φ k) rfl rfl)
    ((walkingArrowMap.{u} E.ι).map (liftWalkingObj E φ i) (liftWalkingObj E φ k)) _).trans
    (liftWalkingMapAux_comp E φ hle i k)

/-- For any finite simplicial set `S` over `Δ[1]` whose `0`- and `1`-fibers are both isomorphic to
`Δ[0]`, the forward mapping simplicial set `Hom_{C[S]}(source, target)` is finite. -/
private theorem finite_hom_of_twoVertexOverInterval {S : SSet.{u}} [S.Finite]
    (p : S ⟶ (Δ[1] : SSet.{u}))
    (e₀ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 0)
    (e₁ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p 1) :
    (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁).Finite := by
  let e₀A (A : S.Subcomplex) (hsk : S.skeleton 1 ≤ A) :
      (Δ[0] : SSet.{u}) ≅ correspondenceFiber (A.ι ≫ p) 0 :=
    e₀ ≪≫ (correspondenceFiberSubcomplexIso p 0 e₀ A hsk).symm
  let e₁A (A : S.Subcomplex) (hsk : S.skeleton 1 ≤ A) :
      (Δ[0] : SSet.{u}) ≅ correspondenceFiber (A.ι ≫ p) 1 :=
    e₁ ≪≫ (correspondenceFiberSubcomplexIso p 1 e₁ A hsk).symm
  let P (A : S.Subcomplex) : Prop :=
    ∀ (hsk : S.skeleton 1 ≤ A),
      (twoVertexSource (A.ι ≫ p) (e₀A A hsk) ⟶[SSet.{u}]
        twoVertexTarget (A.ι ≫ p) (e₁A A hsk)).Finite
  -- Base case: `S.skeleton 1 ≅ Δ[0] ⨿ Δ[0]`, so its forward Hom is `⊥` (finite).
  have hBase : P (S.skeleton 1) := by
    intro hsk
    let v₀_f : (Δ[0] : SSet.{u}) ⟶ S := e₀.hom ≫ pullback.fst p _
    let v₁_f : (Δ[0] : SSet.{u}) ⟶ S := e₁.hom ≫ pullback.fst p _
    have h0_le : SSet.Subcomplex.range v₀_f ≤ S.skeleton 1 :=
      subcomplex_le_skeleton_of_hasDimensionLT _ 1
    have h1_le : SSet.Subcomplex.range v₁_f ≤ S.skeleton 1 :=
      subcomplex_le_skeleton_of_hasDimensionLT _ 1
    let g : (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}) ⟶ (S.skeleton 1 : SSet.{u}) :=
      coprod.desc (SSet.Subcomplex.lift v₀_f h0_le) (SSet.Subcomplex.lift v₁_f h1_le)
    have hg_iso : IsIso g := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      let _ := subsingleton_stdPoint_obj.{u} d
      let _ := subsingleton_stdPoint_obj.{u} (op ⦋0⦌)
      rw [isIso_iff_bijective]
      let eCop := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
        (coprodIsCoprod (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))
      let ptD : (Δ[0] : SSet.{u}).obj d :=
        stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
      have hne01 : v₀_f.app d ptD ≠ v₁_f.app d ptD := by
        intro heq
        have hp := congrArg (p.app d) heq
        have hp0 : p.app d (v₀_f.app d ptD) =
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d
              ((e₀.hom ≫ pullback.snd p _).app d ptD) := by
          have hw : v₀_f ≫ p = (e₀.hom ≫ pullback.snd p _) ≫
              SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
            dsimp only [v₀_f]; rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact sset_comp_app_eq hw ptD
        have hp1 : p.app d (v₁_f.app d ptD) =
            (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d
              ((e₁.hom ≫ pullback.snd p _).app d ptD) := by
          have hw : v₁_f ≫ p = (e₁.hom ≫ pullback.snd p _) ≫
              SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
            dsimp only [v₁_f]; rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact sset_comp_app_eq hw ptD
        rw [hp0, hp1] at hp
        have hval := congrArg (fun s ↦ (stdSimplex.objEquiv s).toOrderHom 0) hp
        exact (by decide : (0 : Fin 2) ≠ 1) hval
      constructor
      · intro x y hxy
        have hx := Types.jointly_surjective_of_isColimit eCop x
        have hy := Types.jointly_surjective_of_isColimit eCop y
        rcases hx with ⟨⟨_ | _⟩, ux, rfl⟩ <;> rcases hy with ⟨⟨_ | _⟩, uy, rfl⟩
        · congr 1; exact Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) ux uy
        · exfalso
          have hu0 : (ux : (Δ[0] : SSet.{u}).obj d) = ptD :=
            Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) ux ptD
          have hu1 : (uy : (Δ[0] : SSet.{u}).obj d) = ptD :=
            Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) uy ptD
          have hval := congrArg Subtype.val hxy
          change ((coprod.inl ≫ g) ≫ (S.skeleton 1).ι).app d ux =
              ((coprod.inr ≫ g) ≫ (S.skeleton 1).ι).app d uy at hval
          rw [hu0, hu1] at hval
          simp only [g, coprod.inl_desc, coprod.inr_desc, SSet.Subcomplex.lift_ι] at hval
          exact hne01 hval
        · exfalso
          have hu0 : (uy : (Δ[0] : SSet.{u}).obj d) = ptD :=
            Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) uy ptD
          have hu1 : (ux : (Δ[0] : SSet.{u}).obj d) = ptD :=
            Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) ux ptD
          have hval := congrArg Subtype.val hxy
          change ((coprod.inr ≫ g) ≫ (S.skeleton 1).ι).app d ux =
              ((coprod.inl ≫ g) ≫ (S.skeleton 1).ι).app d uy at hval
          rw [hu0, hu1] at hval
          simp only [g, coprod.inl_desc, coprod.inr_desc, SSet.Subcomplex.lift_ι] at hval
          exact hne01 hval.symm
        · congr 1; exact Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) ux uy
      · rintro ⟨s, hs⟩
        let _ : (S.skeleton 1 : SSet.{u}).HasDimensionLT 1 := skeleton_hasDimensionLT S 1
        obtain ⟨m, f, _, ⟨y, hy⟩, hsy⟩ := (S.skeleton 1 : SSet.{u}).exists_nonDegenerate ⟨s, hs⟩
        have hm0 : m = 0 := Nat.lt_one_iff.1 ((S.skeleton 1 : SSet.{u}).dim_lt_of_nonDegenerate ⟨y, hy⟩ 1)
        subst hm0
        have hf_eq : f = SimplexCategory.const d.unop ⦋0⦌ 0 := by
          ext i
          change (f.toOrderHom i).val = 0
          exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.1 (f.toOrderHom i).isLt)
        subst hf_eq
        have hs_eq : s = S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y.1 := congrArg Subtype.val hsy
        let k : Fin 2 := stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y.1)
        have hpy : p.app (op ⦋0⦌) y.1 =
            (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) := by
          rw [SSet.const_app]
          exact (Equiv.symm_apply_apply stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y.1)).symm
        rcases Fin.eq_zero_or_eq_succ k with hk0 | ⟨k', hk1⟩
        · rw [hk0] at hpy
          let eLim0 := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
            (pullbackIsPullback p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
          obtain ⟨w, hw1, _⟩ := Types.exists_of_isPullback
            (IsPullback.of_isLimit ((isLimitMapConePullbackConeEquiv _ _).1 eLim0))
            y.1 (stdSimplex.obj₀Equiv.symm 0) hpy
          have hw_eq : e₀.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = w := by
            have h1 := sset_comp_app_eq e₀.inv_hom_id w
            have h2 : e₀.inv.app (op ⦋0⦌) w = stdSimplex.obj₀Equiv.symm 0 := Subsingleton.elim _ _
            rw [h2] at h1; exact h1
          refine ⟨(coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app d ptD, Subtype.ext ?_⟩
          change ((coprod.inl ≫ g) ≫ (S.skeleton 1).ι).app d ptD = s
          simp only [g, coprod.inl_desc, SSet.Subcomplex.lift_ι]
          have hmap : ptD = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
              (stdSimplex.obj₀Equiv.symm 0) := Subsingleton.elim _ _
          rw [hmap, hs_eq]
          have hnat : v₀_f.app d ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
                (stdSimplex.obj₀Equiv.symm 0)) =
              S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
                (v₀_f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
            congrArg (fun φ : (Δ[0] : SSet.{u}).obj (op ⦋0⦌) ⟶ S.obj d ↦
              φ (stdSimplex.obj₀Equiv.symm 0))
              (v₀_f.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
          rw [hnat]; congr 1
          change (pullback.fst p _).app (op ⦋0⦌) (e₀.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = y.1
          rw [hw_eq]; exact hw1
        · have hk1' : k = 1 := by
            have hk'0 : k' = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.1 k'.isLt))
            rw [hk1, hk'0]; rfl
          rw [hk1'] at hpy
          let eLim1 := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
            (pullbackIsPullback p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
          obtain ⟨w, hw1, _⟩ := Types.exists_of_isPullback
            (IsPullback.of_isLimit ((isLimitMapConePullbackConeEquiv _ _).1 eLim1))
            y.1 (stdSimplex.obj₀Equiv.symm 0) hpy
          have hw_eq : e₁.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = w := by
            have h1 := sset_comp_app_eq e₁.inv_hom_id w
            have h2 : e₁.inv.app (op ⦋0⦌) w = stdSimplex.obj₀Equiv.symm 0 := Subsingleton.elim _ _
            rw [h2] at h1; exact h1
          refine ⟨(coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app d ptD, Subtype.ext ?_⟩
          change ((coprod.inr ≫ g) ≫ (S.skeleton 1).ι).app d ptD = s
          simp only [g, coprod.inr_desc, SSet.Subcomplex.lift_ι]
          have hmap : ptD = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
              (stdSimplex.obj₀Equiv.symm 0) := Subsingleton.elim _ _
          rw [hmap, hs_eq]
          have hnat : v₁_f.app d ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
                (stdSimplex.obj₀Equiv.symm 0)) =
              S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
                (v₁_f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
            congrArg (fun φ : (Δ[0] : SSet.{u}).obj (op ⦋0⦌) ⟶ S.obj d ↦
              φ (stdSimplex.obj₀Equiv.symm 0))
              (v₁_f.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
          rw [hnat]; congr 1
          change (pullback.fst p _).app (op ⦋0⦌) (e₁.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = y.1
          rw [hw_eq]; exact hw1
    let H₀ := twoVertexSource ((S.skeleton 1).ι ≫ p) (e₀A (S.skeleton 1) hsk) ⟶[SSet.{u}]
      twoVertexTarget ((S.skeleton 1).ι ≫ p) (e₁A (S.skeleton 1) hsk)
    let hIso : walkingArrow.{u} H₀ ≅ walkingArrow.{u} (⊥_ SSet.{u}) :=
      coherentRealizationIsoWalkingArrow ((S.skeleton 1).ι ≫ p)
        (e₀A (S.skeleton 1) hsk) (e₁A (S.skeleton 1) hsk) ≪≫
      (coherentRealization.mapIso (asIso g)).symm ≪≫
      coherentRealizationCoprodPointIso
    have hs : hIso.inv.obj (hIso.hom.obj .source) = .source :=
      congrArg (fun F : walkingArrow.{u} H₀ ⟶ _ ↦ F.obj .source) hIso.hom_inv_id
    have ht : hIso.inv.obj (hIso.hom.obj .target) = .target :=
      congrArg (fun F : walkingArrow.{u} H₀ ⟶ _ ↦ F.obj .target) hIso.hom_inv_id
    have hne : hIso.hom.obj .source ≠ hIso.hom.obj .target := by
      intro heq; have h1 := congrArg hIso.inv.obj heq; rw [hs, ht] at h1; cases h1
    have hhom_iso : H₀ ≅ (hIso.hom.obj .source ⟶[SSet.{u}] hIso.hom.obj .target) :=
      { hom := hIso.hom.map .source .target
        inv := hIso.inv.map (hIso.hom.obj .source) (hIso.hom.obj .target) ≫
          eqToHom (by rw [hs, ht]; rfl)
        hom_inv_id := by
          have h := enrichedFunctor_congr_map hIso.hom_inv_id Obj.source Obj.target
          change (hIso.hom.map Obj.source Obj.target ≫
              hIso.inv.map (hIso.hom.obj Obj.source) (hIso.hom.obj Obj.target)) ≫
            eqToHom (by rw [hs, ht]; rfl) = 𝟙 H₀ at h
          rw [Category.assoc] at h; exact h
        inv_hom_id := by
          have h := enrichedFunctor_congr_map hIso.inv_hom_id (hIso.hom.obj .source) (hIso.hom.obj .target)
          have hmap : ∀ (u v : Obj.{u} H₀) (hu : u = .source) (hv : v = .target),
              eqToHom (by rw [hu, hv]) ≫ hIso.hom.map .source .target =
                hIso.hom.map u v ≫ eqToHom (by rw [hu, hv]) := by
            rintro _ _ rfl rfl; simp
          change (hIso.inv.map (hIso.hom.obj .source) (hIso.hom.obj .target) ≫
              eqToHom (by rw [hs, ht])) ≫ hIso.hom.map .source .target = 𝟙 _
          rw [Category.assoc (hIso.inv.map _ _), hmap _ _ hs ht, ← Category.assoc]
          change (hIso.inv.map (hIso.hom.obj .source) (hIso.hom.obj .target) ≫
              hIso.hom.map (hIso.inv.obj (hIso.hom.obj .source))
                (hIso.inv.obj (hIso.hom.obj .target))) ≫ eqToHom _ = 𝟙 _ at h
          exact h }
    cases hs' : hIso.hom.obj .source <;> cases ht' : hIso.hom.obj .target
    · rw [hs', ht'] at hne; exact False.elim (hne rfl)
    · rw [hs', ht'] at hhom_iso
      change H₀ ≅ ⊥_ SSet.{u} at hhom_iso
      exact SSet.finite_of_iso (X := (⊥_ SSet.{u})) hhom_iso.symm
    · rw [hs', ht'] at hhom_iso
      change H₀ ≅ ⊥_ SSet.{u} at hhom_iso
      exact SSet.finite_of_iso (X := (⊥_ SSet.{u})) hhom_iso.symm
    · rw [hs', ht'] at hne; exact False.elim (hne rfl)
  -- Inductive step: attaching a single nondegenerate `d`-simplex (`d ≥ 1`) preserves finiteness of forward Hom.
  have hStep : ∀ (d : ℕ) (hd : 1 ≤ d) (A : S.Subcomplex) (hsk_d : S.skeleton d ≤ A)
      (x : S.nonDegenerate d) (hx : x.1 ∉ A.obj (op ⦋d⦌)),
      P A → P (A ⊔ SSet.Subcomplex.ofSimplex x.1) := by
    intro d hd A hsk_d x hx hPA hskB
    have hsk1_le_d : S.skeleton 1 ≤ S.skeleton d := by
      let _ : (S.skeleton 1 : SSet.{u}).HasDimensionLT 1 := skeleton_hasDimensionLT S 1
      have : (S.skeleton 1 : SSet.{u}).HasDimensionLT d :=
        SSet.hasDimensionLT_of_le (S.skeleton 1 : SSet.{u}) 1 d hd
      exact subcomplex_le_skeleton_of_hasDimensionLT (S.skeleton 1) d
    have hskA : S.skeleton 1 ≤ A := hsk1_le_d.trans hsk_d
    have hfinA := hPA hskA
    let B : S.Subcomplex := A ⊔ SSet.Subcomplex.ofSimplex x.1
    obtain ⟨g, b, hpo⟩ := isPushout_attachSingleSimplex hsk_d x hx
    let j : (A : SSet.{u}) ⟶ B := SSet.Subcomplex.homOfLE le_sup_left
    have : PreservesColimits coherentRealization.{u} :=
      coherentRealizationAdjunction.leftAdjoint_preservesColimits
    have hpoC := coherentRealization.map_isPushout hpo
    let H_A := twoVertexSource (A.ι ≫ p) (e₀A A hskA) ⟶[SSet.{u}]
      twoVertexTarget (A.ι ≫ p) (e₁A A hskA)
    let H_B := twoVertexSource (B.ι ≫ p) (e₀A B hskB) ⟶[SSet.{u}]
      twoVertexTarget (B.ι ≫ p) (e₁A B hskB)
    let isoA : walkingArrow.{u} H_A ≅ coherentRealization.obj A :=
      coherentRealizationIsoWalkingArrow (A.ι ≫ p) (e₀A A hskA) (e₁A A hskA)
    let isoB : walkingArrow.{u} H_B ≅ coherentRealization.obj B :=
      coherentRealizationIsoWalkingArrow (B.ι ≫ p) (e₀A B hskB) (e₁A B hskB)
    let φ_A : walkingArrow.{u} H_A ⟶ walkingArrow.{u} H_B :=
      isoA.hom ≫ coherentRealization.map j ≫ isoB.inv
    have hφA_src : φ_A.obj .source = .source := by
      have hcomm : j ≫ (B.ι ≫ p) = A.ι ≫ p := by
        rw [← Category.assoc]; rfl
      have hover : ((overInterval (B.ι ≫ p)).obj
          ((coherentRealization.map j).obj (twoVertexSource (A.ι ≫ p) (e₀A A hskA)))).down = 0 := by
        have hnat := overInterval_comp j (B.ι ≫ p)
        rw [hcomm] at hnat
        have h1 := congrArg (fun F : coherentRealization.obj A ⟶ intervalCat.{u} ↦
          (F.obj (twoVertexSource (A.ι ≫ p) (e₀A A hskA))).down) hnat
        exact h1.trans (twoVertexSource_over (A.ι ≫ p) (e₀A A hskA))
      have heq := eq_twoVertexSource_of_over_zero (B.ι ≫ p) (e₀A B hskB) hover
      change isoB.inv.obj ((coherentRealization.map j).obj (twoVertexSource (A.ι ≫ p) (e₀A A hskA))) = .source
      rw [heq]
      exact congrArg (fun F : walkingArrow.{u} H_B ⟶ _ ↦ F.obj .source) isoB.hom_inv_id
    have hφA_tgt : φ_A.obj .target = .target := by
      have hcomm : j ≫ (B.ι ≫ p) = A.ι ≫ p := by
        rw [← Category.assoc]; rfl
      have hover : ((overInterval (B.ι ≫ p)).obj
          ((coherentRealization.map j).obj (twoVertexTarget (A.ι ≫ p) (e₁A A hskA)))).down = 1 := by
        have hnat := overInterval_comp j (B.ι ≫ p)
        rw [hcomm] at hnat
        have h1 := congrArg (fun F : coherentRealization.obj A ⟶ intervalCat.{u} ↦
          (F.obj (twoVertexTarget (A.ι ≫ p) (e₁A A hskA))).down) hnat
        exact h1.trans (twoVertexTarget_over (A.ι ≫ p) (e₁A A hskA))
      have heq := eq_twoVertexTarget_of_over_one (B.ι ≫ p) (e₁A B hskB) hover
      change isoB.inv.obj ((coherentRealization.map j).obj (twoVertexTarget (A.ι ≫ p) (e₁A A hskA))) = .target
      rw [heq]
      exact congrArg (fun F : walkingArrow.{u} H_B ⟶ _ ↦ F.obj .target) isoB.hom_inv_id
    let f_A : H_A ⟶ H_B := φ_A.map .source .target ≫ eqToHom (by rw [hφA_src, hφA_tgt]; rfl)
    have hφA_eq : φ_A = walkingArrowMap.{u} f_A := by
      refine EnrichedFunctor.ext SSet.{u} (fun u ↦ by cases u; exact hφA_src; exact hφA_tgt)
        (fun u v ↦ ?_)
      cases u <;> cases v
      · exact toUnit_unique _ _
      · dsimp only [f_A]; rfl
      · exact initialIsInitial.hom_ext _ _
      · exact toUnit_unique _ _
    let φ_Δ : cosimplicialThickening.{u}.obj ⦋d⦌ ⟶ walkingArrow.{u} H_B :=
      coherentRealizationStdSimplexIso.{u}.inv.app ⦋d⦌ ≫ coherentRealization.map b ≫ isoB.inv
    let pairSet : Finset (cosimplicialThickening.{u}.obj ⦋d⦌ × cosimplicialThickening.{u}.obj ⦋d⦌) :=
      let _ : Fintype (cosimplicialThickening.{u}.obj ⦋d⦌) :=
        Fintype.ofEquiv (Fin (d + 1))
          { toFun := fun i ↦ ⟨⟨i⟩⟩
            invFun := fun i ↦ i.as.down
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      Finset.univ.filter (fun pq ↦ φ_Δ.obj pq.1 = .source ∧ φ_Δ.obj pq.2 = .target)
    let subPair (pq : cosimplicialThickening.{u}.obj ⦋d⦌ × cosimplicialThickening.{u}.obj ⦋d⦌) :
        H_B.Subcomplex :=
      if h : φ_Δ.obj pq.1 = .source ∧ φ_Δ.obj pq.2 = .target then
        SSet.Subcomplex.range (φ_Δ.map pq.1 pq.2 ≫ eqToHom (by rw [h.1, h.2]; rfl))
      else ⊥
    let E : H_B.Subcomplex := SSet.Subcomplex.range f_A ⊔ ⨆ pq ∈ pairSet, subPair pq
    have hfinE : (E : SSet.{u}).Finite := by
      have : (SSet.Subcomplex.range f_A : SSet.{u}).Finite :=
        SSet.finite_of_epi (SSet.Subcomplex.toRange f_A)
      have hfin_pairs : ((⨆ pq ∈ pairSet, subPair pq : H_B.Subcomplex) : SSet.{u}).Finite := by
        apply finite_biSup_subcomplex
        intro pq _
        dsimp only [subPair]
        split_ifs with h
        · have : (pq.1 ⟶[SSet.{u}] pq.2).Finite := finite_simplicialThickening_hom d pq.1 pq.2
          exact SSet.finite_of_epi (SSet.Subcomplex.toRange _)
        · exact SSet.finite_of_iso (initialIsoIsInitial Subcomplex.isInitialBot)
      exact finite_sup_subcomplex _ _
    let ψ_A : coherentRealization.obj A ⟶ walkingArrow.{u} E :=
      isoA.inv ≫ walkingArrowMap.{u} (SSet.Subcomplex.lift f_A le_sup_left)
    have hψA_comp : ψ_A ≫ walkingArrowMap.{u} E.ι = coherentRealization.map j ≫ isoB.inv := by
      dsimp only [ψ_A]
      rw [Category.assoc, ← walkingArrowMap_comp, SSet.Subcomplex.lift_ι, ← hφA_eq]
      dsimp only [φ_A]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    -- Lift `φ_Δ` along `walkingArrowMap E.ι`
    have hle_Δ : ∀ (i k : cosimplicialThickening.{u}.obj ⦋d⦌)
        (hi : φ_Δ.obj i = .source) (hk : φ_Δ.obj k = .target),
        SSet.Subcomplex.range (φ_Δ.map i k ≫ eqToHom (walkingArrow_hom_st hi hk)) ≤ E := by
      intro i k hi' hk'
      refine le_trans ?_ le_sup_right
      have hmem : (i, k) ∈ pairSet := by
        dsimp only [pairSet]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hi', hk'⟩
      have hsub : subPair (i, k) =
          SSet.Subcomplex.range (φ_Δ.map i k ≫ eqToHom (walkingArrow_hom_st hi' hk')) := by
        dsimp only [subPair]
        split_ifs with h'
        · rfl
        · exact False.elim (h' ⟨hi', hk'⟩)
      rw [← hsub]
      exact le_biSup (fun pq ↦ subPair pq) hmem
    let ψ_Δ_thick : cosimplicialThickening.{u}.obj ⦋d⦌ ⟶ walkingArrow.{u} E :=
      liftFunctorToWalkingArrowSubcomplex E φ_Δ hle_Δ
    have hψΔ_thick_comp : ψ_Δ_thick ≫ walkingArrowMap.{u} E.ι = φ_Δ :=
      liftFunctorToWalkingArrowSubcomplex_comp E φ_Δ hle_Δ
    let ψ_Δ : coherentRealization.obj (Δ[d] : SSet.{u}) ⟶ walkingArrow.{u} E :=
      coherentRealizationStdSimplexIso.{u}.hom.app ⦋d⦌ ≫ ψ_Δ_thick
    have hψΔ_comp : ψ_Δ ≫ walkingArrowMap.{u} E.ι = coherentRealization.map b ≫ isoB.inv := by
      dsimp only [ψ_Δ]
      rw [Category.assoc, hψΔ_thick_comp]
      dsimp only [φ_Δ]
      rw [← Category.assoc, Iso.hom_inv_id_app]
      exact Category.id_comp _
    have hsq_E : coherentRealization.map (SSet.boundary d).ι ≫ ψ_Δ =
        coherentRealization.map g ≫ ψ_A := by
      apply walkingArrowMap_mono_right_cancel E.ι
      rw [Category.assoc, hψΔ_comp, Category.assoc, hψA_comp, ← Category.assoc, ← Category.assoc,
        ← coherentRealization.map_comp, ← coherentRealization.map_comp, hpo.w]
    let ρ : coherentRealization.obj B ⟶ walkingArrow.{u} E := hpoC.desc ψ_Δ ψ_A hsq_E
    have hρ_comp : ρ ≫ walkingArrowMap.{u} E.ι = isoB.inv := by
      apply hpoC.hom_ext
      · rw [← Category.assoc, hpoC.inl_desc, hψΔ_comp]
      · rw [← Category.assoc, hpoC.inr_desc, hψA_comp]
    have hid_B : (isoB.hom ≫ ρ) ≫ walkingArrowMap.{u} E.ι = 𝟙 (walkingArrow.{u} H_B) := by
      rw [Category.assoc, hρ_comp, Iso.hom_inv_id]
    have hs_obj : (isoB.hom ≫ ρ).obj .source = .source := by
      have h1 := congrArg (fun F : walkingArrow.{u} H_B ⟶ walkingArrow.{u} H_B ↦ F.obj .source) hid_B
      change (walkingArrowMap.{u} E.ι).obj ((isoB.hom ≫ ρ).obj .source) = .source at h1
      cases hx : (isoB.hom ≫ ρ).obj .source
      · rfl
      · rw [hx] at h1; cases h1
    have ht_obj : (isoB.hom ≫ ρ).obj .target = .target := by
      have h1 := congrArg (fun F : walkingArrow.{u} H_B ⟶ walkingArrow.{u} H_B ↦ F.obj .target) hid_B
      change (walkingArrowMap.{u} E.ι).obj ((isoB.hom ≫ ρ).obj .target) = .target at h1
      cases hx : (isoB.hom ≫ ρ).obj .target
      · rw [hx] at h1; cases h1
      · rfl
    let sec : H_B ⟶ E := (isoB.hom ≫ ρ).map .source .target ≫ eqToHom (by rw [hs_obj, ht_obj]; rfl)
    have hsec : sec ≫ E.ι = 𝟙 H_B := by
      have hm := enrichedFunctor_congr_map hid_B Obj.source Obj.target
      have haux : ∀ (u v : Obj.{u} (E : SSet.{u})) (hu : u = .source) (hv : v = .target)
          (f : ((Obj.source : Obj.{u} H_B) ⟶[SSet.{u}] Obj.target) ⟶ (u ⟶[SSet.{u}] v)),
          (f ≫ eqToHom (by rw [hu, hv]; rfl)) ≫ E.ι =
            (f ≫ (walkingArrowMap.{u} E.ι).map u v) ≫
              eqToHom (by rw [hu, hv]; rfl) := by
        rintro _ _ rfl rfl f
        change (f ≫ eqToHom rfl) ≫ E.ι = (f ≫ E.ι) ≫ eqToHom rfl
        simp
      dsimp only [sec]
      exact (haux _ _ hs_obj ht_obj ((isoB.hom ≫ ρ).map .source .target)).trans hm
    have : IsSplitEpi E.ι := ⟨⟨sec, hsec⟩⟩
    exact SSet.finite_of_epi E.ι
  -- Induction on skeletons `S.skeleton d` for `d ≥ 1`.
  have hSkel : ∀ d : ℕ, 1 ≤ d → P (S.skeleton d) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_or_lt_of_le hd with h1 | hgt
      · rw [← h1]; exact hBase
      · have hd1 : 1 ≤ d := Nat.le_of_lt_succ hgt
        have hPd := ih hd1
        let _ : Fintype (S.nonDegenerate d) := Fintype.ofFinite _
        have hFinset : ∀ (T : Finset (S.nonDegenerate d)),
            P (S.skeleton d ⊔ ⨆ y ∈ T, SSet.Subcomplex.ofSimplex y.1) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            have hempty : S.skeleton d ⊔ ⨆ y ∈ (∅ : Finset (S.nonDegenerate d)),
                SSet.Subcomplex.ofSimplex y.1 = S.skeleton d := by simp
            rw [hempty]; exact hPd
          | insert a T ha ihT =>
            have hnotMem := notMem_skeleton_sup_biSup_ofSimplex T ha
            have hins : S.skeleton d ⊔ ⨆ y ∈ insert a T, SSet.Subcomplex.ofSimplex y.1 =
                (S.skeleton d ⊔ ⨆ y ∈ T, SSet.Subcomplex.ofSimplex y.1) ⊔
                  SSet.Subcomplex.ofSimplex a.1 := by
              simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
              ac_rfl
            rw [hins]
            exact hStep d hd1 _ le_sup_left a hnotMem ihT
        rw [skeleton_succ_eq_sup_ofSimplex S d]
        exact hFinset Finset.univ
  obtain ⟨N, _⟩ := S.hasDimensionLT_of_finite
  have htop : S.skeleton (max N 1) = ⊤ := by
    have : S.HasDimensionLT (max N 1) := SSet.hasDimensionLT_of_le S N (max N 1) (le_max_left N 1)
    exact skeleton_eq_top_of_hasDimensionLT S (max N 1)
  have hPtop : P ⊤ := htop ▸ hSkel (max N 1) (le_max_right N 1)
  have hfinTop : (twoVertexSource ((⊤ : S.Subcomplex).ι ≫ p) (e₀A ⊤ le_top) ⟶[SSet.{u}]
      twoVertexTarget ((⊤ : S.Subcomplex).ι ≫ p) (e₁A ⊤ le_top)).Finite := hPtop le_top
  -- Transfer finiteness along `⊤ ≅ S` via `SSet.Subcomplex.topIso S`.
  let topI : (⊤ : S.Subcomplex).toSSet ≅ S := SSet.Subcomplex.topIso S
  have htop_comp : topI.hom ≫ p = (⊤ : S.Subcomplex).ι ≫ p := by
    ext d ⟨s, hs⟩; rfl
  let isoTop : walkingArrow.{u} (twoVertexSource ((⊤ : S.Subcomplex).ι ≫ p) (e₀A ⊤ le_top) ⟶[SSet.{u}]
        twoVertexTarget ((⊤ : S.Subcomplex).ι ≫ p) (e₁A ⊤ le_top)) ≅
      walkingArrow.{u} (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁) :=
    coherentRealizationIsoWalkingArrow _ _ _ ≪≫
      coherentRealization.mapIso topI ≪≫
      (coherentRealizationIsoWalkingArrow p e₀ e₁).symm
  have hs_top : isoTop.hom.obj .source = .source := by
    have hover : ((overInterval p).obj
        ((coherentRealization.map topI.hom).obj
          (twoVertexSource ((⊤ : S.Subcomplex).ι ≫ p) (e₀A ⊤ le_top)))).down = 0 := by
      have hnat := overInterval_comp topI.hom p
      rw [htop_comp] at hnat
      exact (congrArg (fun F : coherentRealization.obj (⊤ : S.Subcomplex).toSSet ⟶ intervalCat.{u} ↦
        (F.obj _).down) hnat).trans (twoVertexSource_over _ _)
    have heq := eq_twoVertexSource_of_over_zero p e₀ hover
    change (coherentRealizationIsoWalkingArrow p e₀ e₁).inv.obj
      ((coherentRealization.map topI.hom).obj
        (twoVertexSource ((⊤ : S.Subcomplex).ι ≫ p) (e₀A ⊤ le_top))) = .source
    rw [heq]
    exact congrArg (fun F : walkingArrow.{u}
          (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁) ⟶
        walkingArrow.{u}
          (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁) ↦ F.obj .source)
      (coherentRealizationIsoWalkingArrow p e₀ e₁).hom_inv_id
  have ht_top : isoTop.hom.obj .target = .target := by
    have hover : ((overInterval p).obj
        ((coherentRealization.map topI.hom).obj
          (twoVertexTarget ((⊤ : S.Subcomplex).ι ≫ p) (e₁A ⊤ le_top)))).down = 1 := by
      have hnat := overInterval_comp topI.hom p
      rw [htop_comp] at hnat
      exact (congrArg (fun F : coherentRealization.obj (⊤ : S.Subcomplex).toSSet ⟶ intervalCat.{u} ↦
        (F.obj _).down) hnat).trans (twoVertexTarget_over _ _)
    have heq := eq_twoVertexTarget_of_over_one p e₁ hover
    change (coherentRealizationIsoWalkingArrow p e₀ e₁).inv.obj
      ((coherentRealization.map topI.hom).obj
        (twoVertexTarget ((⊤ : S.Subcomplex).ι ≫ p) (e₁A ⊤ le_top))) = .target
    rw [heq]
    exact congrArg (fun F : walkingArrow.{u}
          (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁) ⟶
        walkingArrow.{u}
          (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁) ↦ F.obj .target)
      (coherentRealizationIsoWalkingArrow p e₀ e₁).hom_inv_id
  let homI : (twoVertexSource ((⊤ : S.Subcomplex).ι ≫ p) (e₀A ⊤ le_top) ⟶[SSet.{u}]
        twoVertexTarget ((⊤ : S.Subcomplex).ι ≫ p) (e₁A ⊤ le_top)) ≅
      (twoVertexSource p e₀ ⟶[SSet.{u}] twoVertexTarget p e₁) :=
    @asIso _ _ _ _ (isoTop.hom.map .source .target)
      (isIso_hom_map_of_iso isoTop .source .target) ≪≫ eqToIso (by rw [hs_top, ht_top]; rfl)
  exact @SSet.finite_of_iso _ _ homI hfinTop

/-! ### Part 3c: Fiber collapse along `joyalModelCategory_isLeftProper` -/

/-- Collapsing one fiber `correspondenceFiber p k` of `p : X ⟶ Δ[1]` to a point `Δ[0]` via
pushout preserves finiteness, gives a Joyal weak equivalence whenever `correspondenceFiber p k ⟶ Δ[0]`
is a categorical equivalence, makes the `k`-fiber `≅ Δ[0]`, and preserves the opposite fiber. -/
private theorem collapse_fiber_pushout {X : SSet.{u}} [X.Finite]
    (p : X ⟶ (Δ[1] : SSet.{u})) (k : Fin 2)
    (hw : SimplicialMap.IsCategoricalEquivalence
      (stdSimplex.isTerminalObj₀.from (correspondenceFiber p k))) :
    ∃ (X' : SSet.{u}) (_ : X'.Finite) (q : X ⟶ X') (p' : X' ⟶ (Δ[1] : SSet.{u})),
      q ≫ p' = p ∧
      SimplicialMap.IsCategoricalEquivalence q ∧
      Nonempty ((Δ[0] : SSet.{u}) ≅ correspondenceFiber p' k) ∧
      ∀ j : Fin 2, j ≠ k → Nonempty (correspondenceFiber p j ≅ correspondenceFiber p' j) := by
  let vk : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm k)
  let ιk : correspondenceFiber p k ⟶ X := pullback.fst p vk
  let fk : correspondenceFiber p k ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let X' : SSet.{u} := pushout ιk fk
  let q : X ⟶ X' := pushout.inl ιk fk
  let ptMap : (Δ[0] : SSet.{u}) ⟶ X' := pushout.inr ιk fk
  have hsq_p : ιk ≫ p = fk ≫ vk := by
    rw [pullback.condition]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let p' : X' ⟶ Δ[1] := pushout.desc p vk hsq_p
  have hqp : q ≫ p' = p := pushout.inl_desc _ _ _
  have hptp : ptMap ≫ p' = vk := pushout.inr_desc _ _ _
  -- 1. `X'` is finite since `X ⨿ Δ[0] ↠ X'` is an epimorphism.
  have hfinX' : X'.Finite := by
    let cov : X ⨿ (Δ[0] : SSet.{u}) ⟶ X' := coprod.desc q ptMap
    have hcov_epi : Epi cov := by
      rw [NatTrans.epi_iff_epi_app]
      intro d
      rw [CategoryTheory.epi_iff_surjective]
      intro y
      let ePo := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
        (pushoutIsPushout ιk fk)
      obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit ePo y
      cases j with
      | none =>
        exact ⟨(coprod.inl : X ⟶ _).app d (ιk.app d z),
          sset_comp_app_eq (coprod.inl_desc q ptMap) (ιk.app d z)⟩
      | some w =>
        cases w with
        | left =>
          exact ⟨(coprod.inl : X ⟶ _).app d z, sset_comp_app_eq (coprod.inl_desc q ptMap) z⟩
        | right =>
          exact ⟨(coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app d z,
            sset_comp_app_eq (coprod.inr_desc q ptMap) z⟩
    exact SSet.finite_of_epi cov
  -- 2. `q` is a categorical equivalence by left properness of the Joyal model structure.
  have hq_we : SimplicialMap.IsCategoricalEquivalence q := by
    have : Mono vk := mono_const_vertex k
    have : Mono ιk := pullback.fst_of_mono
    have hwe := (@isLeftProper_iff SSet.{u} _ joyalModelCategory.{u}).1 joyalModelCategory_isLeftProper
      (IsPushout.of_hasPushout ιk fk)
      (@Cofibration.mk SSet.{u} _ _ _ ιk
        (@ModelCategory.categoryWithCofibrations SSet.{u} _ joyalModelCategory.{u})
        (by rw [joyalModelCategory_classes.{u}.1]; exact monomorphisms.infer_property ιk))
      (@WeakEquivalence.mk SSet.{u} _ _ _ fk
        (@ModelCategory.categoryWithWeakEquivalences SSet.{u} _ joyalModelCategory.{u})
        ((joyalModelCategory_weakEquivalences_iff fk).2 hw))
    exact (joyalModelCategory_weakEquivalences_iff q).1 hwe.mem
  -- 3. `correspondenceFiber p' k ≅ Δ[0]`.
  have hfib_k : Nonempty ((Δ[0] : SSet.{u}) ≅ correspondenceFiber p' k) := by
    let fk' : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber p' k :=
      pullback.lift ptMap (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hptp)
    have hfk'_iso : IsIso fk' := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      let _ := subsingleton_stdPoint_obj.{u} d
      rw [isIso_iff_bijective]
      constructor
      · intro a b _; exact Subsingleton.elim a b
      · intro z
        let x' := (pullback.fst p' vk).app d z
        have hp'x : p'.app d x' = vk.app d ((pullback.snd p' vk).app d z) :=
          pullback_app_eq (f := p') (g := vk) z
        let u0 : (Δ[0] : SSet.{u}).obj d := (pullback.snd p' vk).app d z
        refine ⟨u0, pullback_app_ext ?_ ?_⟩
        · change (fk' ≫ pullback.fst p' vk).app d u0 = x'
          rw [pullback.lift_fst]
          let ePo := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
            (pushoutIsPushout ιk fk)
          obtain ⟨j, s, hs⟩ := Types.jointly_surjective_of_isColimit ePo x'
          have hcond_d := congrArg (fun φ : correspondenceFiber p k ⟶ X' ↦ φ.app d)
            (pushout.condition (f := ιk) (g := fk))
          cases j with
          | none =>
            have h1 : ptMap.app d (fk.app d s) = q.app d (ιk.app d s) :=
              (ConcreteCategory.congr_hom hcond_d s).symm
            have hsub : u0 = fk.app d s := Subsingleton.elim _ _
            rw [hsub, h1]; exact hs
          | some w =>
            cases w with
            | left =>
              have hps : p.app d s = vk.app d u0 := by
                have h2 : p'.app d (q.app d s) = p.app d s := sset_comp_app_eq hqp s
                change q.app d s = x' at hs
                rw [← h2, hs]; exact hp'x
              let eLim := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
                (pullbackIsPullback p vk)
              obtain ⟨c, hc1, _⟩ := Types.exists_of_isPullback
                (IsPullback.of_isLimit ((isLimitMapConePullbackConeEquiv _ _).1 eLim)) s u0 hps
              have h1 : ptMap.app d (fk.app d c) = q.app d (ιk.app d c) :=
                (ConcreteCategory.congr_hom hcond_d c).symm
              have hsub : u0 = fk.app d c := Subsingleton.elim _ _
              change ιk.app d c = s at hc1
              rw [hsub, h1, hc1]; exact hs
            | right =>
              have hsub : u0 = s := Subsingleton.elim _ _
              rw [hsub]; exact hs
        · change (fk' ≫ pullback.snd p' vk).app d u0 = u0
          rw [pullback.lift_snd]; rfl
    exact ⟨asIso fk'⟩
  -- 4. For `j ≠ k`, `correspondenceFiber p j ≅ correspondenceFiber p' j`.
  have hfib_j : ∀ j : Fin 2, j ≠ k →
      Nonempty (correspondenceFiber p j ≅ correspondenceFiber p' j) := by
    intro j hjk
    let vj : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm j)
    let fj : correspondenceFiber p j ⟶ correspondenceFiber p' j :=
      pullback.lift (pullback.fst p vj ≫ q) (pullback.snd p vj)
        (by rw [Category.assoc, hqp, pullback.condition])
    have hfj_iso : IsIso fj := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      let _ := subsingleton_stdPoint_obj.{u} d
      rw [isIso_iff_bijective]
      have : Mono vk := mono_const_vertex k
      have : Mono ιk := pullback.fst_of_mono
      have hpo_d := (isColimitMapCoconePushoutCoconeEquiv _ _).1
        (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
          (pushoutIsPushout ιk fk))
      have hne_jk : ∀ (u₁ u₂ : (Δ[0] : SSet.{u}).obj d), vj.app d u₁ ≠ vk.app d u₂ := by
        intro u₁ u₂ heq
        have hval := congrArg (fun s ↦ (stdSimplex.objEquiv s).toOrderHom 0) heq
        exact hjk hval
      constructor
      · intro a b hab
        have hfst_q : q.app d ((pullback.fst p vj).app d a) =
            q.app d ((pullback.fst p vj).app d b) := by
          have := congrArg ((pullback.fst p' vj).app d) hab
          rw [sset_comp_app_eq (pullback.lift_fst _ _ _) a,
            sset_comp_app_eq (pullback.lift_fst _ _ _) b] at this
          exact this
        have hpa : p.app d ((pullback.fst p vj).app d a) = vj.app d ((pullback.snd p vj).app d a) :=
          pullback_app_eq (f := p) (g := vj) a
        have hpb : p.app d ((pullback.fst p vj).app d b) = vj.app d ((pullback.snd p vj).app d b) :=
          pullback_app_eq (f := p) (g := vj) b
        -- Use a test map `X' ⟶ Type` separating elements outside `range ιk`.
        let sep : X.obj d → Option (X.obj d) := fun x ↦
          if p.app d x = vk.app d (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
          then none else some x
        have hsep_eq : (ιk.app d ≫ TypeCat.ofHom sep) = (fk.app d ≫ TypeCat.ofHom (fun _ ↦ none)) := by
          apply ConcreteCategory.hom_ext; intro c
          change sep (ιk.app d c) = none
          dsimp only [sep]
          have hpc : p.app d (ιk.app d c) = vk.app d ((pullback.snd p vk).app d c) :=
            pullback_app_eq (f := p) (g := vk) c
          have hu : (pullback.snd p vk).app d c =
              stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0) :=
            Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) _ _
          rw [hpc, hu]; simp
        let descSep : X'.obj d ⟶ Option (X.obj d) :=
          (IsPushout.of_isColimit hpo_d).desc (TypeCat.ofHom sep) (TypeCat.ofHom fun _ ↦ none) hsep_eq
        have hdesc_q : ∀ x : X.obj d, descSep (q.app d x) = sep x := fun x ↦
          ConcreteCategory.congr_hom ((IsPushout.of_isColimit hpo_d).inl_desc _ _ hsep_eq) x
        have hsep_ab := congrArg descSep hfst_q
        rw [hdesc_q, hdesc_q] at hsep_ab
        have hna : p.app d ((pullback.fst p vj).app d a) ≠
            vk.app d (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
          rw [hpa]; exact hne_jk _ _
        have hnb : p.app d ((pullback.fst p vj).app d b) ≠
            vk.app d (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
          rw [hpb]; exact hne_jk _ _
        dsimp only [sep] at hsep_ab
        simp only [hna, hnb, ↓reduceIte, Option.some.injEq] at hsep_ab
        exact pullback_app_ext hsep_ab (Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj d) _ _)
      · intro z
        let x' := (pullback.fst p' vj).app d z
        have hp'x : p'.app d x' = vj.app d ((pullback.snd p' vj).app d z) :=
          pullback_app_eq (f := p') (g := vj) z
        let ePo := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
          (pushoutIsPushout ιk fk)
        obtain ⟨idx, s, hs⟩ := Types.jointly_surjective_of_isColimit ePo x'
        cases idx with
        | none =>
          exfalso
          have h1 : p'.app d (q.app d (ιk.app d s)) = vk.app d ((pullback.snd p vk).app d s) := by
            have h2 : p'.app d (q.app d (ιk.app d s)) = p.app d (ιk.app d s) :=
              sset_comp_app_eq hqp (ιk.app d s)
            rw [h2]; exact pullback_app_eq (f := p) (g := vk) s
          change q.app d (ιk.app d s) = x' at hs
          rw [hs, hp'x] at h1
          exact hne_jk _ _ h1
        | some w =>
          cases w with
          | left =>
            have hps : p.app d s = vj.app d ((pullback.snd p' vj).app d z) := by
              have h2 : p'.app d (q.app d s) = p.app d s := sset_comp_app_eq hqp s
              change q.app d s = x' at hs
              rw [← h2, hs]; exact hp'x
            let eLim_j := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
              (pullbackIsPullback p vj)
            obtain ⟨c, hc1, hc2⟩ := Types.exists_of_isPullback
              (IsPullback.of_isLimit ((isLimitMapConePullbackConeEquiv _ _).1 eLim_j))
              s ((pullback.snd p' vj).app d z) hps
            refine ⟨c, pullback_app_ext ?_ ?_⟩
            · change (fj ≫ pullback.fst p' vj).app d c = x'
              rw [pullback.lift_fst]
              change q.app d ((pullback.fst p vj).app d c) = x'
              change (pullback.fst p vj).app d c = s at hc1
              rw [hc1]; exact hs
            · change (fj ≫ pullback.snd p' vj).app d c = (pullback.snd p' vj).app d z
              rw [pullback.lift_snd]; exact hc2
          | right =>
            exfalso
            have h1 : p'.app d (ptMap.app d s) = vk.app d s := sset_comp_app_eq hptp s
            change ptMap.app d s = x' at hs
            rw [hs, hp'x] at h1
            exact hne_jk _ _ h1
    exact ⟨asIso fj⟩
  exact ⟨X', hfinX', q, p', hqp, hq_we, hfib_k, hfib_j⟩

/-- For any simplicial set `S` and `p : S ⟶ Δ[1]`, `((overInterval p).obj z).down` agrees with
evaluating `p` on the vertex `coherentRealizationObjectsIso.hom.app S z`. -/
private theorem overInterval_obj_eq_eval {S : SSet.{u}} (p : S ⟶ (Δ[1] : SSet.{u}))
    (z : coherentRealization.obj S) :
    ((overInterval p).obj z).down =
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (coherentRealizationObjectsIso.{u}.hom.app S z)) := by
  let _ := subsingleton_stdPoint_obj.{u} (op ⦋0⦌)
  let v : S _⦋0⦌ := coherentRealizationObjectsIso.{u}.hom.app S z
  let ptV : (Δ[0] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm v
  have hz : z = (coherentRealization.map ptV).obj
      ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) := by
    apply injective_of_mono (coherentRealizationObjectsIso.{u}.hom.app S)
    have hnat := coherentRealizationObjectsIso.{u}.hom.naturality_apply ptV
      ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)
    change coherentRealizationObjectsIso.{u}.hom.app S
        ((coherentRealization.map ptV).obj
          ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)) =
      ptV.app (op ⦋0⦌) (coherentRealizationObjectsIso.{u}.hom.app (Δ[0] : SSet.{u})
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)) at hnat
    rw [hnat]
    have h0 : coherentRealizationObjectsIso.{u}.hom.app (Δ[0] : SSet.{u})
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) =
        stdSimplex.obj₀Equiv.symm 0 :=
      Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj (op ⦋0⦌)) _ _
    rw [h0]
    have h0' : stdSimplex.obj₀Equiv.symm (0 : Fin 1) =
        stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj (op ⦋0⦌)) _ _
    change v = (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    rw [h0', SSet.yonedaEquiv_symm_app_objEquiv_symm v (𝟙 ⦋0⦌), op_id, S.map_id]; rfl
  conv_lhs => rw [hz]
  have hcomp := overInterval_comp ptV p
  have h1 := congrArg (fun F : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ intervalCat.{u} ↦
    (F.obj ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)).down) hcomp
  change ((overInterval p).obj _).down = ((overInterval (ptV ≫ p)).obj _).down at h1
  rw [h1]
  have hconst : ptV ≫ p = stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫
      SSet.const (p.app (op ⦋0⦌) v) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.const_app]
    change p.app (op ⦋0⦌) (SSet.yonedaEquiv ptV) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (p.app (op ⦋0⦌) v)
    have hc0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
    rw [hc0, op_id, (Δ[1] : SSet.{u}).map_id, Equiv.apply_symm_apply]; rfl
  have hconst' : ptV ≫ p = stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫
      SSet.const (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) v))) := by
    simpa only [Equiv.symm_apply_apply] using hconst
  rw [hconst']
  exact overInterval_const_obj (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) v)) _

/-- Main Direction 2 theorem: if a two-object simplicial category `D` (with contractible
endomorphisms of `Y` and `X`, initial backward Hom `X ⟶ Y`, and every object equivalent in `hD`
to `Y` or `X`) receives a Bergner/Dwyer–Kan weak equivalence from `C[S]` for some finite
simplicial set `S`, then `|Y ⟶ X|` is homotopy equivalent to the realization of a finite
simplicial set. -/
private theorem exists_finite_homotopyEquiv_of_finite_presentation
    {D : Type*} [EnrichedCategory SSet.{u} D] (Y X : D)
    (htwo : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y))
    {S : SSet.{u}} [S.Finite]
    (F : EnrichedFunctor SSet.{u} (coherentRealization.obj S) D)
    (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    ∃ H' : SSet.{u}, H'.Finite ∧
      Nonempty (ContinuousMap.HomotopyEquiv |H'| |Y ⟶[SSet.{u}] X|) := by
  open LeanFormalizations.Quasicategories.SimplicialComponents in
  have hXY_empty : IsEmpty (of.{u} X ⟶ of.{u} Y) := by
    refine ⟨fun f ↦ ?_⟩
    have hp : SSet.π₀ (X ⟶[SSet.{u}] Y) := (homEquiv.{u} X Y) f
    obtain ⟨v, _⟩ := SSet.π₀.mk_surjective hp
    exact (isEmpty_of_isInitial_sset hBack (op ⦋0⦌)).false v
  have hYX_not_iso : ¬ Nonempty (of.{u} Y ≅ of.{u} X) := by
    rintro ⟨e⟩
    exact hXY_empty.false e.inv
  -- Step 1: label vertices of `S` by `0` if `F(v) ≅ Y` in `hD`, else `1` (`F(v) ≅ X`).
  let vObj (v : S _⦋0⦌) : coherentRealization.obj S :=
    coherentRealizationObjectsIso.{u}.inv.app S v
  let label (v : S _⦋0⦌) : Fin 2 :=
    if Nonempty (of.{u} (F.obj (vObj v)) ≅ of.{u} Y) then 0 else 1
  have hlabel_zero_iff : ∀ v : S _⦋0⦌,
      label v = 0 ↔ Nonempty (of.{u} (F.obj (vObj v)) ≅ of.{u} Y) := fun v ↦ by
    dsimp only [label]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h' ↦ False.elim (h h')⟩
  have hlabel_one_iff : ∀ v : S _⦋0⦌,
      label v = 1 ↔ Nonempty (of.{u} (F.obj (vObj v)) ≅ of.{u} X) := fun v ↦ by
    dsimp only [label]; split_ifs with h
    · refine ⟨fun h1 ↦ absurd h1 (by decide), fun ⟨eX⟩ ↦ ?_⟩
      obtain ⟨eY⟩ := h
      exact False.elim (hYX_not_iso ⟨eY.symm ≪≫ eX⟩)
    · rcases htwo (F.obj (vObj v)) with hY | hX
      · exact False.elim (h hY)
      · exact ⟨fun _ ↦ hX, fun _ ↦ rfl⟩
  -- Every 1-simplex in `S` has nondecreasing vertex labels.
  have hedge_mono : ∀ (e : S _⦋1⦌),
      label (S.map (SimplexCategory.δ (1 : Fin 2)).op e) ≤
        label (S.map (SimplexCategory.δ (0 : Fin 2)).op e) := by
    intro e
    by_contra hlt
    have h1 : label (S.map (SimplexCategory.δ (1 : Fin 2)).op e) = 1 := by
      have : (label (S.map (SimplexCategory.δ (1 : Fin 2)).op e)).val ≤ 1 := Nat.le_of_lt_succ (Fin.isLt _)
      have : (label (S.map (SimplexCategory.δ (0 : Fin 2)).op e)).val <
          (label (S.map (SimplexCategory.δ (1 : Fin 2)).op e)).val := Nat.lt_of_not_ge hlt
      exact Fin.ext (by omega)
    have h0 : label (S.map (SimplexCategory.δ (0 : Fin 2)).op e) = 0 := by
      have : (label (S.map (SimplexCategory.δ (0 : Fin 2)).op e)).val <
          (label (S.map (SimplexCategory.δ (1 : Fin 2)).op e)).val := Nat.lt_of_not_ge hlt
      rw [h1] at this
      exact Fin.ext (by omega)
    obtain ⟨eX⟩ := (hlabel_one_iff _).1 h1
    obtain ⟨eY⟩ := (hlabel_zero_iff _).1 h0
    -- Build a morphism `of (F (vObj s)) ⟶ of (F (vObj t))` from the 1-simplex `e`.
    let fe : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm e
    let G : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ coherentRealization.obj S :=
      coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌ ≫ coherentRealization.map fe
    have hG0 : G.obj ⟨⟨0⟩⟩ = vObj (S.map (SimplexCategory.δ (1 : Fin 2)).op e) := by
      apply injective_of_mono (coherentRealizationObjectsIso.{u}.hom.app S)
      have hnat := coherentRealizationObjectsIso.{u}.hom.naturality_apply fe
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌).obj ⟨⟨0⟩⟩)
      change coherentRealizationObjectsIso.{u}.hom.app S (G.obj ⟨⟨0⟩⟩) =
        fe.app (op ⦋0⦌) (coherentRealizationObjectsIso.{u}.hom.app (Δ[1] : SSet.{u})
          ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌).obj ⟨⟨0⟩⟩)) at hnat
      rw [hnat, coherentRealizationObjectsIso_stdSimplex]
      have hcancel0 : (coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj
          ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌).obj ⟨⟨0⟩⟩) = ⟨⟨0⟩⟩ :=
        congrArg (fun K : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ _ ↦ K.obj ⟨⟨0⟩⟩)
          (coherentRealizationStdSimplexIso.{u}.inv_hom_id_app ⦋1⦌)
      rw [hcancel0]
      have hv : coherentRealizationObjectsIso.{u}.hom.app S
          (vObj (S.map (SimplexCategory.δ (1 : Fin 2)).op e)) =
          S.map (SimplexCategory.δ (1 : Fin 2)).op e :=
        ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.inv_hom_id_app S) _
      rw [hv]
      have hδ1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i; rfl
      change (SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))) = _
      rw [hδ1]
      exact SSet.yonedaEquiv_symm_app_objEquiv_symm e (SimplexCategory.δ (1 : Fin 2))
    have hG1 : G.obj ⟨⟨1⟩⟩ = vObj (S.map (SimplexCategory.δ (0 : Fin 2)).op e) := by
      apply injective_of_mono (coherentRealizationObjectsIso.{u}.hom.app S)
      have hnat := coherentRealizationObjectsIso.{u}.hom.naturality_apply fe
        ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌).obj ⟨⟨1⟩⟩)
      change coherentRealizationObjectsIso.{u}.hom.app S (G.obj ⟨⟨1⟩⟩) =
        fe.app (op ⦋0⦌) (coherentRealizationObjectsIso.{u}.hom.app (Δ[1] : SSet.{u})
          ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌).obj ⟨⟨1⟩⟩)) at hnat
      rw [hnat, coherentRealizationObjectsIso_stdSimplex]
      have hcancel1 : (coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj
          ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋1⦌).obj ⟨⟨1⟩⟩) = ⟨⟨1⟩⟩ :=
        congrArg (fun K : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ _ ↦ K.obj ⟨⟨1⟩⟩)
          (coherentRealizationStdSimplexIso.{u}.inv_hom_id_app ⦋1⦌)
      rw [hcancel1]
      have hv : coherentRealizationObjectsIso.{u}.hom.app S
          (vObj (S.map (SimplexCategory.δ (0 : Fin 2)).op e)) =
          S.map (SimplexCategory.δ (0 : Fin 2)).op e :=
        ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.inv_hom_id_app S) _
      rw [hv]
      have hδ0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i; rfl
      change (SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))) = _
      rw [hδ0]
      exact SSet.yonedaEquiv_symm_app_objEquiv_symm e (SimplexCategory.δ (0 : Fin 2))
    let p01 : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ :=
      { I := {⟨0⟩, ⟨1⟩}
        left := by simp
        right := by simp
        left_le := fun _ _ ↦ Fin.zero_le _
        le_right := fun r _ ↦ Fin.le_last r.down }
    let edge0 : ((⟨⟨0⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶[SSet.{u}] ⟨⟨1⟩⟩) _⦋0⦌ :=
      (CategoryTheory.Functor.const (Fin 1)).obj p01
    let m0 : (F.obj (G.obj ⟨⟨0⟩⟩) ⟶[SSet.{u}] F.obj (G.obj ⟨⟨1⟩⟩)) _⦋0⦌ :=
      (F.map (G.obj ⟨⟨0⟩⟩) (G.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌)
        ((G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) edge0)
    let m0' : (F.obj (vObj (S.map (SimplexCategory.δ (1 : Fin 2)).op e)) ⟶[SSet.{u}]
        F.obj (vObj (S.map (SimplexCategory.δ (0 : Fin 2)).op e))) _⦋0⦌ := by
      rw [← hG0, ← hG1]; exact m0
    let f_arr : of.{u} (F.obj (vObj (S.map (SimplexCategory.δ (1 : Fin 2)).op e))) ⟶
        of.{u} (F.obj (vObj (S.map (SimplexCategory.δ (0 : Fin 2)).op e))) :=
      (homEquiv.{u} _ _).symm (SSet.π₀.mk m0')
    exact hXY_empty.false (eX.inv ≫ f_arr ≫ eY.hom)
  -- Step 2: assemble `p : S ⟶ Δ[1]` from the monotone vertex labeling.
  let p : S ⟶ (Δ[1] : SSet.{u}) :=
    { app := fun d ↦ TypeCat.ofHom fun σ ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ label (S.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ), fun a b hab ↦ by
            let θ : ⦋1⦌ ⟶ d.unop := SimplexCategory.Hom.mk
              ⟨fun k : Fin 2 ↦ if k = 0 then a else b, fun x y hxy ↦ by
                fin_cases x <;> fin_cases y
                · exact le_rfl
                · exact hab
                · exact absurd hxy (by decide)
                · exact le_rfl⟩
            have h0 : SimplexCategory.δ (1 : Fin 2) ≫ θ = SimplexCategory.const ⦋0⦌ d.unop a := by
              ext k; fin_cases k; rfl
            have h1 : SimplexCategory.δ (0 : Fin 2) ≫ θ = SimplexCategory.const ⦋0⦌ d.unop b := by
              ext k; fin_cases k; rfl
            have hm := hedge_mono (S.map θ.op σ)
            rw [← Functor.map_comp_apply, ← op_comp, h0,
              ← Functor.map_comp_apply, ← op_comp, h1] at hm
            exact hm⟩)
      naturality := fun d₁ d₂ f ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        apply stdSimplex.objEquiv.injective
        ext i
        apply congrArg Fin.val
        change label (S.map (SimplexCategory.const ⦋0⦌ d₂.unop i).op (S.map f σ)) =
          label (S.map (SimplexCategory.const ⦋0⦌ d₁.unop (f.unop.toOrderHom i)).op σ)
        rw [← Quiver.Hom.op_unop f, ← Functor.map_comp_apply, ← op_comp]
        congr 2 }
  have hp_vertex : ∀ v : S _⦋0⦌, stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) v) = label v := fun v ↦ by
    change label (S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = label v
    have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext i; fin_cases i; rfl
    rw [hc, op_id, S.map_id]; rfl
  -- Step 3: show `correspondenceFiber p 0 ⟶ Δ[0]` and `correspondenceFiber p 1 ⟶ Δ[0]`
  -- are categorical equivalences.
  have hFF := ((SimplicialFunctor.isGeometricEquivalence_iff F).1 hF).1
  have hES := ((SimplicialFunctor.isGeometricEquivalence_iff F).1 hF).2
  have hfib_we : ∀ k : Fin 2,
      SimplicialMap.IsCategoricalEquivalence
        (stdSimplex.isTerminalObj₀.from (correspondenceFiber p k)) := by
    intro k
    apply (SimplicialMap.isGeometricEquivalence_iff _).2
    let fk : correspondenceFiber p k ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    let vk : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm k)
    let ιk : correspondenceFiber p k ⟶ S := pullback.fst p vk
    -- Nonemptiness of fiber `k` from essential surjectivity of `F`.
    have hnonempty : ∃ a : coherentRealization.obj (correspondenceFiber p k), True := by
      obtain ⟨z, ⟨ez⟩⟩ := hES.mem_essImage (of.{u} (if k = 0 then Y else X))
      let v : S _⦋0⦌ := coherentRealizationObjectsIso.{u}.hom.app S z
      have hv_obj : vObj v = z :=
        ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.hom_inv_id_app S) z
      have hlv : label v = k := by
        fin_cases k
        · exact (hlabel_zero_iff v).2 ⟨eqToIso (by rw [hv_obj]; rfl) ≪≫ ez⟩
        · exact (hlabel_one_iff v).2 ⟨eqToIso (by rw [hv_obj]; rfl) ≪≫ ez⟩
      have hpv : p.app (op ⦋0⦌) v = vk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        apply stdSimplex.obj₀Equiv.injective
        rw [hp_vertex, hlv]; rfl
      let eLim := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
        (pullbackIsPullback p vk)
      obtain ⟨w, _, _⟩ := Types.exists_of_isPullback
        (IsPullback.of_isLimit ((isLimitMapConePullbackConeEquiv _ _).1 eLim))
        v (stdSimplex.obj₀Equiv.symm 0) hpv
      exact ⟨coherentRealizationObjectsIso.{u}.inv.app (correspondenceFiber p k) w, trivial⟩
    -- Full faithfulness: every hom in `C[correspondenceFiber p k]` has `toUnit` invertible in `H`.
    have hff_fk : SimplicialMap.IsFullyFaithful fk := by
      rw [SimplicialMap.isFullyFaithful_iff_geometric]
      intro a₀ b₀
      let a : coherentRealization.obj (correspondenceFiber p k) := a₀
      let b : coherentRealization.obj (correspondenceFiber p k) := b₀
      change IsIso (toSimplicialGeometricHomotopyCategory.map
        ((coherentRealization.map fk).map a b))
      -- Target hom in `C[Δ[0]]` has `toUnit` an isomorphism.
      let e0 := coherentRealizationStdSimplexIso.{u}.app ⦋0⦌
      have hTarget : IsIso (toUnit ((coherentRealization.map fk).obj a ⟶[SSet.{u}]
          (coherentRealization.map fk).obj b)) := by
        have hm := isIso_hom_map_of_iso e0 ((coherentRealization.map fk).obj a)
          ((coherentRealization.map fk).obj b)
        have ht := isIso_toUnit_thickZero (e0.hom.obj ((coherentRealization.map fk).obj a))
          (e0.hom.obj ((coherentRealization.map fk).obj b))
        have hcomp : e0.hom.map ((coherentRealization.map fk).obj a)
            ((coherentRealization.map fk).obj b) ≫
            toUnit (e0.hom.obj ((coherentRealization.map fk).obj a) ⟶[SSet.{u}]
              e0.hom.obj ((coherentRealization.map fk).obj b)) =
            toUnit ((coherentRealization.map fk).obj a ⟶[SSet.{u}]
              (coherentRealization.map fk).obj b) := toUnit_unique _ _
        have : IsIso (e0.hom.map ((coherentRealization.map fk).obj a)
            ((coherentRealization.map fk).obj b) ≫
            toUnit (e0.hom.obj ((coherentRealization.map fk).obj a) ⟶[SSet.{u}]
              e0.hom.obj ((coherentRealization.map fk).obj b))) :=
          @IsIso.comp_isIso _ _ _ _ _ _ _ hm ht
        rwa [hcomp] at this
      -- Source hom in `C[correspondenceFiber p k]` is isomorphic to `Hom_{C[S]}(ι a, ι b)`.
      have hIncl_iso : IsIso ((coherentRealization.map ιk).map a b) := by
        fin_cases k
        · have heq := realizeFiberZeroHom_incl p
          have h1 : IsIso ((realizeFiberZeroIso p).hom.map a b) :=
            isIso_hom_map_of_iso (realizeFiberZeroIso p) a b
          have heq_obj : ∀ x : coherentRealization.obj (correspondenceFiber p 0),
              (fiberIncl (overInterval p) 0).obj ((realizeFiberZeroIso p).hom.obj x) =
                (coherentRealization.map ιk).obj x :=
            fun x ↦ congrArg (fun G : coherentRealization.obj (correspondenceFiber p 0) ⟶
              coherentRealization.obj S ↦ G.obj x) heq
          have h2 : ((realizeFiberZeroIso p).hom.map a b ≫
              (fiberIncl (overInterval p) 0).map ((realizeFiberZeroIso p).hom.obj a)
                ((realizeFiberZeroIso p).hom.obj b)) ≫
              eqToHom (by rw [heq_obj a, heq_obj b]) =
            (coherentRealization.map ιk).map a b := enrichedFunctor_congr_map heq a b
          rw [← h2]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _
            (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 (IsIso.id _))
            (eqToIso (by rw [heq_obj a, heq_obj b])).isIso_hom
        · have heq := realizeFiberOneHom_incl p
          have h1 : IsIso ((realizeFiberOneIso p).hom.map a b) :=
            isIso_hom_map_of_iso (realizeFiberOneIso p) a b
          have heq_obj : ∀ x : coherentRealization.obj (correspondenceFiber p 1),
              (fiberIncl (overInterval p) 1).obj ((realizeFiberOneIso p).hom.obj x) =
                (coherentRealization.map ιk).obj x :=
            fun x ↦ congrArg (fun G : coherentRealization.obj (correspondenceFiber p 1) ⟶
              coherentRealization.obj S ↦ G.obj x) heq
          have h2 : ((realizeFiberOneIso p).hom.map a b ≫
              (fiberIncl (overInterval p) 1).map ((realizeFiberOneIso p).hom.obj a)
                ((realizeFiberOneIso p).hom.obj b)) ≫
              eqToHom (by rw [heq_obj a, heq_obj b]) =
            (coherentRealization.map ιk).map a b := enrichedFunctor_congr_map heq a b
          rw [← h2]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _
            (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 (IsIso.id _))
            (eqToIso (by rw [heq_obj a, heq_obj b])).isIso_hom
      -- Both `ι a` and `ι b` map under `F` to objects isomorphic in `hD` to `Y` (if `k=0`) or `X` (if `k=1`).
      let targetObj : D := if k = 0 then Y else X
      have hIsoObj : ∀ c : coherentRealization.obj (correspondenceFiber p k),
          Nonempty (of.{u} (F.obj ((coherentRealization.map ιk).obj c)) ≅ of.{u} targetObj) := by
        intro c
        let vc := coherentRealizationObjectsIso.{u}.hom.app S ((coherentRealization.map ιk).obj c)
        have hvc : vObj vc = (coherentRealization.map ιk).obj c :=
          ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.hom_inv_id_app S) _
        have hlv : label vc = k := by
          rw [← hp_vertex vc]
          have hnat := coherentRealizationObjectsIso.{u}.hom.naturality_apply ιk c
          change vc = ιk.app (op ⦋0⦌) (coherentRealizationObjectsIso.{u}.hom.app _ c) at hnat
          rw [hnat]
          have hcond := pullback_app_eq (f := p) (g := vk)
            (coherentRealizationObjectsIso.{u}.hom.app (correspondenceFiber p k) c)
          change p.app (op ⦋0⦌) (ιk.app (op ⦋0⦌) _) = vk.app (op ⦋0⦌) _ at hcond
          rw [hcond]; rfl
        fin_cases k
        · simpa [targetObj, hvc] using (hlabel_zero_iff vc).1 hlv
        · simpa [targetObj, hvc] using (hlabel_one_iff vc).1 hlv
      obtain ⟨ea⟩ := hIsoObj a
      obtain ⟨eb⟩ := hIsoObj b
      have hEndT : IsIso (toSimplicialGeometricHomotopyCategory.map
          (toUnit (targetObj ⟶[SSet.{u}] targetObj))) := by
        apply Localization.inverts toSimplicialGeometricHomotopyCategory
          simplicialGeometricWeakEquivalences
        fin_cases k
        · exact hEndY
        · exact hEndX
      have hF_ab : IsIso (toSimplicialGeometricHomotopyCategory.map
          (F.map ((coherentRealization.map ιk).obj a) ((coherentRealization.map ιk).obj b))) :=
        hFF _ _
      let isoH : toSimplicialGeometricHomotopyCategory.obj (a ⟶[SSet.{u}] b) ≅
          toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{u}) :=
        toSimplicialGeometricHomotopyCategory.mapIso (asIso ((coherentRealization.map ιk).map a b)) ≪≫
          asIso (toSimplicialGeometricHomotopyCategory.map
            (F.map ((coherentRealization.map ιk).obj a) ((coherentRealization.map ιk).obj b))) ≪≫
          enrichedHomIso_of_componentIso ea eb ≪≫
          asIso (toSimplicialGeometricHomotopyCategory.map (toUnit (targetObj ⟶[SSet.{u}] targetObj)))
      -- Since `toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet)` is terminal in `H`,
      -- `toSimplicialGeometricHomotopyCategory.map (toUnit (a ⟶ b))` equals `isoH.hom`, hence is iso!
      have hTerm : IsTerminal (toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{u})) :=
        IsTerminal.ofIso isTerminalSimplicialGeometricUnit
          (Functor.Monoidal.εIso toSimplicialGeometricHomotopyCategory.{u})
      have hSrc_iso : IsIso (toSimplicialGeometricHomotopyCategory.map (toUnit (a ⟶[SSet.{u}] b))) := by
        have heq : toSimplicialGeometricHomotopyCategory.map (toUnit (a ⟶[SSet.{u}] b)) = isoH.hom :=
          hTerm.hom_ext _ _
        rw [heq]; infer_instance
      have hcomp_unit : (coherentRealization.map fk).map a b ≫ toUnit _ = toUnit (a ⟶[SSet.{u}] b) :=
        toUnit_unique _ _
      have hcomp_iso : IsIso (toSimplicialGeometricHomotopyCategory.map ((coherentRealization.map fk).map a b) ≫
          toSimplicialGeometricHomotopyCategory.map (toUnit _)) := by
        rw [← toSimplicialGeometricHomotopyCategory.map_comp, hcomp_unit]; exact hSrc_iso
      exact IsIso.of_isIso_comp_right _ (toSimplicialGeometricHomotopyCategory.map (toUnit _))
    refine ⟨hff_fk, ?_⟩
    rw [SimplicialMap.isEssentiallySurjective_iff_geometric]
    constructor
    intro y
    obtain ⟨a, _⟩ := hnonempty
    let e0 := coherentRealizationStdSimplexIso.{u}.app ⦋0⦌
    let _ : Subsingleton (cosimplicialThickening.{u}.obj ⦋0⦌) := subsingleton_thickZero
    have hobj_eq : (coherentRealization.map fk).obj a = show coherentRealization.obj (Δ[0] : SSet.{u}) from y := by
      have h1 : e0.hom.obj ((coherentRealization.map fk).obj a) = e0.hom.obj y := Subsingleton.elim _ _
      have h2 := congrArg e0.inv.obj h1
      have ha' := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ _ ↦
        K.obj ((coherentRealization.map fk).obj a)) e0.hom_inv_id
      have hy' := congrArg (fun K : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ _ ↦ K.obj y) e0.hom_inv_id
      exact ha'.symm.trans (h2.trans hy')
    exact ⟨ForgetEnrichment.of _ (show simplicialGeometricHomotopyEnrichment _ from a),
      ⟨eqToIso (congrArg (ForgetEnrichment.of _) hobj_eq)⟩⟩
  -- Step 4: collapse fiber 0 then fiber 1 via `collapse_fiber_pushout`.
  obtain ⟨S₁, hfin₁, q₁, p₁, hqp₁, hq₁_we, ⟨e₀₁⟩, hfib₁⟩ := collapse_fiber_pushout p 0 (hfib_we 0)
  obtain ⟨iso_fib1⟩ := hfib₁ 1 (by decide)
  have hfib₁_we : SimplicialMap.IsCategoricalEquivalence
      (stdSimplex.isTerminalObj₀.from (correspondenceFiber p₁ 1)) := by
    have hcomp : iso_fib1.hom ≫ stdSimplex.isTerminalObj₀.from (correspondenceFiber p₁ 1) =
        stdSimplex.isTerminalObj₀.from (correspondenceFiber p 1) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hiso_we : SimplicialMap.IsCategoricalEquivalence iso_fib1.hom :=
      SimplicialMap.IsCategoricalEquivalence.of_isIso _
    exact SimplicialMap.IsCategoricalEquivalence.of_precomp hiso_we (hcomp.symm ▸ hfib_we 1)
  obtain ⟨S₂, hfin₂, q₂, p₂, hqp₂, hq₂_we, ⟨e₁₂⟩, hfib₂⟩ := collapse_fiber_pushout p₁ 1 hfib₁_we
  obtain ⟨iso_fib0⟩ := hfib₂ 0 (by decide)
  let e₀₂ : (Δ[0] : SSet.{u}) ≅ correspondenceFiber p₂ 0 := e₀₁ ≪≫ iso_fib0
  -- Step 5: `H' := Hom_{C[S₂]}(source, target)` is finite by `finite_hom_of_twoVertexOverInterval`.
  let H' : SSet.{u} := twoVertexSource p₂ e₀₂ ⟶[SSet.{u}] twoVertexTarget p₂ e₁₂
  have hfinH' : H'.Finite := finite_hom_of_twoVertexOverInterval p₂ e₀₂ e₁₂
  -- Step 6: compare `H'` with `Y ⟶ X` via `q := q₁ ≫ q₂` and `F`.
  let q : S ⟶ S₂ := q₁ ≫ q₂
  have hqp : q ≫ p₂ = p := by rw [Category.assoc, hqp₂, hqp₁]
  have hq_we : SimplicialMap.IsCategoricalEquivalence q :=
    SimplicialMap.IsCategoricalEquivalence.comp hq₁_we hq₂_we
  have hCq_ff : SimplicialFunctor.IsFullyFaithful (coherentRealization.map q) :=
    ((SimplicialMap.isGeometricEquivalence_iff q).1 hq_we).1
  obtain ⟨z₀, ⟨ez₀⟩⟩ := hES.mem_essImage (of.{u} Y)
  obtain ⟨z₁, ⟨ez₁⟩⟩ := hES.mem_essImage (of.{u} X)
  have hz₀_over : ((overInterval p₂).obj ((coherentRealization.map q).obj z₀)).down = 0 := by
    have h1 := congrArg (fun G : coherentRealization.obj S ⟶ intervalCat.{u} ↦ (G.obj z₀).down)
      (overInterval_comp q p₂)
    rw [hqp] at h1
    change ((coherentRealization.map q ≫ overInterval p₂).obj z₀).down = 0
    rw [h1, overInterval_obj_eq_eval p z₀, hp_vertex]
    have hv_obj : vObj (coherentRealizationObjectsIso.{u}.hom.app S z₀) = z₀ :=
      ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.hom_inv_id_app S) z₀
    exact (hlabel_zero_iff _).2 ⟨eqToIso (by rw [hv_obj]; rfl) ≪≫ ez₀⟩
  have hz₁_over : ((overInterval p₂).obj ((coherentRealization.map q).obj z₁)).down = 1 := by
    have h1 := congrArg (fun G : coherentRealization.obj S ⟶ intervalCat.{u} ↦ (G.obj z₁).down)
      (overInterval_comp q p₂)
    rw [hqp] at h1
    change ((coherentRealization.map q ≫ overInterval p₂).obj z₁).down = 1
    rw [h1, overInterval_obj_eq_eval p z₁, hp_vertex]
    have hv_obj : vObj (coherentRealizationObjectsIso.{u}.hom.app S z₁) = z₁ :=
      ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.hom_inv_id_app S) z₁
    exact (hlabel_one_iff _).2 ⟨eqToIso (by rw [hv_obj]; rfl) ≪≫ ez₁⟩
  have hqz₀ : (coherentRealization.map q).obj z₀ = twoVertexSource p₂ e₀₂ :=
    eq_twoVertexSource_of_over_zero p₂ e₀₂ hz₀_over
  have hqz₁ : (coherentRealization.map q).obj z₁ = twoVertexTarget p₂ e₁₂ :=
    eq_twoVertexTarget_of_over_one p₂ e₁₂ hz₁_over
  have hIso_q : IsIso (toSimplicialGeometricHomotopyCategory.map
      ((coherentRealization.map q).map z₀ z₁)) := hCq_ff z₀ z₁
  have hIso_F : IsIso (toSimplicialGeometricHomotopyCategory.map (F.map z₀ z₁)) := hFF z₀ z₁
  let iso_H'_YX : toSimplicialGeometricHomotopyCategory.obj H' ≅
      toSimplicialGeometricHomotopyCategory.obj (Y ⟶[SSet.{u}] X) :=
    eqToIso (by dsimp only [H']; rw [← hqz₀, ← hqz₁]) ≪≫
      (asIso (toSimplicialGeometricHomotopyCategory.map ((coherentRealization.map q).map z₀ z₁))).symm ≪≫
      asIso (toSimplicialGeometricHomotopyCategory.map (F.map z₀ z₁)) ≪≫
      enrichedHomIso_of_componentIso ez₀ ez₁
  exact ⟨H', hfinH', homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory iso_H'_YX⟩

end ConverseDirection

/-! ## Section 4: Public HTT Example 1.2.14.3 API -/

section PublicAPI

/-! ### Part 4a: Simplicial category characterization -/

/-- For every finite simplicial set `K`, the directed suspension `directedSuspension K` is finite
and its coherent realization admits a Bergner / Dwyer–Kan weak equivalence to `walkingArrow K`. -/
theorem exists_directedSuspension_geometricEquivalence (K : SSet.{u}) [K.Finite] :
    ∃ Φ : coherentRealization.obj (directedSuspension K) ⟶ walkingArrow.{u} K,
      SimplicialFunctor.IsGeometricEquivalence Φ :=
  ⟨directedSuspensionToWalkingArrow K, directedSuspensionToWalkingArrow_isGeometricEquivalence K⟩

/-- **Direction 1 (locally Kan simplicial categories)**: if `D` is a locally Kan two-object
simplicial category with contractible endomorphisms and initial `X ⟶ Y`, and `|Y ⟶ X|` is homotopy
equivalent to `|K|` for a finite simplicial set `K`, then `directedSuspension K` presents `D` via
a direct Bergner / Dwyer–Kan weak equivalence `C[directedSuspension K] ⟶ D`. -/
theorem exists_finite_presentation_of_homotopyEquiv_locallyKan
    {D : SmallSimplicialCategory.{u}} [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    (Y X : D)
    (htwo : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y))
    {K : SSet.{u}} [K.Finite]
    (he : Nonempty (ContinuousMap.HomotopyEquiv |K| |Y ⟶[SSet.{u}] X|)) :
    ∃ Φ : coherentRealization.obj (directedSuspension K) ⟶ D,
      SimplicialFunctor.IsGeometricEquivalence Φ := by
  obtain ⟨e⟩ := he
  obtain ⟨q, hq, _⟩ := exists_originalKan_weakEquivalence_of_realization e
  let descF : walkingArrow.{u} K ⟶ D := WalkingArrow.desc.{u} K Y X q
  have hdesc_ge : SimplicialFunctor.IsGeometricEquivalence descF := by
    apply (SimplicialFunctor.isGeometricEquivalence_iff descF).2
    refine ⟨?_, ⟨fun z ↦ ?_⟩⟩
    · exact (TwoObjectNormalization.fullyFaithful_iff.{u} Y X hBack hEndY hEndX q).2
        (simplicialGeometricWeakEquivalences.Q_inverts _ hq)
    · rcases htwo z with hY | hX
      · obtain ⟨eY⟩ := hY
        exact ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} .source, ⟨eY.symm⟩⟩
      · obtain ⟨eX⟩ := hX
        exact ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} .target, ⟨eX.symm⟩⟩
  refine ⟨directedSuspensionToWalkingArrow K ≫ descF, ?_⟩
  rw [← JoyalBergner.bergnerWeakEquivalences_iff]
  exact MorphismProperty.comp_mem _ _ _
    ((JoyalBergner.bergnerWeakEquivalences_iff _).2
      (directedSuspensionToWalkingArrow_isGeometricEquivalence K))
    ((JoyalBergner.bergnerWeakEquivalences_iff _).2 hdesc_ge)

/-- **Direction 2 (arbitrary simplicial categories)**: if a two-object simplicial category `D`
(not assumed locally Kan) receives a Bergner / Dwyer–Kan weak equivalence from `C[S]` for some
finite simplicial set `S`, then `|Y ⟶ X|` is homotopy equivalent to the realization of a finite
simplicial set. -/
theorem exists_finite_realization_homotopyEquiv_of_finite_presentation
    {D : Type*} [EnrichedCategory SSet.{u} D] (Y X : D)
    (htwo : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y))
    {S : SSet.{u}} [S.Finite]
    (F : EnrichedFunctor SSet.{u} (coherentRealization.obj S) D)
    (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    ∃ K : SSet.{u}, K.Finite ∧
      Nonempty (ContinuousMap.HomotopyEquiv |K| |Y ⟶[SSet.{u}] X|) :=
  exists_finite_homotopyEquiv_of_finite_presentation Y X htwo hEndY hEndX hBack F hF

/-- **Direction 2 (finite CW formulation, arbitrary simplicial categories)**: if a two-object
simplicial category `D` receives a Bergner / Dwyer–Kan weak equivalence from `C[S]` for some
finite simplicial set `S`, then `|Y ⟶ X|` is homotopy equivalent to a finite CW complex. -/
theorem exists_finiteCW_homotopyEquiv_of_finite_presentation
    {D : Type*} [EnrichedCategory SSet.{u} D] (Y X : D)
    (htwo : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y))
    {S : SSet.{u}} [S.Finite]
    (F : EnrichedFunctor SSet.{u} (coherentRealization.obj S) D)
    (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    ∃ T : TopCat.{u}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
      Nonempty (ContinuousMap.HomotopyEquiv T |Y ⟶[SSet.{u}] X|) :=
  (FiniteCWSimplicialModels.homotopyEquiv_finite_realization_iff_finite_cwComplex
    |Y ⟶[SSet.{u}] X|).1
    (exists_finite_realization_homotopyEquiv_of_finite_presentation
      Y X htwo hEndY hEndX hBack F hF)

/-- **HTT Example 1.2.14.3 (locally Kan simplicial category, finite simplicial set formulation)**:
a locally Kan two-object simplicial category `D` (with contractible endomorphisms and initial
`X ⟶ Y`) is finitely presented if and only if `|Y ⟶ X|` is homotopy equivalent to `|K|` for some
finite simplicial set `K`. -/
theorem isFinitelyPresented_twoObject_iff_finite_realization_of_locallyKan
    {D : SmallSimplicialCategory.{u}} [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    (Y X : D)
    (htwo : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y)) :
    (∃ (S : SSet.{u}), S.Finite ∧
        ∃ F : coherentRealization.obj S ⟶ D, SimplicialFunctor.IsGeometricEquivalence F) ↔
      (∃ (K : SSet.{u}), K.Finite ∧
        Nonempty (ContinuousMap.HomotopyEquiv |K| |Y ⟶[SSet.{u}] X|)) := by
  constructor
  · rintro ⟨S, hS, F, hF⟩
    exact exists_finite_realization_homotopyEquiv_of_finite_presentation
      Y X htwo hEndY hEndX hBack F hF
  · rintro ⟨K, hK, he⟩
    exact ⟨directedSuspension K, directedSuspension_finite K,
      exists_finite_presentation_of_homotopyEquiv_locallyKan Y X htwo hEndY hEndX hBack he⟩

/-- **HTT Example 1.2.14.3 (locally Kan simplicial category, finite CW complex formulation)**:
a locally Kan two-object simplicial category `D` is finitely presented if and only if `|Y ⟶ X|`
is homotopy equivalent to a finite CW complex. -/
theorem isFinitelyPresented_twoObject_iff_finiteCW_of_locallyKan
    {D : SmallSimplicialCategory.{u}} [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    (Y X : D)
    (htwo : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y)) :
    (∃ (S : SSet.{u}), S.Finite ∧
        ∃ F : coherentRealization.obj S ⟶ D, SimplicialFunctor.IsGeometricEquivalence F) ↔
      (∃ (T : TopCat.{u}), (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T |Y ⟶[SSet.{u}] X|)) :=
  (isFinitelyPresented_twoObject_iff_finite_realization_of_locallyKan
      Y X htwo hEndY hEndX hBack).trans
    (FiniteCWSimplicialModels.homotopyEquiv_finite_realization_iff_finite_cwComplex
      |Y ⟶[SSet.{u}] X|)

/-- **HTT Example 1.2.14.3 (coherent nerve of a locally Kan simplicial category)**:
`N_Δ(D)` receives a Joyal categorical equivalence from a finite simplicial set `S` if and only if
`|Y ⟶ X|` is homotopy equivalent to a finite CW complex. -/
theorem isFinitelyPresented_simplicialNerve_twoObject_iff_finiteCW_of_locallyKan
    {D : SmallSimplicialCategory.{u}} [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    (Y X : D)
    (htwo : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y)) :
    (∃ (S : SSet.{u}), S.Finite ∧
        ∃ f : S ⟶ simplicialNerveFunctor.obj D, SimplicialMap.IsCategoricalEquivalence f) ↔
      (∃ (T : TopCat.{u}), (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T |Y ⟶[SSet.{u}] X|)) := by
  have hadj : (∃ (S : SSet.{u}), S.Finite ∧
        ∃ f : S ⟶ simplicialNerveFunctor.obj D, SimplicialMap.IsCategoricalEquivalence f) ↔
      (∃ (S : SSet.{u}), S.Finite ∧
        ∃ F : coherentRealization.obj S ⟶ D, SimplicialFunctor.IsGeometricEquivalence F) := by
    constructor
    · rintro ⟨S, hS, f, hf⟩
      refine ⟨S, hS, (coherentRealizationAdjunction.homEquiv S D).symm f, ?_⟩
      exact (SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct f).1 hf
    · rintro ⟨S, hS, F, hF⟩
      refine ⟨S, hS, coherentRealizationAdjunction.homEquiv S D F, ?_⟩
      apply (SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct _).2
      simpa only [Equiv.symm_apply_apply] using hF
  exact hadj.trans
    (isFinitelyPresented_twoObject_iff_finiteCW_of_locallyKan Y X htwo hEndY hEndX hBack)

/-! ### Part 4b: Quasicategory (∞-category) characterization & determination -/

private theorem simplicialGeometricWeakEquivalences_of_isIso_localized {A B : SSet.{u}}
    (f : A ⟶ B) (hf : IsIso (toSimplicialGeometricHomotopyCategory.map f)) :
    simplicialGeometricWeakEquivalences f := by
  let L₂ := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  let E := Localization.uniq toSimplicialGeometricHomotopyCategory.{u}
    L₂ simplicialGeometricWeakEquivalences.{u}
  have hnat : toSimplicialGeometricHomotopyCategory.{u} ⋙ E.functor ≅ L₂ :=
    Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory.{u}
      L₂ simplicialGeometricWeakEquivalences.{u}
  have h1 : IsIso ((toSimplicialGeometricHomotopyCategory.{u} ⋙ E.functor).map f) :=
    Functor.map_isIso E.functor (toSimplicialGeometricHomotopyCategory.map f)
  have h2 : L₂.map f =
      hnat.inv.app A ≫ (toSimplicialGeometricHomotopyCategory.{u} ⋙ E.functor).map f ≫
        hnat.hom.app B := by
    rw [hnat.hom.naturality f, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have h3 : IsIso (L₂.map f) := by
    rw [h2]; infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 h3

private def isInitial_of_isEmpty_zero {X : SSet.{u}} (h0 : IsEmpty (X _⦋0⦌)) :
    IsInitial X := by
  have hd : ∀ d : SimplexCategoryᵒᵖ, IsEmpty (X.obj d) := fun d ↦
    ⟨fun s ↦ h0.false (X.map (SimplexCategory.const ⦋0⦌ d.unop 0).op s)⟩
  refine IsInitial.ofUniqueHom (fun Y ↦
    { app := fun d ↦ TypeCat.ofHom fun x ↦ (hd d).elim x
      naturality := fun _ _ _ ↦ by ext x; exact (hd _).elim x }) (fun _ _ ↦ by
    ext d x; exact (hd d).elim x)

private theorem isEmpty_zero_of_homotopyEquiv_empty {A B : SSet.{u}}
    (hA : IsEmpty (A _⦋0⦌)) (e : ContinuousMap.HomotopyEquiv |A| |B|) :
    IsEmpty (B _⦋0⦌) := by
  have : PreservesColimits (toTop.{u}) := sSetTopAdj.leftAdjoint_preservesColimits
  have hInitA : IsInitial A := isInitial_of_isEmpty_zero hA
  have hInitTop : IsInitial |A| := IsInitial.isInitialObj toTop.{u} _ hInitA
  refine ⟨fun b ↦ ?_⟩
  let ptA : |A| := e.invFun (realizedVertex b)
  exact PEmpty.elim ((hInitTop.to (TopCat.of PEmpty.{u + 1})) ptA)

/-- Given a cospan of Joyal categorical equivalences `S ⟶ Z ⟵ C` with `C` a quasicategory,
there exists a direct Joyal categorical equivalence `S ⟶ C`. -/
private theorem exists_direct_categoricalEquivalence_of_cospan
    {S C Z : SSet.{u}} [C.Quasicategory]
    (f₁ : S ⟶ Z) (hf₁ : SimplicialMap.IsCategoricalEquivalence f₁)
    (f₂ : C ⟶ Z) (hf₂ : SimplicialMap.IsCategoricalEquivalence f₂) :
    ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f := by
  let M := joyalModelCategory.{u}
  let tcof := @trivialCofibrations SSet.{u} _
    (@ModelCategory.categoryWithCofibrations SSet.{u} _ M)
    (@ModelCategory.categoryWithWeakEquivalences SSet.{u} _ M)
  let fib := @fibrations SSet.{u} _ (@ModelCategory.categoryWithFibrations SSet.{u} _ M)
  let fac := @MorphismProperty.factorizationData SSet.{u} _ tcof fib
    (@ModelCategory.cm5a SSet.{u} _ M) C Z f₂
  have hmono_i : Mono fac.i := by
    have hmem : (@cofibrations SSet.{u} _ (@ModelCategory.categoryWithCofibrations SSet.{u} _ M)) fac.i :=
      fac.hi.1
    rw [joyalModelCategory_classes.{u}.1] at hmem
    exact hmem
  have hi_cat : SimplicialMap.IsCategoricalEquivalence fac.i :=
    (joyalModelCategory_weakEquivalences_iff fac.i).1 fac.hi.2
  have hp_cat : SimplicialMap.IsCategoricalEquivalence fac.p :=
    SimplicialMap.IsCategoricalEquivalence.of_precomp hi_cat (fac.fac.symm ▸ hf₂)
  obtain ⟨r, hr⟩ := SimplicialMap.IsCategoricalEquivalence.exists_retraction hi_cat
  have hr_cat : SimplicialMap.IsCategoricalEquivalence r :=
    SimplicialMap.IsCategoricalEquivalence.of_precomp hi_cat
      (hr.symm ▸ SimplicialMap.IsCategoricalEquivalence.id C)
  have hcof_S : @Cofibration SSet.{u} _ _ _ (initial.to S)
      (@ModelCategory.categoryWithCofibrations SSet.{u} _ M) :=
    @Cofibration.mk SSet.{u} _ _ _ (initial.to S)
      (@ModelCategory.categoryWithCofibrations SSet.{u} _ M)
      (by rw [joyalModelCategory_classes.{u}.1]; exact monomorphisms.infer_property _)
  have hfib_p : @Fibration SSet.{u} _ _ _ fac.p
      (@ModelCategory.categoryWithFibrations SSet.{u} _ M) :=
    @Fibration.mk SSet.{u} _ _ _ fac.p (@ModelCategory.categoryWithFibrations SSet.{u} _ M) fac.hp
  have hwe_p : @WeakEquivalence SSet.{u} _ _ _ fac.p
      (@ModelCategory.categoryWithWeakEquivalences SSet.{u} _ M) :=
    @WeakEquivalence.mk SSet.{u} _ _ _ fac.p
      (@ModelCategory.categoryWithWeakEquivalences SSet.{u} _ M)
      ((joyalModelCategory_weakEquivalences_iff fac.p).2 hp_cat)
  have hlp : HasLiftingProperty (initial.to S) fac.p :=
    @ModelCategory.cm4b SSet.{u} _ M _ _ _ _ (initial.to S) fac.p hcof_S hfib_p hwe_p
  let sq : CommSq (initial.to fac.Z) (initial.to S) fac.p f₁ :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨lift⟩ := (hlp.sq_hasLift sq).exists_lift
  have hg_cat : SimplicialMap.IsCategoricalEquivalence lift.l :=
    SimplicialMap.IsCategoricalEquivalence.of_postcomp hp_cat (lift.fac_right.symm ▸ hf₁)
  exact ⟨lift.l ≫ r, hg_cat.comp hr_cat⟩

/-- Transfer the two-object hypotheses on a quasicategory `C` (expressed via `C.HomotopyCategory`
and `rightMappingSpace`) to its coherent realization `C[C]`. -/
private theorem quasicategory_twoObject_coherent_properties
    {C : SSet.{u}} [C.Quasicategory] (y x : C _⦋0⦌)
    (htwo : ∀ z : C _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk y) ∨
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk x))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)))
    (hBack : IsEmpty ((rightMappingSpace x y) _⦋0⦌)) :
    let Y : coherentRealization.obj C := coherentRealizationObjectsIso.{u}.inv.app C y
    let X : coherentRealization.obj C := coherentRealizationObjectsIso.{u}.inv.app C x
    (∀ z : coherentRealization.obj C,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X)) ∧
    simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)) ∧
    simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)) ∧
    Nonempty (IsInitial (X ⟶[SSet.{u}] Y)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv |rightMappingSpace y x| |Y ⟶[SSet.{u}] X|) := by
  intro Y X
  have htwo_C : ∀ z : coherentRealization.obj C,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X) := by
    intro z
    let v : C _⦋0⦌ := coherentRealizationObjectsIso.{u}.hom.app C z
    have hv : coherentRealizationObjectsIso.{u}.inv.app C v = z :=
      ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.hom_inv_id_app C) z
    let E := Cat.equivOfIso (coherentRealizationComponentsIso.{u}.app C)
    have hEq_z : E.functor.obj (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z) =
        SSet.HomotopyCategory.mk v := by
      rw [← hv]; exact coherentRealizationComponentsIso_vertex v
    have hEq_Y : E.functor.obj (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) =
        SSet.HomotopyCategory.mk y := coherentRealizationComponentsIso_vertex y
    have hEq_X : E.functor.obj (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X) =
        SSet.HomotopyCategory.mk x := coherentRealizationComponentsIso_vertex x
    rcases htwo v with hY | hX
    · left
      obtain ⟨eY⟩ := hY
      exact ⟨E.fullyFaithfulFunctor.preimageIso (eqToIso hEq_z ≪≫ eY ≪≫ eqToIso hEq_Y.symm)⟩
    · right
      obtain ⟨eX⟩ := hX
      exact ⟨E.fullyFaithfulFunctor.preimageIso (eqToIso hEq_z ≪≫ eX ≪≫ eqToIso hEq_X.symm)⟩
  let objOf (a : C _⦋0⦌) : coherentRealization.obj C :=
    coherentRealizationObjectsIso.{u}.inv.app C a
  have hMap_iso : ∀ (a b : C _⦋0⦌),
      toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace a b) ≅
        toSimplicialGeometricHomotopyCategory.obj (objOf a ⟶[SSet.{u}] objOf b) := fun a b ↦
    rightMappingSpaceIsoHomotopyMappingSpace a b ≪≫ eqToIso (homotopyMappingSpace_eq C a b)
  have hTerm : IsTerminal (toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{u})) :=
    IsTerminal.ofIso isTerminalSimplicialGeometricUnit
      (Functor.Monoidal.εIso toSimplicialGeometricHomotopyCategory.{u})
  have hContract : ∀ (a : C _⦋0⦌),
      simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace a a)) →
      simplicialGeometricWeakEquivalences (toUnit (objOf a ⟶[SSet.{u}] objOf a)) := by
    intro a ha
    have ha_iso : IsIso (toSimplicialGeometricHomotopyCategory.map
        (toUnit (rightMappingSpace a a))) :=
      Localization.inverts toSimplicialGeometricHomotopyCategory
        simplicialGeometricWeakEquivalences _ ha
    let e := (hMap_iso a a).symm ≪≫ asIso (toSimplicialGeometricHomotopyCategory.map
      (toUnit (rightMappingSpace a a)))
    have heq : toSimplicialGeometricHomotopyCategory.map
        (toUnit (objOf a ⟶[SSet.{u}] objOf a)) = e.hom :=
      hTerm.hom_ext _ _
    have hiso : IsIso (toSimplicialGeometricHomotopyCategory.map
        (toUnit (objOf a ⟶[SSet.{u}] objOf a))) := by
      rw [heq]; exact e.isIso_hom
    exact simplicialGeometricWeakEquivalences_of_isIso_localized _ hiso
  have hBack_C : Nonempty (IsInitial (X ⟶[SSet.{u}] Y)) := by
    obtain ⟨e⟩ := homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory (hMap_iso x y)
    exact ⟨isInitial_of_isEmpty_zero (isEmpty_zero_of_homotopyEquiv_empty hBack e)⟩
  exact ⟨htwo_C, hContract y hEndY, hContract x hEndX, hBack_C,
    homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory (hMap_iso y x)⟩

/-- Transfer the two-object hypotheses on `C[C]` across `cgEnrichmentAdjunction.unit.app (C[C])`
to the locally Kan replacement `D := bergnerKanReplacement.obj (C[C])`. -/
private theorem locallyKanReplacement_twoObject_properties
    {C : SmallSimplicialCategory.{u}} (Y X : C)
    (htwo : ∀ z : C,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y) ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (Y ⟶[SSet.{u}] Y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (X ⟶[SSet.{u}] X)))
    (hBack : IsInitial (X ⟶[SSet.{u}] Y)) :
    let D := JoyalBergner.bergnerKanReplacement.obj C
    let η := cgEnrichmentAdjunction.unit.app C
    let Y' : D := η.obj Y
    let X' : D := η.obj X
    (∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y') ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X')) ∧
    simplicialGeometricWeakEquivalences (toUnit (Y' ⟶[SSet.{u}] Y')) ∧
    simplicialGeometricWeakEquivalences (toUnit (X' ⟶[SSet.{u}] X')) ∧
    Nonempty (IsInitial (X' ⟶[SSet.{u}] Y')) ∧
    Nonempty (ContinuousMap.HomotopyEquiv |Y ⟶[SSet.{u}] X| |Y' ⟶[SSet.{u}] X'|) := by
  intro D η Y' X'
  have hη : JoyalBergner.bergnerWeakEquivalences η :=
    JoyalBergner.bergnerKanReplacement_unit_weakEquivalence C
  have htwo_D : ∀ z : D,
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} Y') ∨
      Nonempty (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z ≅
        LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} X') := by
    intro z
    obtain ⟨w, ⟨ew⟩⟩ := hη.2.mem_essImage
      (LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} z)
    rcases htwo w with hY | hX
    · left
      obtain ⟨eY⟩ := hY
      exact ⟨ew.symm ≪≫ (LeanFormalizations.Quasicategories.SimplicialComponents.componentFunctor η).mapIso eY⟩
    · right
      obtain ⟨eX⟩ := hX
      exact ⟨ew.symm ≪≫ (LeanFormalizations.Quasicategories.SimplicialComponents.componentFunctor η).mapIso eX⟩
  have hHomIso : ∀ a b : C,
      toSimplicialGeometricHomotopyCategory.obj (a ⟶[SSet.{u}] b) ≅
        toSimplicialGeometricHomotopyCategory.obj (η.obj a ⟶[SSet.{u}] η.obj b) := fun a b ↦
    @asIso _ _ _ _ (toSimplicialGeometricHomotopyCategory.map (η.map a b))
      (Localization.inverts toSimplicialGeometricHomotopyCategory
        simplicialGeometricWeakEquivalences _ (hη.1 a b))
  have hTerm : IsTerminal (toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{u})) :=
    IsTerminal.ofIso isTerminalSimplicialGeometricUnit
      (Functor.Monoidal.εIso toSimplicialGeometricHomotopyCategory.{u})
  have hContract : ∀ a : C,
      simplicialGeometricWeakEquivalences (toUnit (a ⟶[SSet.{u}] a)) →
      simplicialGeometricWeakEquivalences (toUnit (η.obj a ⟶[SSet.{u}] η.obj a)) := by
    intro a ha
    have ha_iso : IsIso (toSimplicialGeometricHomotopyCategory.map (toUnit (a ⟶[SSet.{u}] a))) :=
      Localization.inverts toSimplicialGeometricHomotopyCategory
        simplicialGeometricWeakEquivalences _ ha
    let e := (hHomIso a a).symm ≪≫
      asIso (toSimplicialGeometricHomotopyCategory.map (toUnit (a ⟶[SSet.{u}] a)))
    have heq : toSimplicialGeometricHomotopyCategory.map (toUnit (η.obj a ⟶[SSet.{u}] η.obj a)) =
        e.hom := hTerm.hom_ext _ _
    have hiso : IsIso (toSimplicialGeometricHomotopyCategory.map
        (toUnit (η.obj a ⟶[SSet.{u}] η.obj a))) := by
      rw [heq]; exact e.isIso_hom
    exact simplicialGeometricWeakEquivalences_of_isIso_localized _ hiso
  have hBack_D : Nonempty (IsInitial (X' ⟶[SSet.{u}] Y')) := by
    obtain ⟨e⟩ := homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory (hHomIso X Y)
    exact ⟨isInitial_of_isEmpty_zero
      (isEmpty_zero_of_homotopyEquiv_empty (isEmpty_of_isInitial_sset hBack (op ⦋0⦌)) e)⟩
  exact ⟨htwo_D, hContract Y hEndY, hContract X hEndX, hBack_D,
    homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory (hHomIso Y X)⟩

/-- **HTT Example 1.2.14.3 (quasicategory / ∞-category, finite simplicial set formulation)**:
let `C` be an ∞-category (quasicategory) with two objects `y, x` (every vertex is equivalent in
`hC` to `y` or `x`), contractible endomorphism spaces `Hom^R_C(y, y)` and `Hom^R_C(x, x)`, and
empty backward morphism space `Hom^R_C(x, y)`. Then `C` is finitely presented (receives a Joyal
categorical equivalence from a finite simplicial set `S`) if and only if `|Hom^R_C(y, x)|` is
homotopy equivalent to `|K|` for some finite simplicial set `K`. -/
theorem isFinitelyPresented_quasicategory_twoObject_iff_finite_realization
    {C : SSet.{u}} [C.Quasicategory] (y x : C _⦋0⦌)
    (htwo : ∀ z : C _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk y) ∨
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk x))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)))
    (hBack : IsEmpty ((rightMappingSpace x y) _⦋0⦌)) :
    (∃ (S : SSet.{u}), S.Finite ∧ ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f) ↔
      (∃ (K : SSet.{u}), K.Finite ∧
        Nonempty (ContinuousMap.HomotopyEquiv |K| |rightMappingSpace y x|)) := by
  obtain ⟨htwo_C, hEndY_C, hEndX_C, ⟨hBack_C⟩, ⟨eRC⟩⟩ :=
    quasicategory_twoObject_coherent_properties y x htwo hEndY hEndX hBack
  let Y : coherentRealization.obj C := coherentRealizationObjectsIso.{u}.inv.app C y
  let X : coherentRealization.obj C := coherentRealizationObjectsIso.{u}.inv.app C x
  constructor
  · rintro ⟨S, hS, f, hf⟩
    have hCf : SimplicialFunctor.IsGeometricEquivalence (coherentRealization.map f) := hf
    obtain ⟨K, hK, ⟨eKC⟩⟩ :=
      exists_finite_realization_homotopyEquiv_of_finite_presentation
        Y X htwo_C hEndY_C hEndX_C hBack_C (coherentRealization.map f) hCf
    exact ⟨K, hK, ⟨eKC.trans eRC.symm⟩⟩
  · rintro ⟨K, hK, ⟨eK⟩⟩
    obtain ⟨htwo_D, hEndY_D, hEndX_D, ⟨hBack_D⟩, ⟨eCD⟩⟩ :=
      locallyKanReplacement_twoObject_properties Y X htwo_C hEndY_C hEndX_C hBack_C
    let D := JoyalBergner.bergnerKanReplacement.obj (coherentRealization.obj C)
    let η := cgEnrichmentAdjunction.unit.app (coherentRealization.obj C)
    obtain ⟨Φ, hΦ⟩ :=
      exists_finite_presentation_of_homotopyEquiv_locallyKan
        (D := D) (η.obj Y) (η.obj X) htwo_D hEndY_D hEndX_D hBack_D
        (K := K) ⟨(eK.trans eRC).trans eCD⟩
    let f₁ : directedSuspension K ⟶ simplicialNerveFunctor.obj D :=
      coherentRealizationAdjunction.homEquiv (directedSuspension K) D Φ
    have hf₁ : SimplicialMap.IsCategoricalEquivalence f₁ := by
      apply (SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct f₁).2
      simpa only [f₁, Equiv.symm_apply_apply] using hΦ
    let f₂ : C ⟶ simplicialNerveFunctor.obj D :=
      coherentRealizationAdjunction.unit.app C ≫ simplicialNerveFunctor.map η
    have hf₂ : SimplicialMap.IsCategoricalEquivalence f₂ :=
      (joyalModelCategory_weakEquivalences_iff f₂).1
        (JoyalBergner.derivedUnit_weakEquivalence_singularRealization C)
    obtain ⟨f, hf⟩ := exists_direct_categoricalEquivalence_of_cospan f₁ hf₁ f₂ hf₂
    exact ⟨directedSuspension K, directedSuspension_finite K, f, hf⟩

/-- **HTT Example 1.2.14.3 (quasicategory / ∞-category, finite CW complex formulation)**:
a two-object ∞-category `C` (with contractible endomorphisms and empty `Hom^R_C(x, y)`) is
finitely presented if and only if `|Hom^R_C(y, x)|` is homotopy equivalent to a finite CW complex. -/
theorem isFinitelyPresented_quasicategory_twoObject_iff_finiteCW
    {C : SSet.{u}} [C.Quasicategory] (y x : C _⦋0⦌)
    (htwo : ∀ z : C _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk y) ∨
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk x))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)))
    (hBack : IsEmpty ((rightMappingSpace x y) _⦋0⦌)) :
    (∃ (S : SSet.{u}), S.Finite ∧ ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f) ↔
      (∃ (T : TopCat.{u}), (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T |rightMappingSpace y x|)) :=
  (isFinitelyPresented_quasicategory_twoObject_iff_finite_realization
      y x htwo hEndY hEndX hBack).trans
    (FiniteCWSimplicialModels.homotopyEquiv_finite_realization_iff_finite_cwComplex
      |rightMappingSpace y x|)

/-- **HTT Example 1.2.14.3 (classical finite CW complex presentation)**:
if `|Hom^R_C(y, x)|` is homotopy equivalent to a Hausdorff space carrying a classical finite CW
complex structure, then the two-object ∞-category `C` is finitely presented. -/
theorem exists_finite_presentation_quasicategory_of_classicalCW
    {C : SSet.{u}} [C.Quasicategory] (y x : C _⦋0⦌)
    (htwo : ∀ z : C _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk y) ∨
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk x))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)))
    (hBack : IsEmpty ((rightMappingSpace x y) _⦋0⦌))
    {X₀ : Type u} [TopologicalSpace X₀] [T2Space X₀]
    [Topology.CWComplex (Set.univ : Set X₀)] [Topology.RelCWComplex.Finite (Set.univ : Set X₀)]
    (he : Nonempty (ContinuousMap.HomotopyEquiv (TopCat.of X₀) |rightMappingSpace y x|)) :
    ∃ (S : SSet.{u}), S.Finite ∧ ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨e⟩ := he
  obtain ⟨K, hK, ⟨eK⟩⟩ := FiniteCWSimplicialModels.exists_finite_simplicialModel_of_classicalCW X₀
  exact (isFinitelyPresented_quasicategory_twoObject_iff_finite_realization
    y x htwo hEndY hEndX hBack).2 ⟨K, hK, ⟨eK.trans e⟩⟩

private theorem kanComplex_unit : (𝟙_ SSet.{u}).KanComplex := by
  rw [KanComplex.iff]
  intro n i f _
  exact ⟨toUnit (Δ[n + 1] : SSet.{u}), fun _ _ ↦ toUnit_unique _ _⟩

private theorem kanComplex_initial : (⊥_ SSet.{u}).KanComplex := by
  rw [KanComplex.iff]
  intro n i f _
  let j : Fin (n + 2) := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    dsimp only [j]
    split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  exact False.elim ((isEmpty_of_isInitial_sset (initialIsInitial (C := SSet.{u})) (op ⦋0⦌)).false
    ((f j hji).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))

/-- **HTT Example 1.2.14.3 (determination of two-object ∞-categories by `Hom(Y, X)`)**:
any two quasicategories `C` and `C'` of the printed two-object shape whose surviving morphism
spaces have homotopy-equivalent realizations are linked by a direct Joyal categorical equivalence
`C ⟶ C'`. -/
theorem exists_categoricalEquivalence_quasicategory_twoObject_of_homotopyEquiv
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (y x : C _⦋0⦌) (y' x' : C' _⦋0⦌)
    (htwo : ∀ z : C _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk y) ∨
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk x))
    (hEndY : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)))
    (hEndX : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)))
    (hBack : IsEmpty ((rightMappingSpace x y) _⦋0⦌))
    (htwo' : ∀ z : C' _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk y') ∨
      Nonempty (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk x'))
    (hEndY' : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y' y')))
    (hEndX' : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x' x')))
    (hBack' : IsEmpty ((rightMappingSpace x' y') _⦋0⦌))
    (he : Nonempty (ContinuousMap.HomotopyEquiv |rightMappingSpace y x| |rightMappingSpace y' x'|)) :
    ∃ f : C ⟶ C', SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨e⟩ := he
  obtain ⟨htwo_C, hEndY_C, hEndX_C, ⟨hBack_C⟩, ⟨eRC⟩⟩ :=
    quasicategory_twoObject_coherent_properties y x htwo hEndY hEndX hBack
  obtain ⟨htwo_C', hEndY_C', hEndX_C', ⟨hBack_C'⟩, ⟨eRC'⟩⟩ :=
    quasicategory_twoObject_coherent_properties y' x' htwo' hEndY' hEndX' hBack'
  let Y : coherentRealization.obj C := coherentRealizationObjectsIso.{u}.inv.app C y
  let X : coherentRealization.obj C := coherentRealizationObjectsIso.{u}.inv.app C x
  let Y' : coherentRealization.obj C' := coherentRealizationObjectsIso.{u}.inv.app C' y'
  let X' : coherentRealization.obj C' := coherentRealizationObjectsIso.{u}.inv.app C' x'
  obtain ⟨htwo_D, hEndY_D, hEndX_D, ⟨hBack_D⟩, ⟨eCD⟩⟩ :=
    locallyKanReplacement_twoObject_properties Y X htwo_C hEndY_C hEndX_C hBack_C
  obtain ⟨htwo_D', hEndY_D', hEndX_D', ⟨hBack_D'⟩, ⟨eCD'⟩⟩ :=
    locallyKanReplacement_twoObject_properties Y' X' htwo_C' hEndY_C' hEndX_C' hBack_C'
  let D := JoyalBergner.bergnerKanReplacement.obj (coherentRealization.obj C)
  let D' := JoyalBergner.bergnerKanReplacement.obj (coherentRealization.obj C')
  let η := cgEnrichmentAdjunction.unit.app (coherentRealization.obj C)
  let η' := cgEnrichmentAdjunction.unit.app (coherentRealization.obj C')
  let K : SSet.{u} := η.obj Y ⟶[SSet.{u}] η.obj X
  -- Both `D` and `D'` receive Bergner equivalences from `walkingArrow K`, which is locally Kan.
  have hKan_W : ∀ a b : walkingArrow.{u} K, (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦ by
    cases a <;> cases b
    · exact kanComplex_unit
    · change (η.obj Y ⟶[SSet.{u}] η.obj X).KanComplex; infer_instance
    · exact kanComplex_initial
    · exact kanComplex_unit
  let W := walkingArrow.{u} K
  let descD : W ⟶ D := WalkingArrow.desc.{u} K (η.obj Y) (η.obj X) (𝟙 K)
  have hdescD : SimplicialFunctor.IsGeometricEquivalence descD := by
    apply (SimplicialFunctor.isGeometricEquivalence_iff descD).2
    refine ⟨?_, ⟨fun z ↦ ?_⟩⟩
    · exact (TwoObjectNormalization.fullyFaithful_iff.{u} (η.obj Y) (η.obj X)
        hBack_D hEndY_D hEndX_D (𝟙 K)).2 inferInstance
    · rcases htwo_D z with hY | hX
      · obtain ⟨eY⟩ := hY
        exact ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} .source, ⟨eY.symm⟩⟩
      · obtain ⟨eX⟩ := hX
        exact ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} .target, ⟨eX.symm⟩⟩
  obtain ⟨q, hq, _⟩ := exists_originalKan_weakEquivalence_of_realization
    (((eCD.symm.trans eRC.symm).trans e).trans (eRC'.trans eCD'))
  let descD' : W ⟶ D' := WalkingArrow.desc.{u} K (η'.obj Y') (η'.obj X') q
  have hdescD' : SimplicialFunctor.IsGeometricEquivalence descD' := by
    apply (SimplicialFunctor.isGeometricEquivalence_iff descD').2
    refine ⟨?_, ⟨fun z ↦ ?_⟩⟩
    · exact (TwoObjectNormalization.fullyFaithful_iff.{u} (η'.obj Y') (η'.obj X')
        hBack_D' hEndY_D' hEndX_D' q).2 (simplicialGeometricWeakEquivalences.Q_inverts _ hq)
    · rcases htwo_D' z with hY | hX
      · obtain ⟨eY⟩ := hY
        exact ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} .source, ⟨eY.symm⟩⟩
      · obtain ⟨eX⟩ := hX
        exact ⟨LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} .target, ⟨eX.symm⟩⟩
  -- Apply `simplicialNerveFunctor` to get a span of categorical equivalences between quasicategories.
  have hNW_cat : (simplicialNerveFunctor.obj W).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant W hKan_W
  have hNdescD : SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map descD) :=
    (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve descD).1 hdescD
  have hNdescD' : SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map descD') :=
    (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve descD').1 hdescD'
  let uC : C ⟶ simplicialNerveFunctor.obj D :=
    coherentRealizationAdjunction.unit.app C ≫ simplicialNerveFunctor.map η
  have huC : SimplicialMap.IsCategoricalEquivalence uC :=
    (joyalModelCategory_weakEquivalences_iff uC).1
      (JoyalBergner.derivedUnit_weakEquivalence_singularRealization C)
  let uC' : C' ⟶ simplicialNerveFunctor.obj D' :=
    coherentRealizationAdjunction.unit.app C' ≫ simplicialNerveFunctor.map η'
  have huC' : SimplicialMap.IsCategoricalEquivalence uC' :=
    (joyalModelCategory_weakEquivalences_iff uC').1
      (JoyalBergner.derivedUnit_weakEquivalence_singularRealization C')
  obtain ⟨g₁, hg₁⟩ := exists_direct_categoricalEquivalence_of_cospan uC huC
    (simplicialNerveFunctor.map descD) hNdescD
  obtain ⟨g₂, hg₂⟩ := exists_direct_categoricalEquivalence_of_cospan
    (simplicialNerveFunctor.map descD') hNdescD' uC' huC'
  exact ⟨g₁ ≫ g₂, hg₁.comp hg₂⟩

/-- The canonical two-object quasicategory `N_Δ(walkingArrow K)` associated to a simplicial set `K`. -/
abbrev twoObjectQuasicategory (K : SSet.{u}) : SSet.{u} :=
  simplicialNerveFunctor.obj (walkingArrow.{u} K)

/-- For any Kan complex `K`, `walkingArrow K` is locally Kan and hence `twoObjectQuasicategory K`
is an ∞-category (quasicategory). -/
instance twoObjectQuasicategory_quasicategory (K : SSet.{u}) [K.KanComplex] :
    (twoObjectQuasicategory K).Quasicategory := by
  refine simplicialNerve_quasicategory_of_isFibrant (walkingArrow.{u} K) (fun a b ↦ ?_)
  cases a <;> cases b
  · exact kanComplex_unit
  · exact (inferInstance : K.KanComplex)
  · exact kanComplex_initial
  · exact kanComplex_unit

/-- The source vertex `Y` of `twoObjectQuasicategory K`. -/
def twoObjectQuasicategory_source (K : SSet.{u}) : (twoObjectQuasicategory K) _⦋0⦌ :=
  (coherentNerveVertexEquiv (walkingArrow.{u} K)).symm .source

/-- The target vertex `X` of `twoObjectQuasicategory K`. -/
def twoObjectQuasicategory_target (K : SSet.{u}) : (twoObjectQuasicategory K) _⦋0⦌ :=
  (coherentNerveVertexEquiv (walkingArrow.{u} K)).symm .target

/-- **HTT Example 1.2.14.3 (arbitrary morphism space realization in ∞-categories)**:
for any Kan complex `K`, `twoObjectQuasicategory K` is a quasicategory whose vertices are strictly
`{source, target}`, with contractible endomorphism spaces, empty backward mapping space
`Hom^R(target, source)`, and forward mapping space `Hom^R(source, target)` homotopy equivalent
to `|K|`. -/
theorem twoObjectQuasicategory_properties (K : SSet.{u}) [K.KanComplex] :
    let C := twoObjectQuasicategory K
    let y := twoObjectQuasicategory_source K
    let x := twoObjectQuasicategory_target K
    (∀ z : C _⦋0⦌, z = y ∨ z = x) ∧
    simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)) ∧
    simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)) ∧
    IsEmpty ((rightMappingSpace x y) _⦋0⦌) ∧
    Nonempty (ContinuousMap.HomotopyEquiv |K| |rightMappingSpace y x|) := by
  intro C y x
  have hKan_W : ∀ a b : walkingArrow.{u} K, (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦ by
    cases a <;> cases b
    · exact kanComplex_unit
    · exact (inferInstance : K.KanComplex)
    · exact kanComplex_initial
    · exact kanComplex_unit
  have htwo_strict : ∀ z : C _⦋0⦌, z = y ∨ z = x := fun z ↦ by
    cases h : coherentNerveVertexEquiv (walkingArrow.{u} K) z
    · left
      exact (coherentNerveVertexEquiv (walkingArrow.{u} K)).injective
        (h.trans (Equiv.apply_symm_apply _ _).symm)
    · right
      exact (coherentNerveVertexEquiv (walkingArrow.{u} K)).injective
        (h.trans (Equiv.apply_symm_apply _ _).symm)
  let ε := coherentRealizationAdjunction.counit.app (walkingArrow.{u} K)
  have hε : JoyalBergner.bergnerWeakEquivalences ε :=
    @JoyalBergner.derivedCounit_weakEquivalence (walkingArrow.{u} K) hKan_W
  have hε_y : ε.obj (coherentRealizationObjectsIso.{u}.inv.app C y) = .source := by
    have h1 := coherentNerveVertexEquiv_apply (C := walkingArrow.{u} K) y
    have h2 : coherentNerveVertexEquiv (walkingArrow.{u} K) y = .source :=
      Equiv.apply_symm_apply _ _
    exact h1.symm.trans h2
  have hε_x : ε.obj (coherentRealizationObjectsIso.{u}.inv.app C x) = .target := by
    have h1 := coherentNerveVertexEquiv_apply (C := walkingArrow.{u} K) x
    have h2 : coherentNerveVertexEquiv (walkingArrow.{u} K) x = .target :=
      Equiv.apply_symm_apply _ _
    exact h1.symm.trans h2
  have hMap_iso : ∀ (a b : C _⦋0⦌),
      toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace a b) ≅
        toSimplicialGeometricHomotopyCategory.obj
          (ε.obj (coherentRealizationObjectsIso.{u}.inv.app C a) ⟶[SSet.{u}]
            ε.obj (coherentRealizationObjectsIso.{u}.inv.app C b)) := fun a b ↦
    rightMappingSpaceIsoHomotopyMappingSpace a b ≪≫
      eqToIso (homotopyMappingSpace_eq C a b) ≪≫
      @asIso _ _ _ _ (toSimplicialGeometricHomotopyCategory.map
        (ε.map (coherentRealizationObjectsIso.{u}.inv.app C a)
          (coherentRealizationObjectsIso.{u}.inv.app C b)))
        (Localization.inverts toSimplicialGeometricHomotopyCategory
          simplicialGeometricWeakEquivalences _ (hε.1 _ _))
  have hTerm : IsTerminal (toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{u})) :=
    IsTerminal.ofIso isTerminalSimplicialGeometricUnit
      (Functor.Monoidal.εIso toSimplicialGeometricHomotopyCategory.{u})
  have hEndY : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)) := by
    let e : toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace y y) ≅
        toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{u}) :=
      hMap_iso y y ≪≫ eqToIso (by rw [hε_y]; rfl)
    have heq : toSimplicialGeometricHomotopyCategory.map (toUnit (rightMappingSpace y y)) = e.hom :=
      hTerm.hom_ext _ _
    have hiso : IsIso (toSimplicialGeometricHomotopyCategory.map (toUnit (rightMappingSpace y y))) := by
      rw [heq]; exact e.isIso_hom
    exact simplicialGeometricWeakEquivalences_of_isIso_localized _ hiso
  have hEndX : simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)) := by
    let e : toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace x x) ≅
        toSimplicialGeometricHomotopyCategory.obj (𝟙_ SSet.{u}) :=
      hMap_iso x x ≪≫ eqToIso (by rw [hε_x]; rfl)
    have heq : toSimplicialGeometricHomotopyCategory.map (toUnit (rightMappingSpace x x)) = e.hom :=
      hTerm.hom_ext _ _
    have hiso : IsIso (toSimplicialGeometricHomotopyCategory.map (toUnit (rightMappingSpace x x))) := by
      rw [heq]; exact e.isIso_hom
    exact simplicialGeometricWeakEquivalences_of_isIso_localized _ hiso
  have hBack : IsEmpty ((rightMappingSpace x y) _⦋0⦌) := by
    let e : toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace x y) ≅
        toSimplicialGeometricHomotopyCategory.obj (⊥_ SSet.{u}) :=
      hMap_iso x y ≪≫ eqToIso (by rw [hε_x, hε_y]; rfl)
    obtain ⟨he⟩ := homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory e.symm
    exact isEmpty_zero_of_homotopyEquiv_empty
      (isEmpty_of_isInitial_sset (initialIsInitial (C := SSet.{u})) (op ⦋0⦌)) he
  have hFwd : Nonempty (ContinuousMap.HomotopyEquiv |K| |rightMappingSpace y x|) := by
    let e : toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace y x) ≅
        toSimplicialGeometricHomotopyCategory.obj K :=
      hMap_iso y x ≪≫ eqToIso (by rw [hε_y, hε_x]; rfl)
    exact homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory e.symm
  exact ⟨htwo_strict, hEndY, hEndX, hBack, hFwd⟩

/-- **HTT Example 1.2.14.3 (realizing an arbitrary simplicial homotopy type)**:
for *any* simplicial set `K` (not assumed to be a Kan complex), there exists a two-object
quasicategory `C` with contractible endomorphism spaces, empty backward mapping space, and
forward mapping space `Hom^R_C(y, x)` whose realization is homotopy equivalent to `|K|`. -/
theorem exists_twoObject_quasicategory_of_homotopyType (K : SSet.{u}) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (y x : C _⦋0⦌),
      (∀ z : C _⦋0⦌, z = y ∨ z = x) ∧
      simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)) ∧
      simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)) ∧
      IsEmpty ((rightMappingSpace x y) _⦋0⦌) ∧
      Nonempty (ContinuousMap.HomotopyEquiv |K| |rightMappingSpace y x|) := by
  let K' : SSet.{u} := TopCat.toSSet.obj |K|
  have : K'.KanComplex := singularSet_kanComplex |K|
  obtain ⟨htwo, hEndY, hEndX, hBack, ⟨eK'⟩⟩ := twoObjectQuasicategory_properties K'
  have hunit : simplicialGeometricWeakEquivalences (sSetTopAdj.unit.app K) :=
    FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_sSetTopAdj_unit K
  have : IsIso (toSimplicialGeometricHomotopyCategory.map (sSetTopAdj.unit.app K)) :=
    Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences _ hunit
  obtain ⟨eUnit⟩ := homotopyEquiv_of_iso_simplicialGeometricHomotopyCategory
    (asIso (toSimplicialGeometricHomotopyCategory.map (sSetTopAdj.unit.app K)))
  exact ⟨twoObjectQuasicategory K', inferInstance,
    twoObjectQuasicategory_source K', twoObjectQuasicategory_target K',
    htwo, hEndY, hEndX, hBack, ⟨eUnit.trans eK'⟩⟩

end PublicAPI

end
end HigherToposTheory.TwoObjectFinitePresentation
