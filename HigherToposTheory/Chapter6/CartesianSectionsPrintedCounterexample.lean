module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter4.ConcreteJoin
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.ToposSectionProperties
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailure

import HigherToposTheory.Chapter2.CartesianEdges
import HigherToposTheory.Chapter2.InitialSectionEvaluation
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary

/-!
# Counterexample to the printed form of HTT Proposition 6.3.3.8

[HTT Proposition 6.3.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=627)
(April 9, 2017, printed p. 609) starts from a small filtered partially ordered set `A`, an
unrestricted map `p : X ⟶ N(A)`, the full subcategory `Y ⊆ Map_{N(A)}(N(A), X)` of Cartesian
sections of `p`, an ∞-topos `Z`, and an arbitrary functor `π_* : Z ⟶ Y`. It asserts that if every
evaluation composite `Z ⟶ Y ⟶ X_α` is a geometric morphism of ∞-topoi, then `π_*` is a geometric
morphism of ∞-topoi.

In Hub source audit `#3638`
(<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3638>),
Yonoha identified the omitted hypothesis on `p` (the printed proof relies on Lemma 6.3.3.7 and
Proposition 6.3.3.3, which require `p` to be a presentable/topos fibration) and proposed the
following counterexample to the literal printed statement:

* Take the `u`-small finite filtered poset `A = [1]` (`IndexPoset`), so `N(A) ≅ Δ¹`.
* Inside `spaces × N(A)`, form the subcategory `X` (`inhabitedBridgeTotal`) retaining all objects
  and all vertical morphisms over `0` and `1`, and retaining a mixed morphism `(a, 0) → (b, 1)`
  only when `b` is inhabited (`Nonempty (b_0)`). Since inhabitedness is preserved by all morphisms
  of spaces, `X` is a subcomplex whose inclusion into `spaces × N(A)` is an inner fibration; hence
  `X` is an ∞-category and `p : X ⟶ N(A)` is an inner fibration.
* Both strict fibers `X_0` and `X_1` are literally isomorphic to `spaces` (`inhabitedBridgeFiberIso`),
  hence ∞-topoi.
* For every inhabited Kan complex `K`, the constant section `a ↦ (K, a)` sends every edge of
  `N(A)` to a `p`-Cartesian edge (`isCartesianEdge_constBridge`), yielding Cartesian sections
  `pointBridgeVertex` (at the one-point space) and `boolBridgeVertex` (at the discrete two-point
  space).
* Let `Z = Δ⁰` be the trivial ∞-topos and `π_* : Δ⁰ ⟶ Y` pick `pointBridgeVertex`. Both original
  evaluation composites `π_* ≫ ev_α` agree on the nose with the terminal geometric morphism
  `Δ⁰ ⟶ spaces` transported along the fiber isomorphism `spaces ≅ X_α`
  (`exists_geometricMorphism_pointBridgeFunctor_evaluation`).
* Yet `Y = cartesianSections p` has no initial object
  (`not_exists_isInitial_cartesianSections_inhabitedBridgeProj`): any section has an inhabited
  value at `1` by the mixed-edge condition on `0 → 1`, and the two constant maps to the discrete
  two-point space assemble into two distinct morphisms to `boolBridgeVertex` in the homotopy
  category of `Y`, distinguished on `π₀` after evaluation at `1`.
* Since every ∞-topos admits an initial object (as the colimit of the empty diagram), `Y` is not an
  ∞-topos (`not_isInfinityTopos_cartesianSections_inhabitedBridgeProj`), so no geometric morphism
  `Z ⟶ Y` exists (`not_exists_geometricMorphism_pointBridgeFunctor`).

## Main results

* `HigherToposTheory.CartesianSectionsPrintedCounterexample.exists_counterexample_printed_proposition_6_3_3_8`
* `HigherToposTheory.CartesianSectionsPrintedCounterexample.not_printed_proposition_6_3_3_8`
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv)
open HigherToposTheory.DiagramDecomposition
  (concreteJoin concreteJoinIso concreteJoinComparison concreteJoinInl concreteJoinInr
    simplicialJoinInl_concreteJoinComparison simplicialJoinInr_concreteJoinComparison
    concreteJoinInl_comp_inv concreteJoinInr_comp_inv concreteJoinComparison_naturality
    concreteJoinMapRight joinFamily CutFamily)
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape)
open HigherToposTheory.ProSpaceShapeCounitFailure
  (isInfinityTopos_trivialTopos trivialToposTerminalMorphism)
open HigherToposTheory.PointwiseKanExtension
  (strictSectionVertexEquiv strictSectionVertexEquiv_parameter
    quasicategory_sectionSpace_of_innerFibration)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CartesianSectionsPrintedCounterexample

noncomputable section

/-! ### The filtered poset `[1]` -/

/-- The `u`-small filtered poset `[1] = {0 ≤ 1}` in `Type (u + 1)`. -/
abbrev IndexPoset : Type (u + 1) := ULift.{u + 1} (Fin 2)

/-- The least element `0` of `IndexPoset`. -/
abbrev idx0 : IndexPoset.{u} := ULift.up 0

/-- The greatest element `1` of `IndexPoset`. -/
abbrev idx1 : IndexPoset.{u} := ULift.up 1

instance : PartialOrder IndexPoset.{u} := inferInstance
instance : Nonempty IndexPoset.{u} := ⟨idx0⟩

instance : IsDirected IndexPoset.{u} (· ≤ ·) :=
  ⟨fun _ _ ↦ ⟨idx1, ULift.up_le.2 (Fin.le_last _), ULift.up_le.2 (Fin.le_last _)⟩⟩

instance : Small.{u} IndexPoset.{u} :=
  Small.mk' (Equiv.ulift.trans (Equiv.ulift.{u} : ULift.{u} (Fin 2) ≃ Fin 2).symm)

/-- The nerve of `IndexPoset` is filtered. -/
theorem isFiltered_nerve_indexPoset : IsFiltered (nerve IndexPoset.{u}) := by
  refine (isKappaFiltered_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_nerve_of_upperBounds
      Cardinal.isRegular_aleph0 fun S _ ↦ ?_)
  exact ⟨idx1, fun a _ ↦ ULift.up_le.2 (Fin.le_last a.down)⟩

/-- The unique nondegenerate edge `0 → 1` in `nerve IndexPoset`. -/
def edge01 : (Δ[1] : SSet.{u + 1}) ⟶ nerve IndexPoset.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 (by decide : (0 : Fin 2) ≤ 1))))

theorem edge01_obj (t : Fin 2) :
    (SSet.yonedaEquiv edge01.{u}).obj t = if t = 0 then idx0 else idx1 := by
  have h : SSet.yonedaEquiv edge01.{u} =
      ComposableArrows.mk₁ (homOfLE (show (idx0 : IndexPoset.{u}) ≤ idx1 from
        ULift.up_le.2 (by decide))) :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  rw [h]
  fin_cases t <;> rfl

private theorem indexPoset_eq_zero_or_one (x : IndexPoset.{u}) : x = idx0 ∨ x = idx1 := by
  obtain ⟨k⟩ := x
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem indexPoset_monotone {n : ℕ} (a : ComposableArrows IndexPoset.{u} n)
    {i j : Fin (n + 1)} (hij : i ≤ j) : a.obj i ≤ a.obj j :=
  leOfHom (a.map (homOfLE hij))

private theorem indexPoset_lt_of_zero_one {n : ℕ} (a : ComposableArrows IndexPoset.{u} n)
    {i j : Fin (n + 1)} (hi : a.obj i = idx0) (hj : a.obj j = idx1) : i < j := by
  by_contra h
  have hji : j ≤ i := not_lt.1 h
  have hle : idx1 ≤ idx0 := hj ▸ hi ▸ indexPoset_monotone a hji
  exact absurd (ULift.up_le.1 hle) (by decide)

/-! ### Inhabitedness of spaces and the total subcomplex `X ⊆ spaces × N([1])` -/

/-- A Kan complex is inhabited when it has a 0-simplex. -/
abbrev HasPoint (K : KanCat.{u}) : Prop := Nonempty (K.obj _⦋0⦌)

theorem HasPoint.map {K L : KanCat.{u}} (f : K ⟶ L) (h : HasPoint K) : HasPoint L :=
  Nonempty.map (f.hom.app (op ⦋0⦌)) h

private def intervalPath {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 1)))) ⟶ ⟨⟨j⟩⟩ where
  I := Set.Icc (ULift.up i) (ULift.up j)
  left := ⟨le_rfl, ULift.up_le.2 hij⟩
  right := ⟨ULift.up_le.2 hij, le_rfl⟩
  left_le _ hk := hk.1
  le_right _ hk := hk.2

private theorem hasPoint_of_simplex_le {n : ℕ} (s : spaces.{u} _⦋n⦌)
    {i j : Fin (n + 1)} (hij : i ≤ j) (hi : HasPoint (s.obj ⟨⟨i⟩⟩)) :
    HasPoint (s.obj ⟨⟨j⟩⟩) :=
  hi.map (thickeningFunctorHom s (intervalPath i j hij))

/-- The ambient product `spaces × N([1])`. -/
abbrev AmbientProduct : SSet.{u + 1} := spaces.{u} ⊗ nerve IndexPoset.{u}

/-- First projection of a simplex in `spaces × N([1])` to `spaces`. -/
private abbrev projSpace {n : SimplexCategoryᵒᵖ} (x : (spaces.{u} ⊗ nerve IndexPoset.{u}).obj n) :
    spaces.{u}.obj n :=
  (fst spaces.{u} (nerve IndexPoset.{u})).app n x

/-- Second projection of a simplex in `spaces × N([1])` to `N([1])`. -/
private abbrev projIdx {n : SimplexCategoryᵒᵖ} (x : (spaces.{u} ⊗ nerve IndexPoset.{u}).obj n) :
    (nerve IndexPoset.{u}).obj n :=
  (snd spaces.{u} (nerve IndexPoset.{u})).app n x

private theorem projSpace_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x : (spaces.{u} ⊗ nerve IndexPoset.{u}).obj m) :
    projSpace ((spaces.{u} ⊗ nerve IndexPoset.{u}).map f x) = spaces.{u}.map f (projSpace x) :=
  (NatTrans.naturality_apply (fst spaces.{u} (nerve IndexPoset.{u})) f x).symm

private theorem projIdx_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x : (spaces.{u} ⊗ nerve IndexPoset.{u}).obj m) :
    projIdx ((spaces.{u} ⊗ nerve IndexPoset.{u}).map f x) = (nerve IndexPoset.{u}).map f (projIdx x) :=
  (NatTrans.naturality_apply (snd spaces.{u} (nerve IndexPoset.{u})) f x).symm

private theorem projSpace_δ {n : ℕ} (k : Fin (n + 2))
    (x : (spaces.{u} ⊗ nerve IndexPoset.{u}) _⦋n + 1⦌) :
    projSpace ((spaces.{u} ⊗ nerve IndexPoset.{u}).δ k x) = spaces.{u}.δ k (projSpace x) :=
  projSpace_map (SimplexCategory.δ k).op x

private theorem projIdx_δ {n : ℕ} (k : Fin (n + 2))
    (x : (spaces.{u} ⊗ nerve IndexPoset.{u}) _⦋n + 1⦌) :
    projIdx ((spaces.{u} ⊗ nerve IndexPoset.{u}).δ k x) = (nerve IndexPoset.{u}).δ k (projIdx x) :=
  projIdx_map (SimplexCategory.δ k).op x

private theorem projSpace_lift {K : SSet.{u + 1}} (f : K ⟶ spaces.{u}) (g : K ⟶ nerve IndexPoset.{u})
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    projSpace ((lift f g).app n x) = f.app n x :=
  ConcreteCategory.congr_hom (congr_app (CartesianMonoidalCategory.lift_fst f g) n) x

private theorem projIdx_lift {K : SSet.{u + 1}} (f : K ⟶ spaces.{u}) (g : K ⟶ nerve IndexPoset.{u})
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    projIdx ((lift f g).app n x) = g.app n x :=
  ConcreteCategory.congr_hom (congr_app (CartesianMonoidalCategory.lift_snd f g) n) x

/-- The `i`-th vertex of a simplex in `nerve IndexPoset`. -/
private abbrev nerveObjAt {n : SimplexCategoryᵒᵖ} (a : (nerve IndexPoset.{u}).obj n)
    (i : Fin (n.unop.len + 1)) : IndexPoset.{u} :=
  a.obj i

/-- The `i`-th Kan complex vertex of a simplex in `spaces`. -/
private abbrev spaceObjAt {n : SimplexCategoryᵒᵖ} (s : spaces.{u}.obj n)
    (i : Fin (n.unop.len + 1)) : KanCat.{u} :=
  s.obj ⟨⟨i⟩⟩

private theorem nerveObjAt_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (a : (nerve IndexPoset.{u}).obj m) (i : Fin (n.unop.len + 1)) :
    nerveObjAt ((nerve IndexPoset.{u}).map f a) i = nerveObjAt a (f.unop.toOrderHom i) := rfl

private theorem spaceObjAt_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (s : spaces.{u}.obj m) (i : Fin (n.unop.len + 1)) :
    spaceObjAt (spaces.{u}.map f s) i = spaceObjAt s (f.unop.toOrderHom i) := rfl

/-- The subcomplex of `spaces × N([1])` retaining all objects, all vertical morphisms over `0` and
`1`, and only those mixed morphisms `(a, 0) → (b, 1)` whose target `b` is inhabited. -/
def inhabitedBridgeTotalSubcomplex : (spaces.{u} ⊗ nerve IndexPoset.{u}).Subcomplex where
  obj n :=
    { x | ∀ (i j : Fin (n.unop.len + 1)),
      nerveObjAt (projIdx x) i = idx0 → nerveObjAt (projIdx x) j = idx1 →
        HasPoint (spaceObjAt (projSpace x) j) }
  map {m n} f x hx := by
    intro i j hi hj
    rw [projIdx_map, nerveObjAt_map] at hi hj
    rw [projSpace_map, spaceObjAt_map]
    exact hx (f.unop.toOrderHom i) (f.unop.toOrderHom j) hi hj

/-- The total simplicial set `X` of Yonoha's counterexample to printed HTT Proposition 6.3.3.8. -/
abbrev inhabitedBridgeTotal : SSet.{u + 1} := (inhabitedBridgeTotalSubcomplex.{u} : SSet.{u + 1})

/-- The projection `p : X ⟶ N([1])`. -/
def inhabitedBridgeProj : inhabitedBridgeTotal.{u} ⟶ nerve IndexPoset.{u} :=
  inhabitedBridgeTotalSubcomplex.ι ≫ snd spaces.{u} (nerve IndexPoset.{u})

/-- Explicit membership criterion for `inhabitedBridgeTotalSubcomplex`. -/
theorem mem_inhabitedBridgeTotalSubcomplex_iff {n : SimplexCategoryᵒᵖ}
    (x : (spaces.{u} ⊗ nerve IndexPoset.{u}).obj n) :
    x ∈ inhabitedBridgeTotalSubcomplex.{u}.obj n ↔
      ∀ (i j : Fin (n.unop.len + 1)),
        ((snd spaces.{u} (nerve IndexPoset.{u})).app n x).obj i = idx0 →
        ((snd spaces.{u} (nerve IndexPoset.{u})).app n x).obj j = idx1 →
        HasPoint (((fst spaces.{u} (nerve IndexPoset.{u})).app n x).obj ⟨⟨j⟩⟩) := by
  rfl

/-- Explicit formula for `inhabitedBridgeProj` on simplices. -/
theorem inhabitedBridgeProj_app_eq {n : SimplexCategoryᵒᵖ}
    (σ : inhabitedBridgeTotal.{u}.obj n) :
    inhabitedBridgeProj.{u}.app n σ =
      (snd spaces.{u} (nerve IndexPoset.{u})).app n σ.val := by
  rfl

/-- The inclusion `X ↪ spaces × N([1])` is an inner fibration. -/
instance innerFibration_inhabitedBridgeTotalSubcomplex_ι :
    SSet.InnerFibration inhabitedBridgeTotalSubcomplex.{u}.ι := by
  refine ⟨fun _ _ _ hi ↦ ?_⟩
  rcases hi with @⟨n, i, h0, hn⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hmem : SSet.yonedaEquiv g ∈ inhabitedBridgeTotalSubcomplex.{u}.obj (op ⦋n + 2⦌) := by
    intro a b ha hb
    let x := SSet.yonedaEquiv g
    have ha' : (projIdx x).obj a = idx0 := ha
    have hb' : (projIdx x).obj b = idx1 := hb
    have ha0 : (projIdx x).obj 0 = idx0 := by
      rcases indexPoset_eq_zero_or_one ((projIdx x).obj 0) with h | h
      · exact h
      · have hle : idx1 ≤ idx0 := h ▸ ha' ▸ indexPoset_monotone (projIdx x) (Fin.zero_le a)
        exact absurd (ULift.up_le.1 hle) (by decide)
    have hb_ne_0 : b ≠ 0 := by
      intro h0'
      rw [h0', ha0] at hb'
      exact absurd (congrArg ULift.down hb') (by decide)
    have hface : ∀ k : Fin (n + 3), k ≠ i →
        ((spaces.{u} ⊗ nerve IndexPoset.{u}).δ k x) ∈
          inhabitedBridgeTotalSubcomplex.{u}.obj (op ⦋n + 1⦌) := by
      intro k hk
      let faceMap : (Δ[n + 1] : SSet.{u + 1}) ⟶ Λ[n + 2, i] :=
        SSet.yonedaEquiv.symm (SSet.horn.face i k hk)
      have hface_ι : faceMap ≫ Λ[n + 2, i].ι = stdSimplex.δ k := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      have hmem_horn : (stdSimplex.δ k : (Δ[n + 1] : SSet.{u + 1}) ⟶ Δ[n + 2]) ≫ g =
          faceMap ≫ f ≫ inhabitedBridgeTotalSubcomplex.{u}.ι := by
        rw [← hface_ι, Category.assoc, sq.w]
      have heq : (spaces.{u} ⊗ nerve IndexPoset.{u}).δ k x =
          inhabitedBridgeTotalSubcomplex.{u}.ι.app (op ⦋n + 1⦌)
            (SSet.yonedaEquiv (faceMap ≫ f)) := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, ← hmem_horn]
        change (spaces.{u} ⊗ nerve IndexPoset.{u}).map (SimplexCategory.δ k).op
          (SSet.yonedaEquiv g) = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ k) ≫ g)
        exact SSet.yonedaEquiv_naturality _ _
      rw [heq]
      exact (SSet.yonedaEquiv (faceMap ≫ f)).property
    -- Case split on `n = 0` (`n + 2 = 2`) vs `n ≥ 1` (`n + 2 ≥ 3`).
    cases n with
    | zero =>
      have hi1 : i = 1 := by
        fin_cases i
        · exact absurd h0 (by decide)
        · rfl
        · exact absurd hn (by decide)
      have h0face := hface 0 (by rw [hi1]; decide)
      have h2face := hface 2 (by rw [hi1]; decide)
      rcases indexPoset_eq_zero_or_one ((projIdx x).obj 1) with h1 | h1
      · have hb2 : b = 2 := by
          fin_cases b
          · exact (hb_ne_0 rfl).elim
          · exact absurd (congrArg ULift.down (h1.symm.trans hb')) (by decide)
          · rfl
        subst hb2
        have hpt := h0face 0 1 (by rw [projIdx_δ]; exact h1) (by rw [projIdx_δ]; exact hb')
        rw [projSpace_δ] at hpt
        exact hpt
      · have hp1 : HasPoint ((projSpace x).obj ⟨⟨1⟩⟩) := by
          have hpt := h2face 0 1 (by rw [projIdx_δ]; exact ha0) (by rw [projIdx_δ]; exact h1)
          rw [projSpace_δ] at hpt
          exact hpt
        have h1b : (1 : Fin 3) ≤ b := by
          fin_cases b
          · exact (hb_ne_0 rfl).elim
          · exact le_rfl
          · decide
        exact hasPoint_of_simplex_le (projSpace x) h1b hp1
    | succ m =>
      have hex : ∃ k : Fin (m + 4), k ≠ 0 ∧ k ≠ b ∧ k ≠ i := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin (m + 4))) ⊆ {0, b, i} := by
          intro k _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hk0 : k = 0
          · exact Or.inl hk0
          · by_cases hkb : k = b
            · exact Or.inr (Or.inl hkb)
            · exact Or.inr (Or.inr (hall k hk0 hkb))
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_fin] at hcard
        have hle3 : ({0, b, i} : Finset (Fin (m + 4))).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
        omega
      obtain ⟨k, hk0, hkb, hki⟩ := hex
      obtain ⟨a', ha''⟩ := Fin.exists_succAbove_eq hk0.symm
      obtain ⟨b', hb''⟩ := Fin.exists_succAbove_eq hkb.symm
      have hf := hface k hki
      have ha_face : (projIdx ((spaces.{u} ⊗ nerve IndexPoset.{u}).δ k x)).obj a' = idx0 := by
        rw [projIdx_δ]
        change (projIdx x).obj (k.succAbove a') = idx0
        rw [ha'', ha0]
      have hb_face : (projIdx ((spaces.{u} ⊗ nerve IndexPoset.{u}).δ k x)).obj b' = idx1 := by
        rw [projIdx_δ]
        change (projIdx x).obj (k.succAbove b') = idx1
        rw [hb'', hb']
      have hpt := hf a' b' ha_face hb_face
      rw [projSpace_δ] at hpt
      change HasPoint ((projSpace x).obj ⟨⟨k.succAbove b'⟩⟩) at hpt
      rwa [hb''] at hpt
  let l : (Δ[n + 2] : SSet.{u + 1}) ⟶ inhabitedBridgeTotal.{u} :=
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv g, hmem⟩
  have hl_bot : l ≫ inhabitedBridgeTotalSubcomplex.{u}.ι = g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine CommSq.HasLift.mk' ⟨l, ?_, hl_bot⟩
  rw [← cancel_mono inhabitedBridgeTotalSubcomplex.{u}.ι, Category.assoc, hl_bot, sq.w]

private theorem isBifibration_id_ambientProduct :
    IsBifibration (𝟙 (spaces.{u} ⊗ nerve IndexPoset.{u})) := by
  refine ⟨(isCartesianFibration_of_isIso (𝟙 (spaces.{u} ⊗ nerve IndexPoset.{u}))).innerFibration,
    ?_, ?_⟩
  all_goals
    intro n a f sq _
    exact CommSq.HasLift.mk' ⟨f, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩

private theorem isCartesianFibration_ambientProj :
    IsCartesianFibration (snd spaces.{u} (nerve IndexPoset.{u})) := by
  simpa only [Category.id_comp] using
    isBifibration_id_ambientProduct.{u}.isCartesianFibration_snd

/-- The projection `p : X ⟶ N([1])` is an inner fibration. -/
instance innerFibration_inhabitedBridgeProj : SSet.InnerFibration inhabitedBridgeProj.{u} := by
  let : SSet.InnerFibration (snd spaces.{u} (nerve IndexPoset.{u})) :=
    isCartesianFibration_ambientProj.{u}.innerFibration
  exact (SSet.innerFibration_iff _).2 (SSet.innerFibrations.comp_mem _ _
    (SSet.mem_innerFibrations inhabitedBridgeTotalSubcomplex.{u}.ι)
    (SSet.mem_innerFibrations (snd spaces.{u} (nerve IndexPoset.{u}))))

/-- The total space `X` is a quasicategory. -/
instance quasicategory_inhabitedBridgeTotal : inhabitedBridgeTotal.{u}.Quasicategory :=
  SSet.quasicategory_of_innerFibration inhabitedBridgeProj.{u}

/-- The section space `Map_{N([1])}(N([1]), X)` is a quasicategory. -/
instance quasicategory_sectionSpace_inhabitedBridgeProj :
    (sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).Quasicategory :=
  quasicategory_sectionSpace_of_innerFibration inhabitedBridgeProj.{u} _

/-- The full subcategory of Cartesian sections of `p` is a quasicategory. -/
instance quasicategory_cartesianSections_inhabitedBridgeProj :
    (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}).Quasicategory :=
  fullSubcategory_quasicategory _

/-! ### Literal fiber comparison `X_α ≅ spaces` -/

/-- The canonical lifting of a map `K ⟶ spaces × N([1])` into `X` when its range lands in `X`. -/
private def liftToTotal {K : SSet.{u + 1}} (f : K ⟶ spaces.{u} ⊗ nerve IndexPoset.{u})
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (x : K.obj n),
      f.app n x ∈ inhabitedBridgeTotalSubcomplex.{u}.obj n) :
    K ⟶ inhabitedBridgeTotal.{u} :=
  inhabitedBridgeTotalSubcomplex.{u}.lift f fun n _ ⟨x, hx⟩ ↦ hx ▸ hf n x

private theorem liftToTotal_comp_ι {K : SSet.{u + 1}}
    (f : K ⟶ spaces.{u} ⊗ nerve IndexPoset.{u})
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (x : K.obj n),
      f.app n x ∈ inhabitedBridgeTotalSubcomplex.{u}.obj n) :
    liftToTotal f hf ≫ inhabitedBridgeTotalSubcomplex.{u}.ι = f :=
  SSet.Subcomplex.lift_ι _ _

private def fiberInvSection (α : IndexPoset.{u}) : spaces.{u} ⟶ inhabitedBridgeTotal.{u} :=
  liftToTotal (lift (𝟙 spaces.{u}) (SSet.const (nerveVertex α))) fun n s i j hi hj ↦ by
    rw [projIdx_lift] at hi hj
    have hα : ∀ t : Fin (n.unop.len + 1),
        nerveObjAt ((SSet.const (nerveVertex α)).app n s) t = α := fun _ ↦ rfl
    rw [hα] at hi hj
    exact absurd (congrArg ULift.down (hi.symm.trans hj)) (by decide)

private theorem fiberInvSection_comp_ι (α : IndexPoset.{u}) :
    fiberInvSection.{u} α ≫ inhabitedBridgeTotalSubcomplex.{u}.ι =
      lift (𝟙 spaces.{u}) (SSet.const (nerveVertex α)) :=
  liftToTotal_comp_ι _ _

/-- For each vertex `α ∈ [1]`, the strict fiber `X_α` is literally isomorphic to `spaces`. -/
def inhabitedBridgeFiberIso (α : IndexPoset.{u}) :
    pullback inhabitedBridgeProj.{u} (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α)) ≅
      spaces.{u} where
  hom := pullback.fst _ _ ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst spaces.{u} _
  inv := pullback.lift (fiberInvSection.{u} α) (stdSimplex.isTerminalObj₀.from spaces.{u})
    (by
      rw [inhabitedBridgeProj, ← Category.assoc, fiberInvSection_comp_ι,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← cancel_mono inhabitedBridgeTotalSubcomplex.{u}.ι, Category.assoc,
        fiberInvSection_comp_ι]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
        have hcond := pullback.condition
          (f := inhabitedBridgeProj.{u})
          (g := (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α)))
        rw [inhabitedBridgeProj, ← Category.assoc] at hcond
        exact (hcond.trans (SSet.comp_const _ _)).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [pullback.lift_fst_assoc, ← Category.assoc, fiberInvSection_comp_ι,
      CartesianMonoidalCategory.lift_fst]

/-- Both fibers `X_α` are ∞-topoi. -/
theorem isInfinityTopos_inhabitedBridgeFiber (α : IndexPoset.{u}) :
    IsInfinityTopos.{u, u + 1}
      (pullback inhabitedBridgeProj.{u} (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))) := by
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (pullback inhabitedBridgeProj.{u}
      (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))).Quasicategory :=
    SSet.quasicategory_of_innerFibration
      (pullback.snd inhabitedBridgeProj.{u} (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α)))
  exact isInfinityTopos_spaces.{u}.of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (inhabitedBridgeFiberIso.{u} α).inv)

/-! ### Constant identity bridges are Cartesian sections -/

/-- The constant section `N([1]) ⟶ X` at an inhabited Kan complex `K`. -/
def constBridgeMap (K : KanCat.{u}) (hK : HasPoint K) :
    nerve IndexPoset.{u} ⟶ inhabitedBridgeTotal.{u} :=
  liftToTotal (lift (SSet.const (spaces.ofKan K)) (𝟙 (nerve IndexPoset.{u})))
    fun n x _ _ _ _ ↦ by
      rw [projSpace_lift]
      exact hK

theorem constBridgeMap_comp_proj (K : KanCat.{u}) (hK : HasPoint K) :
    constBridgeMap K hK ≫ inhabitedBridgeProj.{u} = 𝟙 (nerve IndexPoset.{u}) := by
  have hl : constBridgeMap K hK ≫ inhabitedBridgeTotalSubcomplex.{u}.ι =
      lift (SSet.const (spaces.ofKan K)) (𝟙 (nerve IndexPoset.{u})) :=
    liftToTotal_comp_ι _ _
  rw [inhabitedBridgeProj, ← Category.assoc, hl, CartesianMonoidalCategory.lift_snd]

/-- The vertex of `sectionSpace inhabitedBridgeProj (𝟙 _)` given by `constBridgeMap K hK`. -/
def constBridgeSectionVertex (K : KanCat.{u}) (hK : HasPoint K) :
    (sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))) _⦋0⦌ :=
  (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).symm
    ⟨constBridgeMap K hK, constBridgeMap_comp_proj K hK⟩

/-- An edge of `spaces × N([1])` with constant `spaces`-component is `snd`-Cartesian. -/
private theorem isCartesianEdge_ambient_of_const_fst (K : KanCat.{u})
    (e : (Δ[1] : SSet.{u + 1}) ⟶ nerve IndexPoset.{u}) :
    IsCartesianEdge (snd spaces.{u} (nerve IndexPoset.{u}))
      (lift (SSet.const (spaces.ofKan K)) e) := by
  have hiff := isBifibration_id_ambientProduct.{u}.isCartesianEdge_snd_iff
    (lift (SSet.const (spaces.ofKan K)) e)
  rw [Category.id_comp] at hiff
  rw [hiff]
  have hfst : lift (SSet.const (spaces.ofKan K)) e ≫ 𝟙 AmbientProduct.{u} ≫ fst _ _ =
      SSet.const (spaces.ofKan K) := by
    rw [Category.id_comp, CartesianMonoidalCategory.lift_fst]
  rw [hfst]
  have hid : Edge.mk' (SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{u + 1})) (spaces.ofKan K))) =
      Edge.id (spaces.ofKan K) := by
    apply Edge.ext
    change spaces.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (spaces.ofKan K) =
      spaces.{u}.σ 0 (spaces.ofKan K)
    have hmap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (n := 0) 0 := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext j
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hmap]
    rfl
  have hiso : IsIso (homMk (Edge.id (spaces.ofKan K))) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  rw [hid]
  exact hiso

/-- A 1-simplex of `concreteJoin L Y` either lies in `L`, lies in `Y`, or has target vertex in `Y`. -/
private theorem concreteJoin_edge_cases {L Y : SSet.{u + 1}} (τ : (concreteJoin L Y) _⦋1⦌) :
    (∃ x : L _⦋1⦌, concreteJoinInl.app (op ⦋1⦌) x = τ) ∨
    (∃ y : Y _⦋0⦌, concreteJoinInr.app (op ⦋0⦌) y = (concreteJoin L Y).δ 0 τ) := by
  rcases τ with ⟨s, hs, d⟩
  cases s with
  | leftOnly k =>
    have hk : k = 1 := by
      change k + 1 = 2 at hs
      omega
    subst hk
    exact Or.inl ⟨d, rfl⟩
  | rightOnly l =>
    have hl : l = 1 := by
      change 0 + (l + 1) = 2 at hs
      omega
    subst hl
    refine Or.inr ⟨Y.δ 0 d, ?_⟩
    exact NatTrans.naturality_apply (concreteJoinInr (L := L) (Y := Y))
      (SimplexCategory.δ (n := 0) 0).op d
  | mixed k l =>
    have hkl : k = 0 ∧ l = 0 := by
      change (k + 1) + (l + 1) = 2 at hs
      omega
    rcases hkl with ⟨rfl, rfl⟩
    refine Or.inr ⟨d.2, ?_⟩
    have h := HigherToposTheory.DiagramDecomposition.app_mixed_restrict_inr
      (L := L) (Y := Y) (D := joinFamily L Y) (𝟙 (concreteJoin L Y)) d.1 d.2 hs
    have hinr : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom =
        (SimplexCategory.δ (n := 0) 0).toOrderHom := by
      ext j
      fin_cases j
      rfl
    rw [hinr] at h
    exact h.symm

private theorem simplicialOvercategoryHomEquiv_comp_eqToHom {A' T K' Z : SSet.{u + 1}}
    {p₁ p₂ : A' ⟶ Z} (hp : p₁ = p₂) (a : T ⟶ K') (b : K' ⟶ simplicialOvercategory p₁) :
    (simplicialOvercategoryHomEquiv p₂ T
      (a ≫ b ≫ eqToHom (congrArg simplicialOvercategory hp))).val =
      (simplicialOvercategoryHomEquiv p₁ T (a ≫ b)).val := by
  subst hp
  simp

private theorem simplicialOvercategoryHomEquiv_comp_postcomp {B X S T K' : SSet.{u + 1}}
    (p : B ⟶ X) (q : X ⟶ S) (a : T ⟶ K') (b : K' ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv (p ≫ q) T
      (a ≫ b ≫ simplicialOvercategoryPostcomp p q)).val =
      (simplicialOvercategoryHomEquiv p T (a ≫ b)).val ≫ q := by
  rw [← Category.assoc, simplicialOvercategoryHomEquiv_postcomp]

/-- Every edge in the image of `constBridgeMap K hK` is `p`-Cartesian. -/
theorem isCartesianEdge_constBridge (K : KanCat.{u}) (hK : HasPoint K)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ nerve IndexPoset.{u}) :
    IsCartesianEdge inhabitedBridgeProj.{u} (e ≫ constBridgeMap K hK) := by
  let f : (Δ[1] : SSet.{u + 1}) ⟶ inhabitedBridgeTotal.{u} := e ≫ constBridgeMap K hK
  let f' : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} ⊗ nerve IndexPoset.{u} :=
    f ≫ inhabitedBridgeTotalSubcomplex.{u}.ι
  have hf' : f' = lift (SSet.const (spaces.ofKan K)) e := by
    have hl : constBridgeMap K hK ≫ inhabitedBridgeTotalSubcomplex.{u}.ι =
        lift (SSet.const (spaces.ofKan K)) (𝟙 (nerve IndexPoset.{u})) :=
      liftToTotal_comp_ι _ _
    change (e ≫ constBridgeMap K hK) ≫ inhabitedBridgeTotalSubcomplex.{u}.ι = _
    rw [Category.assoc, hl, comp_lift, SSet.comp_const, Category.comp_id]
  have hCartAmb : IsCartesianEdge (snd spaces.{u} (nerve IndexPoset.{u})) f' := by
    rw [hf']
    exact isCartesianEdge_ambient_of_const_fst K e
  rw [IsCartesianEdge, trivialKanFibrations]
  intro A B i hi
  rcases hi with ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let u' : (∂Δ[n] : SSet.{u + 1}) ⟶ simplicialOvercategory f' :=
    u ≫ simplicialOvercategoryPostcomp f inhabitedBridgeTotalSubcomplex.{u}.ι
  have hfp : f ≫ inhabitedBridgeProj.{u} = f' ≫ snd spaces.{u} (nerve IndexPoset.{u}) := by
    rw [inhabitedBridgeProj, ← Category.assoc]
  let castSnd : simplicialOvercategory (f ≫ inhabitedBridgeProj.{u}) ⟶
      simplicialOvercategory (f' ≫ snd spaces.{u} (nerve IndexPoset.{u})) :=
    eqToHom (congrArg simplicialOvercategory hfp)
  let v' : (Δ[n] : SSet.{u + 1}) ⟶
      relativeSimplicialOvercategory (SSet.stdSimplex.δ (0 : Fin 2)) f'
        (snd spaces.{u} (nerve IndexPoset.{u})) :=
    pullback.lift
      (v ≫ pullback.fst _ _ ≫
        simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
          inhabitedBridgeTotalSubcomplex.{u}.ι ≫
        eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)))
      (v ≫ pullback.snd _ _ ≫ castSnd)
      (by
        apply (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})).injective
        apply Subtype.ext
        have hcond := congrArg (v ≫ ·) (pullback.condition
          (f := simplicialOvercategoryChange (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫
              inhabitedBridgeProj.{u})
            (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (𝟙 _) inhabitedBridgeProj.{u}
            (by rw [Category.id_comp, Category.assoc]))
          (g := simplicialOvercategoryRestrict (p := f ≫ inhabitedBridgeProj.{u})
            (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ inhabitedBridgeProj.{u})
            (SSet.stdSimplex.δ (0 : Fin 2)) rfl))
        have hcond_val := congrArg (fun m ↦ (simplicialOvercategoryHomEquiv _ _ m).val) hcond
        have hcond_L : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
            (v ≫ pullback.fst _ _ ≫ simplicialOvercategoryChange (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
              (𝟙 _) inhabitedBridgeProj.{u} (by rw [Category.id_comp, Category.assoc]))).val =
            (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (Δ[n] : SSet.{u + 1})
              (v ≫ pullback.fst _ _)).val ≫ inhabitedBridgeProj.{u} := by
          refine (congrArg (fun m ↦ (simplicialOvercategoryHomEquiv _ _ m).val)
            (Category.assoc _ _ _).symm).trans ?_
          rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
            Category.id_comp]
        have hcond_R : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
            (v ≫ pullback.snd _ _ ≫ simplicialOvercategoryRestrict (p := f ≫ inhabitedBridgeProj.{u})
              (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ inhabitedBridgeProj.{u})
              (SSet.stdSimplex.δ (0 : Fin 2)) rfl)).val =
            simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
              (simplicialOvercategoryHomEquiv (f ≫ inhabitedBridgeProj.{u}) (Δ[n] : SSet.{u + 1})
                (v ≫ pullback.snd _ _)).val := by
          refine (congrArg (fun m ↦ (simplicialOvercategoryHomEquiv _ _ m).val)
            (Category.assoc _ _ _).symm).trans ?_
          exact simplicialOvercategoryHomEquiv_restrict (p := f ≫ inhabitedBridgeProj.{u})
            (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f ≫ inhabitedBridgeProj.{u})
            (SSet.stdSimplex.δ (0 : Fin 2)) rfl (v ≫ pullback.snd _ _)
        have hLHS : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
            ((v ≫ pullback.fst _ _ ≫
              simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
                inhabitedBridgeTotalSubcomplex.{u}.ι ≫
              eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _))) ≫
              simplicialOvercategoryChange (SSet.stdSimplex.δ (0 : Fin 2) ≫ f')
                (𝟙 _) (snd spaces.{u} (nerve IndexPoset.{u}))
                (by rw [Category.id_comp, Category.assoc]))).val =
            (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (Δ[n] : SSet.{u + 1})
              (v ≫ pullback.fst _ _)).val ≫ inhabitedBridgeProj.{u} := by
          rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
            Category.id_comp]
          have h2 : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
              (v ≫ pullback.fst _ _ ≫
                simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
                  inhabitedBridgeTotalSubcomplex.{u}.ι ≫
                eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)))).val =
              (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (Δ[n] : SSet.{u + 1})
                (v ≫ pullback.fst _ _)).val ≫ inhabitedBridgeTotalSubcomplex.{u}.ι := by
            refine (simplicialOvercategoryHomEquiv_comp_eqToHom
              (Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)) f inhabitedBridgeTotalSubcomplex.{u}.ι)
              (v ≫ pullback.fst _ _)
              (simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
                inhabitedBridgeTotalSubcomplex.{u}.ι) |> fun h ↦ ?_)
            have h' : v ≫ pullback.fst _ _ ≫
                simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
                  inhabitedBridgeTotalSubcomplex.{u}.ι ≫
                eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)) =
              (v ≫ pullback.fst _ _) ≫
                simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
                  inhabitedBridgeTotalSubcomplex.{u}.ι ≫
                eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)) :=
              (Category.assoc _ _ _).symm
            rw [h', h, simplicialOvercategoryHomEquiv_postcomp]
          rw [h2, Category.assoc]
          rfl
        have hRHS : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
            ((v ≫ pullback.snd _ _ ≫ castSnd) ≫
              simplicialOvercategoryRestrict (p := f' ≫ snd spaces.{u} (nerve IndexPoset.{u}))
                (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f' ≫ snd spaces.{u} (nerve IndexPoset.{u}))
                (SSet.stdSimplex.δ (0 : Fin 2)) rfl)).val =
            simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
              (simplicialOvercategoryHomEquiv (f ≫ inhabitedBridgeProj.{u}) (Δ[n] : SSet.{u + 1})
                (v ≫ pullback.snd _ _)).val := by
          rw [simplicialOvercategoryHomEquiv_restrict]
          congr 1
        exact hLHS.trans (hcond_L.symm.trans (hcond_val.trans (hcond_R.trans hRHS.symm))))
  have sq' : CommSq u' (SSet.boundary n).ι
      (simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f'
        (snd spaces.{u} (nerve IndexPoset.{u}))) v' := by
    refine ⟨?_⟩
    apply pullback.hom_ext
    · dsimp only [v']
      simp only [Category.assoc, simplicialOvercategoryRelativeComparison_fst, pullback.lift_fst]
      apply (simplicialOvercategoryHomEquiv _ (∂Δ[n] : SSet.{u + 1})).injective
      apply Subtype.ext
      have hsq := congrArg (· ≫ pullback.fst _ _) sq.w
      simp only [Category.assoc, simplicialOvercategoryRelativeComparison_fst] at hsq
      have hL : (simplicialOvercategoryHomEquiv _ (∂Δ[n] : SSet.{u + 1})
          (u' ≫ simplicialOvercategoryRestrict (p := f') (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f')
            (SSet.stdSimplex.δ (0 : Fin 2)) rfl)).val =
          simplicialJoinBifunctor.map (𝟙 (∂Δ[n] : SSet.{u + 1}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
            (simplicialOvercategoryHomEquiv f (∂Δ[n] : SSet.{u + 1}) u).val ≫
              inhabitedBridgeTotalSubcomplex.{u}.ι := by
        rw [simplicialOvercategoryHomEquiv_restrict]
        exact congrArg _ (simplicialOvercategoryHomEquiv_postcomp f
          inhabitedBridgeTotalSubcomplex.{u}.ι u)
      have hR : (simplicialOvercategoryHomEquiv _ (∂Δ[n] : SSet.{u + 1})
          ((SSet.boundary n).ι ≫ v ≫ pullback.fst _ _ ≫
            simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
              inhabitedBridgeTotalSubcomplex.{u}.ι ≫
            eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)))).val =
          simplicialJoinBifunctor.map (𝟙 (∂Δ[n] : SSet.{u + 1}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
            (simplicialOvercategoryHomEquiv f (∂Δ[n] : SSet.{u + 1}) u).val ≫
              inhabitedBridgeTotalSubcomplex.{u}.ι := by
        have h' : (SSet.boundary n).ι ≫ v ≫ pullback.fst _ _ ≫
            simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
              inhabitedBridgeTotalSubcomplex.{u}.ι ≫
            eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)) =
          ((SSet.boundary n).ι ≫ v ≫ pullback.fst _ _) ≫
            simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
              inhabitedBridgeTotalSubcomplex.{u}.ι ≫
            eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)) := by
          simp only [Category.assoc]
        rw [h', simplicialOvercategoryHomEquiv_comp_eqToHom
          (Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)) f inhabitedBridgeTotalSubcomplex.{u}.ι),
          simplicialOvercategoryHomEquiv_postcomp, ← hsq,
          simplicialOvercategoryHomEquiv_restrict, Category.assoc]
      exact hL.trans hR.symm
    · dsimp only [v']
      simp only [Category.assoc, simplicialOvercategoryRelativeComparison_snd, pullback.lift_snd]
      apply (simplicialOvercategoryHomEquiv _ (∂Δ[n] : SSet.{u + 1})).injective
      apply Subtype.ext
      have hsq := congrArg (· ≫ pullback.snd _ _) sq.w
      simp only [Category.assoc, simplicialOvercategoryRelativeComparison_snd] at hsq
      have hL : (simplicialOvercategoryHomEquiv _ (∂Δ[n] : SSet.{u + 1})
          (u' ≫ simplicialOvercategoryPostcomp f' (snd spaces.{u} (nerve IndexPoset.{u})))).val =
          (simplicialOvercategoryHomEquiv f (∂Δ[n] : SSet.{u + 1}) u).val ≫
            inhabitedBridgeProj.{u} := by
        rw [simplicialOvercategoryHomEquiv_postcomp]
        dsimp only [u']
        rw [simplicialOvercategoryHomEquiv_postcomp, Category.assoc]
        rfl
      have hR : (simplicialOvercategoryHomEquiv _ (∂Δ[n] : SSet.{u + 1})
          ((SSet.boundary n).ι ≫ v ≫ pullback.snd _ _ ≫ castSnd)).val =
          (simplicialOvercategoryHomEquiv f (∂Δ[n] : SSet.{u + 1}) u).val ≫
            inhabitedBridgeProj.{u} := by
        have h' : (SSet.boundary n).ι ≫ v ≫ pullback.snd _ _ ≫ castSnd =
            ((SSet.boundary n).ι ≫ v) ≫ pullback.snd _ _ ≫ castSnd := by
          simp only [Category.assoc]
        rw [h', simplicialOvercategoryHomEquiv_comp_eqToHom hfp]
        have hsq' : ((SSet.boundary n).ι ≫ v) ≫ pullback.snd _ _ =
            u ≫ simplicialOvercategoryPostcomp f inhabitedBridgeProj.{u} := by
          simpa only [Category.assoc] using hsq.symm
        rw [hsq', simplicialOvercategoryHomEquiv_postcomp]
      exact hL.trans hR.symm
  have : HasLiftingProperty (SSet.boundary n).ι
      (simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f'
        (snd spaces.{u} (nerve IndexPoset.{u}))) :=
    hCartAmb (SSet.boundary n).ι (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
  obtain ⟨⟨l', hl'_top, hl'_bot⟩⟩ := (HasLiftingProperty.sq_hasLift sq').exists_lift
  let H' : simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1] ⟶ spaces.{u} ⊗ nerve IndexPoset.{u} :=
    (simplicialOvercategoryHomEquiv f' (Δ[n] : SSet.{u + 1}) l').val
  have hH'_inr : simplicialJoinInr (Δ[n] : SSet.{u + 1}) Δ[1] ≫ H' = f' :=
    (simplicialOvercategoryHomEquiv f' (Δ[n] : SSet.{u + 1}) l').property
  have hH'_res : simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
      H' = (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (Δ[n] : SSet.{u + 1})
        (v ≫ pullback.fst _ _)).val ≫ inhabitedBridgeTotalSubcomplex.{u}.ι := by
    have h1 := (simplicialOvercategoryRelativeComparison_homEquiv
      (SSet.stdSimplex.δ (0 : Fin 2)) f' (snd spaces.{u} (nerve IndexPoset.{u})) l').1
    have hl'1 : l' ≫ simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f'
        (snd spaces.{u} (nerve IndexPoset.{u})) ≫ pullback.fst _ _ =
        (v ≫ pullback.fst _ _) ≫
          simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
            inhabitedBridgeTotalSubcomplex.{u}.ι ≫
          eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)) := by
      calc l' ≫ simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f'
            (snd spaces.{u} (nerve IndexPoset.{u})) ≫ pullback.fst _ _
          = (l' ≫ simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f'
              (snd spaces.{u} (nerve IndexPoset.{u}))) ≫ pullback.fst _ _ :=
            (Category.assoc _ _ _).symm
        _ = v' ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) hl'_bot
        _ = _ := by
          dsimp only [v']
          exact (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
    rw [hl'1] at h1
    have h2 : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
        ((v ≫ pullback.fst _ _) ≫
          simplicialOvercategoryPostcomp (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
            inhabitedBridgeTotalSubcomplex.{u}.ι ≫
          eqToHom (congrArg simplicialOvercategory (Category.assoc _ _ _)))).val =
        (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f) (Δ[n] : SSet.{u + 1})
          (v ≫ pullback.fst _ _)).val ≫ inhabitedBridgeTotalSubcomplex.{u}.ι := by
      rw [simplicialOvercategoryHomEquiv_comp_eqToHom
        (Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)) f inhabitedBridgeTotalSubcomplex.{u}.ι),
        simplicialOvercategoryHomEquiv_postcomp]
    exact h1.symm.trans h2
  -- Every simplex of `Δ[n] ⋆ Δ[1]` lands in `inhabitedBridgeTotalSubcomplex` under `H'`.
  have hH'_mem : ∀ (d : SimplexCategoryᵒᵖ) (σ : (simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1]).obj d),
      H'.app d σ ∈ inhabitedBridgeTotalSubcomplex.{u}.obj d := by
    intro d σ a b ha hb
    have hab : a ≤ b := le_of_lt (indexPoset_lt_of_zero_one (projIdx (H'.app d σ)) ha hb)
    let α : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkHom ⟨fun t ↦ if t = 0 then a else b, by
      intro t₁ t₂ ht
      fin_cases t₁ <;> fin_cases t₂
      · exact le_rfl
      · exact hab
      · exact absurd ht (by decide)
      · exact le_rfl⟩
    let τ : (simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1]) _⦋1⦌ :=
      (simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1]).map α.op σ
    let cIso := concreteJoinIso (Δ[n] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})
    rcases concreteJoin_edge_cases (cIso.hom.app (op ⦋1⦌) τ) with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hτ_inl : (simplicialJoinInl (Δ[n] : SSet.{u + 1}) Δ[1]).app (op ⦋1⦌) x = τ := by
        have h1 : cIso.hom.app (op ⦋1⦌) ((simplicialJoinInl (Δ[n] : SSet.{u + 1}) Δ[1]).app (op ⦋1⦌) x) =
            cIso.hom.app (op ⦋1⦌) τ := by
          change (simplicialJoinInl (Δ[n] : SSet.{u + 1}) Δ[1] ≫ concreteJoinComparison _ _).app _ x = _
          rw [simplicialJoinInl_concreteJoinComparison]
          exact hx
        exact ((isIso_iff_bijective (cIso.hom.app (op ⦋1⦌))).1 inferInstance).1 h1
      have hinl_fac : simplicialJoinInl (Δ[n] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) =
          simplicialJoinInl (Δ[n] : SSet.{u + 1}) Δ[0] ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) := by
        rw [simplicialJoinInl_naturality, Category.id_comp]
      have hHτ : H'.app (op ⦋1⦌) τ =
          inhabitedBridgeTotalSubcomplex.{u}.ι.app (op ⦋1⦌)
            (((simplicialJoinInl (Δ[n] : SSet.{u + 1}) Δ[0] ≫
              (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
                (Δ[n] : SSet.{u + 1}) (v ≫ pullback.fst _ _)).val).app (op ⦋1⦌)) x) := by
        rw [← hτ_inl, hinl_fac]
        change (simplicialJoinInl (Δ[n] : SSet.{u + 1}) Δ[0] ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H').app _ x = _
        rw [hH'_res]
        rfl
      have hmemτ : H'.app (op ⦋1⦌) τ ∈ inhabitedBridgeTotalSubcomplex.{u}.obj (op ⦋1⦌) := by
        rw [hHτ]
        exact (((simplicialJoinInl (Δ[n] : SSet.{u + 1}) Δ[0] ≫
          (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
            (Δ[n] : SSet.{u + 1}) (v ≫ pullback.fst _ _)).val).app (op ⦋1⦌)) x).property
      have hnat : H'.app (op ⦋1⦌) τ =
          (spaces.{u} ⊗ nerve IndexPoset.{u}).map α.op (H'.app d σ) :=
        NatTrans.naturality_apply H' α.op σ
      rw [hnat] at hmemτ
      have hpt := hmemτ 0 1 (by rw [projIdx_map]; exact ha) (by rw [projIdx_map]; exact hb)
      rw [projSpace_map] at hpt
      exact hpt
    · have hτ_tgt : (simplicialJoinInr (Δ[n] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌) y =
          (simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1]).δ 0 τ := by
        have h1 : cIso.hom.app (op ⦋0⦌) ((simplicialJoinInr (Δ[n] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌) y) =
            cIso.hom.app (op ⦋0⦌) ((simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1]).δ 0 τ) := by
          change (simplicialJoinInr (Δ[n] : SSet.{u + 1}) Δ[1] ≫ concreteJoinComparison _ _).app _ y = _
          rw [simplicialJoinInr_concreteJoinComparison, hy]
          exact (NatTrans.naturality_apply cIso.hom (SimplexCategory.δ (n := 0) 0).op τ).symm
        exact ((isIso_iff_bijective (cIso.hom.app (op ⦋0⦌))).1 inferInstance).1 h1
      have hH_tgt : H'.app (op ⦋0⦌) ((simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1]).δ 0 τ) =
          f'.app (op ⦋0⦌) y := by
        rw [← hτ_tgt]
        exact ConcreteCategory.congr_hom (congr_app hH'_inr (op ⦋0⦌)) y
      have hnat1 : H'.app (op ⦋0⦌) ((simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1]).δ 0 τ) =
          (spaces.{u} ⊗ nerve IndexPoset.{u}).map (SimplexCategory.δ (n := 0) 0 ≫ α).op
            (H'.app d σ) := by
        refine (NatTrans.naturality_apply H' (SimplexCategory.δ (n := 0) 0).op τ).trans ?_
        rw [NatTrans.naturality_apply H' α.op σ]
        exact (Functor.map_comp_apply (spaces.{u} ⊗ nerve IndexPoset.{u}) α.op
          (SimplexCategory.δ (n := 0) 0).op (H'.app d σ)).symm
      have hfst_eq : spaceObjAt (projSpace (H'.app d σ)) b = K := by
        have hcomp := congrArg (fun p ↦ (projSpace p).obj ⟨⟨0⟩⟩) (hnat1.symm.trans hH_tgt)
        rw [projSpace_map, hf', projSpace_lift] at hcomp
        exact hcomp
      rw [hfst_eq]
      exact hK
  let H : simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[1] ⟶ inhabitedBridgeTotal.{u} :=
    liftToTotal H' hH'_mem
  have hH_inr : simplicialJoinInr (Δ[n] : SSet.{u + 1}) Δ[1] ≫ H = f := by
    rw [← cancel_mono inhabitedBridgeTotalSubcomplex.{u}.ι, Category.assoc, liftToTotal_comp_ι]
    exact hH'_inr
  let l : (Δ[n] : SSet.{u + 1}) ⟶ simplicialOvercategory f :=
    (simplicialOvercategoryHomEquiv f (Δ[n] : SSet.{u + 1})).symm ⟨H, hH_inr⟩
  have hl_post : l ≫ simplicialOvercategoryPostcomp f inhabitedBridgeTotalSubcomplex.{u}.ι = l' := by
    apply (simplicialOvercategoryHomEquiv f' (Δ[n] : SSet.{u + 1})).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, Equiv.apply_symm_apply]
    exact liftToTotal_comp_ι H' hH'_mem
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv f (∂Δ[n] : SSet.{u + 1})).injective
    apply Subtype.ext
    rw [← cancel_mono inhabitedBridgeTotalSubcomplex.{u}.ι]
    have hcomp : ((SSet.boundary n).ι ≫ l) ≫
        simplicialOvercategoryPostcomp f inhabitedBridgeTotalSubcomplex.{u}.ι = u' :=
      (Category.assoc _ _ _).trans ((congrArg ((SSet.boundary n).ι ≫ ·) hl_post).trans hl'_top)
    have h1 := congrArg (fun m ↦ (simplicialOvercategoryHomEquiv f' (∂Δ[n] : SSet.{u + 1}) m).val)
      hcomp
    rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_postcomp] at h1
    exact h1
  · apply pullback.hom_ext
    · rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst]
      apply (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})).injective
      apply Subtype.ext
      rw [← cancel_mono inhabitedBridgeTotalSubcomplex.{u}.ι]
      have hL : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
          (l ≫ simplicialOvercategoryRestrict (p := f) (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ f)
            (SSet.stdSimplex.δ (0 : Fin 2)) rfl)).val ≫ inhabitedBridgeTotalSubcomplex.{u}.ι =
          simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
            H' := by
        rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply, Category.assoc]
        exact congrArg _ (liftToTotal_comp_ι H' hH'_mem)
      exact hL.trans hH'_res
    · refine (Category.assoc _ _ _).trans ?_
      rw [simplicialOvercategoryRelativeComparison_snd]
      apply (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})).injective
      apply Subtype.ext
      have hL : (simplicialOvercategoryHomEquiv (f ≫ inhabitedBridgeProj.{u}) (Δ[n] : SSet.{u + 1})
          (l ≫ simplicialOvercategoryPostcomp f inhabitedBridgeProj.{u})).val =
          H' ≫ snd spaces.{u} (nerve IndexPoset.{u}) := by
        rw [simplicialOvercategoryHomEquiv_postcomp, Equiv.apply_symm_apply, inhabitedBridgeProj,
          ← Category.assoc]
        exact congrArg (· ≫ snd spaces.{u} (nerve IndexPoset.{u})) (liftToTotal_comp_ι H' hH'_mem)
      have h2 := (simplicialOvercategoryRelativeComparison_homEquiv
        (SSet.stdSimplex.δ (0 : Fin 2)) f' (snd spaces.{u} (nerve IndexPoset.{u})) l').2
      have hl'2 : l' ≫ simplicialOvercategoryRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f'
          (snd spaces.{u} (nerve IndexPoset.{u})) ≫ pullback.snd _ _ =
          v ≫ pullback.snd _ _ ≫ castSnd :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.snd _ _) hl'_bot).trans (pullback.lift_snd _ _ _))
      rw [hl'2] at h2
      have h3 : (simplicialOvercategoryHomEquiv _ (Δ[n] : SSet.{u + 1})
          (v ≫ pullback.snd _ _ ≫ castSnd)).val =
          (simplicialOvercategoryHomEquiv (f ≫ inhabitedBridgeProj.{u}) (Δ[n] : SSet.{u + 1})
            (v ≫ pullback.snd _ _)).val :=
        simplicialOvercategoryHomEquiv_comp_eqToHom hfp v (pullback.snd _ _)
      exact hL.trans (h2.symm.trans h3)

/-- For every inhabited Kan complex `K`, `constBridgeSectionVertex K hK` is a Cartesian section. -/
theorem mem_cartesianSections_constBridge (K : KanCat.{u}) (hK : HasPoint K) :
    constBridgeSectionVertex K hK ∈
      (cartesianSections inhabitedBridgeProj.{u}).obj (op ⦋0⦌) := by
  rw [mem_cartesianSections_vertex]
  intro e
  have hv : (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))
      (constBridgeSectionVertex K hK)).val = constBridgeMap K hK := by
    dsimp only [constBridgeSectionVertex]
    rw [Equiv.apply_symm_apply]
  rw [hv]
  exact isCartesianEdge_constBridge K hK e

/-- The Cartesian section vertex for an inhabited Kan complex `K`. -/
def constBridgeCartesianVertex (K : KanCat.{u}) (hK : HasPoint K) :
    (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨constBridgeSectionVertex K hK, mem_cartesianSections_constBridge K hK⟩

/-- The constant identity bridge at the one-point space. -/
abbrev pointBridgeVertex : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌ :=
  constBridgeCartesianVertex onePointSpace.{u} ⟨PUnit.unit⟩

/-- The constant identity bridge at the discrete two-point space `Bool`. -/
abbrev boolBridgeVertex : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌ :=
  constBridgeCartesianVertex (discreteKan (ULift.{u} Bool)) ⟨ULift.up false⟩

/-- The functor `π_* : Δ⁰ ⟶ Y` selecting `pointBridgeVertex`. -/
abbrev pointBridgeFunctor :
    (Δ[0] : SSet.{u + 1}) ⟶ (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) :=
  SSet.const pointBridgeVertex.{u}

/-! ### Geometric evaluations from the trivial ∞-topos -/

private theorem sectionSpaceHomEquiv_yoneda_val {B X Y : SSet.{u + 1}} (p : X ⟶ Y) (g : B ⟶ Y)
    (v : (sectionSpace p g) _⦋0⦌) :
    (sectionSpaceHomEquiv p g Δ[0] (SSet.yonedaEquiv.symm v)).val =
      fst B Δ[0] ≫ (strictSectionVertexEquiv p g v).val := by
  have h1 : fst B Δ[0] ≫ lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) = 𝟙 (B ⊗ Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : (strictSectionVertexEquiv p g v).val =
      lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
        (sectionSpaceHomEquiv p g Δ[0] (SSet.yonedaEquiv.symm v)).val := by
    have hp := strictSectionVertexEquiv_parameter p g (SSet.yonedaEquiv.symm v)
      (stdSimplex.obj₀Equiv.symm 0)
    have hv : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
      have hconst : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      calc (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
          = (SSet.yonedaEquiv.symm v).app (op ⦋0⦌)
              (SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) := by
            rw [SSet.yonedaEquiv_const]
        _ = SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫
              SSet.yonedaEquiv.symm v) := (SSet.yonedaEquiv_comp _ _).symm
        _ = v := by rw [hconst, Category.id_comp, Equiv.apply_symm_apply]
    rw [hv] at hp
    refine hp.trans ?_
    rw [PointwiseKanExtension.sectionSpaceParameterFamily_eq, ← Category.assoc]
    congr 1
  rw [h2, ← Category.assoc, h1, Category.id_comp]

/-- Evaluating any constant Cartesian bridge `constBridgeCartesianVertex K hK` at either vertex
`α ∈ [1]` and passing through the fiber isomorphism `X_α ≅ spaces` recovers `SSet.const K`. -/
theorem constBridgeCartesianVertex_evaluation_comp_fiberIso (K : KanCat.{u}) (hK : HasPoint K)
    (α : IndexPoset.{u}) :
    SSet.const (X := (Δ[0] : SSet.{u + 1})) (constBridgeCartesianVertex K hK) ≫
      cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex α) ≫
      (inhabitedBridgeFiberIso.{u} α).hom =
      SSet.const (spaces.ofKan K) := by
  change (SSet.const (constBridgeCartesianVertex K hK) ≫
        (cartesianSections inhabitedBridgeProj.{u}).ι) ≫
      strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex α) ≫
      pullback.fst _ _ ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst spaces.{u} _ = _
  rw [comp_strictFiberSectionEvaluation_fst_assoc]
  have hsec : (sectionSpaceHomEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) Δ[0]
      (SSet.const (constBridgeCartesianVertex K hK) ≫
        (cartesianSections inhabitedBridgeProj.{u}).ι)).val =
      fst (nerve IndexPoset.{u}) Δ[0] ≫ constBridgeMap K hK := by
    have hpt : SSet.const (constBridgeCartesianVertex K hK) ≫
          (cartesianSections inhabitedBridgeProj.{u}).ι =
        SSet.yonedaEquiv.symm (constBridgeSectionVertex K hK) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      rfl
    rw [hpt, sectionSpaceHomEquiv_yoneda_val]
    have hval := congrArg Subtype.val
      (Equiv.apply_symm_apply (strictSectionVertexEquiv inhabitedBridgeProj.{u}
        (𝟙 (nerve IndexPoset.{u})))
        ⟨constBridgeMap K hK, constBridgeMap_comp_proj K hK⟩)
    exact congrArg (fst (nerve IndexPoset.{u}) Δ[0] ≫ ·) hval
  have hl : constBridgeMap K hK ≫ inhabitedBridgeTotalSubcomplex.{u}.ι =
      lift (SSet.const (spaces.ofKan K)) (𝟙 (nerve IndexPoset.{u})) :=
    liftToTotal_comp_ι _ _
  rw [hsec, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
    ← Category.assoc (constBridgeMap _ _), hl, CartesianMonoidalCategory.lift_fst, SSet.comp_const]

/-- Evaluating `pointBridgeFunctor` at either vertex `α ∈ [1]` and passing through the fiber
isomorphism `X_α ≅ spaces` recovers `trivialToposTerminalMorphism.pushforward` on the nose. -/
theorem pointBridgeFunctor_evaluation_comp_fiberIso (α : IndexPoset.{u}) :
    pointBridgeFunctor.{u} ≫
      cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex α) ≫
      (inhabitedBridgeFiberIso.{u} α).hom =
      trivialToposTerminalMorphism.{u}.pushforward :=
  constBridgeCartesianVertex_evaluation_comp_fiberIso onePointSpace.{u} ⟨PUnit.unit⟩ α

/-- For every `α ∈ [1]`, the composite `Δ⁰ ⟶ Y ⟶ X_α` is the pushforward of a geometric morphism
of ∞-topoi. -/
theorem exists_geometricMorphism_pointBridgeFunctor_evaluation (α : IndexPoset.{u}) :
    ∃ g : GeometricMorphism.{u, u + 1} (Δ[0] : SSet.{u + 1})
        (pullback inhabitedBridgeProj.{u}
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
      g.pushforward =
        pointBridgeFunctor.{u} ≫
          cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex α) := by
  obtain ⟨e, he, -, -⟩ := exists_geometricMorphism_of_equivalence
    isInfinityTopos_spaces.{u} (isInfinityTopos_inhabitedBridgeFiber.{u} α)
    (categoricalEquivalences.of_isIso (inhabitedBridgeFiberIso.{u} α).inv)
  refine ⟨trivialToposTerminalMorphism.{u}.comp e, ?_⟩
  change trivialToposTerminalMorphism.{u}.pushforward ≫ e.pushforward = _
  rw [he, ← pointBridgeFunctor_evaluation_comp_fiberIso α, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-! ### Two distinct morphisms from any section to `boolBridgeVertex` -/

/-- The constant map `X ⟶ discreteKan (ULift Bool)` at `b : Bool`. -/
private def constBoolKan (b : Bool) (X : KanCat.{u}) : X ⟶ discreteKan (ULift.{u} Bool) :=
  ObjectProperty.homMk
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ ULift.up b
      naturality := fun _ _ _ ↦ rfl }

/-- The unique map `X ⟶ onePointSpace`. -/
private def toOnePointKan (X : KanCat.{u}) : X ⟶ onePointSpace.{u} :=
  ObjectProperty.homMk
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit
      naturality := fun _ _ _ ↦ rfl }

/-- The point `b : Bool` inside `discreteKan (ULift Bool)`. -/
private def boolPointKan (b : Bool) : onePointSpace.{u} ⟶ discreteKan (ULift.{u} Bool) :=
  constBoolKan b onePointSpace.{u}

private theorem constBoolKan_eq_comp (b : Bool) (X : KanCat.{u}) :
    constBoolKan b X = toOnePointKan X ≫ boolPointKan b := by
  apply ObjectProperty.hom_ext
  ext n x
  rfl

private theorem to_sHom_onePointSpace_eq {X : KanCat.{u}} {Z : SSet.{u}}
    (f g : Z ⟶ (X ⟶[SSet.{u}] onePointSpace.{u})) : f = g :=
  ((ihom.adjunction X.obj).homEquiv Z onePointSpace.{u}.obj).symm.injective (by
    ext n x
    rfl)

private theorem eComp_constBoolKan (b : Bool) (X Y : KanCat.{u}) {A B : SSet.{u}}
    (f : A ⟶ (X ⟶[SSet.{u}] Y)) (g : B ⟶ 𝟙_ SSet.{u}) :
    (f ⊗ₘ (g ≫ eHomEquiv SSet.{u} (constBoolKan b Y))) ≫
        eComp SSet.{u} X Y (discreteKan (ULift.{u} Bool)) =
      toUnit (A ⊗ B) ≫ eHomEquiv SSet.{u} (constBoolKan b X) := by
  rw [constBoolKan_eq_comp b Y, constBoolKan_eq_comp b X, eHomEquiv_comp, eHomEquiv_comp,
    MonoidalCategory.unitors_inv_equal]
  have hρ : g ≫ (ρ_ (𝟙_ SSet.{u})).inv = (ρ_ B).inv ≫ (g ⊗ₘ 𝟙 (𝟙_ SSet.{u})) := by
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_inv_naturality]
  have hassoc : (𝟙 (X ⟶[SSet.{u}] Y) ⊗ₘ eComp SSet.{u} Y onePointSpace.{u}
      (discreteKan (ULift.{u} Bool))) ≫
      eComp SSet.{u} X Y (discreteKan (ULift.{u} Bool)) =
    (α_ _ _ _).inv ≫ (eComp SSet.{u} X Y onePointSpace.{u} ⊗ₘ 𝟙 _) ≫
      eComp SSet.{u} X onePointSpace.{u} (discreteKan (ULift.{u} Bool)) := by
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact (e_assoc SSet.{u} X Y onePointSpace.{u} (discreteKan (ULift.{u} Bool))).symm
  have h1 : (f ⊗ₘ (g ≫ (ρ_ (𝟙_ SSet.{u})).inv ≫
      (eHomEquiv SSet.{u} (toOnePointKan Y) ⊗ₘ eHomEquiv SSet.{u} (boolPointKan b)) ≫
      eComp SSet.{u} Y onePointSpace.{u} (discreteKan (ULift.{u} Bool)))) ≫
      eComp SSet.{u} X Y (discreteKan (ULift.{u} Bool)) =
    (ρ_ (A ⊗ B)).inv ≫
      (((f ⊗ₘ (g ≫ eHomEquiv SSet.{u} (toOnePointKan Y))) ≫
        eComp SSet.{u} X Y onePointSpace.{u}) ⊗ₘ eHomEquiv SSet.{u} (boolPointKan b)) ≫
      eComp SSet.{u} X onePointSpace.{u} (discreteKan (ULift.{u} Bool)) := by
    have hinner : g ≫ (ρ_ (𝟙_ SSet.{u})).inv ≫
        (eHomEquiv SSet.{u} (toOnePointKan Y) ⊗ₘ eHomEquiv SSet.{u} (boolPointKan b)) ≫
        eComp SSet.{u} Y onePointSpace.{u} (discreteKan (ULift.{u} Bool)) =
      (ρ_ B).inv ≫
        ((g ≫ eHomEquiv SSet.{u} (toOnePointKan Y)) ⊗ₘ eHomEquiv SSet.{u} (boolPointKan b)) ≫
        eComp SSet.{u} Y onePointSpace.{u} (discreteKan (ULift.{u} Bool)) := by
      rw [← Category.assoc, hρ, Category.assoc]
      congr 1
    rw [hinner]
    have hsplit : (f ⊗ₘ ((ρ_ B).inv ≫
        ((g ≫ eHomEquiv SSet.{u} (toOnePointKan Y)) ⊗ₘ eHomEquiv SSet.{u} (boolPointKan b)) ≫
        eComp SSet.{u} Y onePointSpace.{u} (discreteKan (ULift.{u} Bool)))) =
      (𝟙 A ⊗ₘ (ρ_ B).inv) ≫
        (f ⊗ₘ ((g ≫ eHomEquiv SSet.{u} (toOnePointKan Y)) ⊗ₘ
          eHomEquiv SSet.{u} (boolPointKan b))) ≫
        (𝟙 (X ⟶[SSet.{u}] Y) ⊗ₘ eComp SSet.{u} Y onePointSpace.{u}
          (discreteKan (ULift.{u} Bool))) := by
      symm
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    rw [hsplit, Category.assoc, Category.assoc, hassoc,
      MonoidalCategory.associator_inv_naturality_assoc]
    have hmid : ((f ⊗ₘ g ≫ eHomEquiv SSet.{u} (toOnePointKan Y)) ⊗ₘ
          eHomEquiv SSet.{u} (boolPointKan b)) ≫
        (eComp SSet.{u} X Y onePointSpace.{u} ⊗ₘ
          𝟙 (onePointSpace.{u} ⟶[SSet.{u}] discreteKan (ULift.{u} Bool))) ≫
        eComp SSet.{u} X onePointSpace.{u} (discreteKan (ULift.{u} Bool)) =
      (((f ⊗ₘ g ≫ eHomEquiv SSet.{u} (toOnePointKan Y)) ≫ eComp SSet.{u} X Y onePointSpace.{u}) ⊗ₘ
        eHomEquiv SSet.{u} (boolPointKan b)) ≫
        eComp SSet.{u} X onePointSpace.{u} (discreteKan (ULift.{u} Bool)) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [hmid, ← Category.assoc]
    congr 1
  rw [h1]
  have huniq : (f ⊗ₘ (g ≫ eHomEquiv SSet.{u} (toOnePointKan Y))) ≫
      eComp SSet.{u} X Y onePointSpace.{u} =
      toUnit (A ⊗ B) ≫ eHomEquiv SSet.{u} (toOnePointKan X) :=
    to_sHom_onePointSpace_eq _ _
  rw [huniq]
  have hfin : (ρ_ (A ⊗ B)).inv ≫
      ((toUnit (A ⊗ B) ≫ eHomEquiv SSet.{u} (toOnePointKan X)) ⊗ₘ
        eHomEquiv SSet.{u} (boolPointKan b)) =
    toUnit (A ⊗ B) ≫ (ρ_ (𝟙_ SSet.{u})).inv ≫
      (eHomEquiv SSet.{u} (toOnePointKan X) ⊗ₘ eHomEquiv SSet.{u} (boolPointKan b)) := by
    have hnat : toUnit (A ⊗ B) ≫ (ρ_ (𝟙_ SSet.{u})).inv =
        (ρ_ (A ⊗ B)).inv ≫ (toUnit (A ⊗ B) ⊗ₘ 𝟙 (𝟙_ SSet.{u})) := by
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_inv_naturality]
    rw [← Category.assoc, hnat, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rw [← Category.assoc, hfin, Category.assoc, Category.assoc]

private theorem eq_of_downward_thickening {n : ℕ}
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (h : j.as < i.as)
    {Z : SSet.{u}} (f g : (i ⟶[SSet.{u}] j) ⟶ Z) : f = g := by
  ext d x
  exact (not_le_of_gt h (SimplicialThickening.Path.le
    (show SimplicialThickening.Path i.as j.as from x.obj 0))).elim

private theorem eq_of_downward_thickening_prod {n : ℕ}
    {i j k : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (h : j.as < i.as ∨ k.as < j.as)
    {Z : SSet.{u}} (f g : (i ⟶[SSet.{u}] j) ⊗ (j ⟶[SSet.{u}] k) ⟶ Z) : f = g := by
  ext d x
  rcases h with hij | hjk
  · exact (not_le_of_gt hij (SimplicialThickening.Path.le
      (show SimplicialThickening.Path i.as j.as from x.1.obj 0))).elim
  · exact (not_le_of_gt hjk (SimplicialThickening.Path.le
      (show SimplicialThickening.Path j.as k.as from x.2.obj 0))).elim

private def constBoolObj {n : ℕ}
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u})
    (φ : Fin (n + 1) →o Fin 2)
    (i : SimplicialThickening (ULift.{u} (Fin (n + 1)))) : KanCat.{u} :=
  if φ i.as.down = 0 then G.obj i else discreteKan (ULift.{u} Bool)

private theorem downward_of_one_zero {n : ℕ} (φ : Fin (n + 1) →o Fin 2)
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (hi : φ i.as.down ≠ 0) (hj : φ j.as.down = 0) : j.as < i.as := by
  have hlt : j.as.down < i.as.down := by
    by_contra hle
    have hmono := φ.monotone (not_lt.1 hle)
    have h1 : φ i.as.down = 1 := by
      generalize φ i.as.down = t at hi ⊢
      fin_cases t
      · exact (hi rfl).elim
      · rfl
    rw [h1, hj] at hmono
    exact absurd hmono (by decide)
  exact ULift.up_lt.2 hlt

private def constBoolMap {n : ℕ} (b : Bool)
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u})
    (φ : Fin (n + 1) →o Fin 2)
    (i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    (i ⟶[SSet.{u}] j) ⟶ (constBoolObj G φ i ⟶[SSet.{u}] constBoolObj G φ j) :=
  if hi : φ i.as.down = 0 then
    if hj : φ j.as.down = 0 then
      G.map i j ≫ eqToHom (by simp [constBoolObj, hi, hj])
    else
      toUnit _ ≫ eHomEquiv SSet.{u} (constBoolKan b (G.obj i)) ≫
        eqToHom (by simp [constBoolObj, hi, hj])
  else
    if hj : φ j.as.down = 0 then
      (simplicialThickening_isInitial_of_lt i j (downward_of_one_zero φ hi hj)).to _
    else
      toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 (discreteKan (ULift.{u} Bool))) ≫
        eqToHom (by simp [constBoolObj, hi, hj])

private theorem eComp_eqToHom {X X' Y Y' Z Z' : KanCat.{u}}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    (eqToHom (by rw [hX, hY]) ⊗ₘ eqToHom (by rw [hY, hZ])) ≫ eComp SSet.{u} X' Y' Z' =
      eComp SSet.{u} X Y Z ≫ eqToHom (by rw [hX, hZ]) := by
  subst hX hY hZ
  simp

private theorem eId_eqToHom {X Y : KanCat.{u}} (h : X = Y) :
    eId SSet.{u} X ≫ eqToHom (by rw [h]) = eId SSet.{u} Y := by
  subst h
  simp

private def constBoolFunctor {n : ℕ} (b : Bool)
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u})
    (φ : Fin (n + 1) →o Fin 2) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u} where
  obj := constBoolObj G φ
  map := constBoolMap b G φ
  map_id i := by
    by_cases hi : φ i.as.down = 0
    · have ho : constBoolObj G φ i = G.obj i := by simp [constBoolObj, hi]
      simp only [constBoolMap, hi, ↓reduceDIte]
      rw [← Category.assoc, G.map_id i]
      exact eId_eqToHom ho.symm
    · have ho : constBoolObj G φ i = discreteKan (ULift.{u} Bool) := by simp [constBoolObj, hi]
      simp only [constBoolMap, hi, ↓reduceDIte, eHomEquiv_id, comp_toUnit_assoc, toUnit_unit,
        Category.id_comp]
      exact eId_eqToHom ho.symm
  map_comp i j k := by
    by_cases hi : φ i.as.down = 0
    · have hoi : constBoolObj G φ i = G.obj i := by simp [constBoolObj, hi]
      by_cases hj : φ j.as.down = 0
      · have hoj : constBoolObj G φ j = G.obj j := by simp [constBoolObj, hj]
        by_cases hk : φ k.as.down = 0
        · have hok : constBoolObj G φ k = G.obj k := by simp [constBoolObj, hk]
          simp only [constBoolMap, hi, hj, hk, ↓reduceDIte]
          rw [← Category.assoc, G.map_comp i j k, Category.assoc,
            ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
            eComp_eqToHom hoi.symm hoj.symm hok.symm]
        · have hok : constBoolObj G φ k = discreteKan (ULift.{u} Bool) := by
            simp [constBoolObj, hk]
          simp only [constBoolMap, hi, hj, hk, ↓reduceDIte, comp_toUnit_assoc]
          simp_rw [← Category.assoc (toUnit _)]
          rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
            eComp_eqToHom hoi.symm hoj.symm hok.symm, ← Category.assoc]
          exact congrArg (· ≫ eqToHom _)
            (eComp_constBoolKan b (G.obj i) (G.obj j) (G.map i j) (toUnit _)).symm
      · by_cases hk : φ k.as.down = 0
        · exact eq_of_downward_thickening_prod (Or.inr (downward_of_one_zero φ hj hk)) _ _
        · have hoj : constBoolObj G φ j = discreteKan (ULift.{u} Bool) := by
            simp [constBoolObj, hj]
          have hok : constBoolObj G φ k = discreteKan (ULift.{u} Bool) := by
            simp [constBoolObj, hk]
          simp only [constBoolMap, hi, hj, hk, ↓reduceDIte, comp_toUnit_assoc, eHomEquiv_id]
          simp_rw [← Category.assoc (toUnit _)]
          rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
            eComp_eqToHom hoi.symm hoj.symm hok.symm, ← Category.assoc]
          congr 1
    · by_cases hj : φ j.as.down = 0
      · exact eq_of_downward_thickening_prod (Or.inl (downward_of_one_zero φ hi hj)) _ _
      · by_cases hk : φ k.as.down = 0
        · exact eq_of_downward_thickening_prod (Or.inr (downward_of_one_zero φ hj hk)) _ _
        · have hoi : constBoolObj G φ i = discreteKan (ULift.{u} Bool) := by
            simp [constBoolObj, hi]
          have hoj : constBoolObj G φ j = discreteKan (ULift.{u} Bool) := by
            simp [constBoolObj, hj]
          have hok : constBoolObj G φ k = discreteKan (ULift.{u} Bool) := by
            simp [constBoolObj, hk]
          simp only [constBoolMap, hi, hj, hk, ↓reduceDIte, comp_toUnit_assoc, eHomEquiv_id]
          simp_rw [← Category.assoc (toUnit _)]
          rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
            eComp_eqToHom hoi.symm hoj.symm hok.symm, ← Category.assoc]
          congr 1

private theorem enrichedFunctor_map_eqToHom {C D : Type*} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] {G₁ G₂ : EnrichedFunctor SSet.{u} C D} (h : G₁ = G₂)
    (i j : C) :
    G₁.map i j ≫ eqToHom (by rw [h]) = G₂.map i j := by
  subst h
  simp

private theorem eHomEquiv_constBoolKan_eqToHom (b : Bool) {X Y : KanCat.{u}} (h : X = Y) :
    eHomEquiv SSet.{u} (constBoolKan b X) ≫ eqToHom (by rw [h]) =
      eHomEquiv SSet.{u} (constBoolKan b Y) := by
  subst h
  simp

private theorem assoc_eqToHom_trans {W X Y Z : SSet.{u}}
    (f : W ⟶ X) (h₁ : X = Y) (h₂ : Y = Z) :
    (f ≫ eqToHom h₁) ≫ eqToHom h₂ = f ≫ eqToHom (h₁.trans h₂) := by
  subst h₁ h₂
  simp

private theorem constBoolMap_zero {n : ℕ} (b : Bool)
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u})
    (φ : Fin (n + 1) →o Fin 2) (i j : SimplicialThickening (ULift.{u} (Fin (n + 1))))
    (hi : φ i.as.down = 0) (hj : φ j.as.down = 0) :
    constBoolMap b G φ i j = G.map i j ≫ eqToHom (by simp [constBoolObj, hi, hj]) := by
  simp only [constBoolMap, hi, hj, ↓reduceDIte]

private theorem constBoolMap_zero_one {n : ℕ} (b : Bool)
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u})
    (φ : Fin (n + 1) →o Fin 2) (i j : SimplicialThickening (ULift.{u} (Fin (n + 1))))
    (hi : φ i.as.down = 0) (hj : φ j.as.down ≠ 0) :
    constBoolMap b G φ i j =
      toUnit _ ≫ eHomEquiv SSet.{u} (constBoolKan b (G.obj i)) ≫
        eqToHom (by simp [constBoolObj, hi, hj]) := by
  simp only [constBoolMap, hi, hj, ↓reduceDIte]

private theorem constBoolMap_one {n : ℕ} (b : Bool)
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u})
    (φ : Fin (n + 1) →o Fin 2) (i j : SimplicialThickening (ULift.{u} (Fin (n + 1))))
    (hi : φ i.as.down ≠ 0) (hj : φ j.as.down ≠ 0) :
    constBoolMap b G φ i j =
      toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 (discreteKan (ULift.{u} Bool))) ≫
        eqToHom (by simp [constBoolObj, hi, hj]) := by
  simp only [constBoolMap, hi, hj, ↓reduceDIte]

/-- Given a map `F : K ⟶ spaces` and `b : Bool`, the strict simplicial homotopy
`K × Δ¹ ⟶ spaces` from `F` to the constant functor at `discreteKan (ULift Bool)` whose mixed edges
are the constant maps `constBoolKan b`. -/
private def constBoolHomotopy {K : SSet.{u + 1}} (b : Bool) (F : K ⟶ spaces.{u}) :
    K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} where
  app n := TypeCat.ofHom fun p ↦
    constBoolFunctor b (F.app n ((fst K (Δ[1] : SSet.{u + 1})).app n p))
      (stdSimplex.objEquiv ((snd K (Δ[1] : SSet.{u + 1})).app n p)).toOrderHom
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro p
    let px : K.obj m := (fst K (Δ[1] : SSet.{u + 1})).app m p
    let py : (Δ[1] : SSet.{u + 1}).obj m := (snd K (Δ[1] : SSet.{u + 1})).app m p
    let Fn : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
        KanCat.{u} := F.app n (K.map f px)
    let Fm : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1))))
        KanCat.{u} := F.app m px
    let Fm' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
        KanCat.{u} := spaces.{u}.map f Fm
    have hF : Fn = Fm' :=
      ConcreteCategory.congr_hom (F.naturality f) px
    let φn : Fin (n.unop.len + 1) →o Fin 2 :=
      (stdSimplex.objEquiv ((Δ[1] : SSet.{u + 1}).map f py)).toOrderHom
    let φm : Fin (m.unop.len + 1) →o Fin 2 :=
      (stdSimplex.objEquiv py).toOrderHom
    have hφ : ∀ i : Fin (n.unop.len + 1), φn i = φm (f.unop.toOrderHom i) := fun _ ↦ rfl
    let L : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
        KanCat.{u} := constBoolFunctor b Fn φn
    let R : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
        KanCat.{u} :=
      (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet.{u}
        (constBoolFunctor b Fm φm)
    change L = R
    have hobj_eq : ∀ i, L.obj i = R.obj i := by
      intro i
      change constBoolObj Fn φn i =
        constBoolObj Fm φm ⟨⟨f.unop.toOrderHom i.as.down⟩⟩
      simp only [constBoolObj, hF, hφ]
      rfl
    refine EnrichedFunctor.ext SSet.{u} hobj_eq fun i j ↦ ?_
    have hφi := hφ i.as.down
    have hφj := hφ j.as.down
    let fi : SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1))) :=
      ⟨⟨f.unop.toOrderHom i.as.down⟩⟩
    let fj : SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1))) :=
      ⟨⟨f.unop.toOrderHom j.as.down⟩⟩
    by_cases hi : φm (f.unop.toOrderHom i.as.down) = 0
    · by_cases hj : φm (f.unop.toOrderHom j.as.down) = 0
      · have hmL := constBoolMap_zero b Fn φn i j (hφi.trans hi) (hφj.trans hj)
        have hmR := constBoolMap_zero b Fm φm fi fj hi hj
        have hmap : Fn.map i j ≫ eqToHom (by rw [hF]; rfl) =
            (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).map i j ≫
              Fm.map fi fj :=
          enrichedFunctor_map_eqToHom hF i j
        refine (congrArg (· ≫ eqToHom _) hmL).trans ((assoc_eqToHom_trans _ _ _).trans ?_)
        refine Eq.trans ?_ (congrArg ((SimplicialThickening.functor _).map i j ≫ ·) hmR.symm)
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) hmap)
        exact (assoc_eqToHom_trans (Fn.map i j) _ _).symm
      · have hmL := constBoolMap_zero_one b Fn φn i j (hφi.trans hi)
          (fun h ↦ hj (hφj.symm.trans h))
        have hmR := constBoolMap_zero_one b Fm φm fi fj hi hj
        have hobj : Fn.obj i = Fm.obj fi := by
          rw [hF]
          rfl
        refine (congrArg (· ≫ eqToHom _) hmL).trans ((Category.assoc _ _ _).trans ?_)
        refine Eq.trans ?_ (congrArg ((SimplicialThickening.functor _).map i j ≫ ·) hmR.symm)
        refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (comp_toUnit _))).symm
        refine congrArg (toUnit _ ≫ ·) ((assoc_eqToHom_trans _ _ _).trans ?_)
        refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) (eHomEquiv_constBoolKan_eqToHom b hobj))
        exact (assoc_eqToHom_trans _ _ _).symm
    · by_cases hj : φm (f.unop.toOrderHom j.as.down) = 0
      · exact eq_of_downward_thickening (by
          have hlt : j.as.down < i.as.down := by
            by_contra hle
            have hmono := φm.monotone (f.unop.toOrderHom.monotone (not_lt.1 hle))
            have h1 : φm (f.unop.toOrderHom i.as.down) = 1 := by
              generalize φm (f.unop.toOrderHom i.as.down) = t at hi ⊢
              fin_cases t <;> [exact (hi rfl).elim; rfl]
            rw [h1, hj] at hmono
            exact absurd hmono (by decide)
          exact ULift.up_lt.2 hlt) _ _
      · have hmL := constBoolMap_one b Fn φn i j
          (fun h ↦ hi (hφi.symm.trans h)) (fun h ↦ hj (hφj.symm.trans h))
        have hmR := constBoolMap_one b Fm φm fi fj hi hj
        refine (congrArg (· ≫ eqToHom _) hmL).trans ((Category.assoc _ _ _).trans ?_)
        refine Eq.trans ?_ (congrArg ((SimplicialThickening.functor _).map i j ≫ ·) hmR.symm)
        refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (comp_toUnit _))).symm
        exact congrArg (toUnit _ ≫ ·) (assoc_eqToHom_trans _ _ _)

private theorem constBoolHomotopy_zero {K : SSet.{u + 1}} (b : Bool) (F : K ⟶ spaces.{u}) :
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      constBoolHomotopy b F = F := by
  ext n x
  let Fx : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      KanCat.{u} := F.app n x
  let φ0 : Fin (n.unop.len + 1) →o Fin 2 :=
    (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app n x)).toOrderHom
  have h0 : ∀ t : Fin (n.unop.len + 1), φ0 t = 0 := fun _ ↦ rfl
  let L : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      KanCat.{u} := constBoolFunctor b Fx φ0
  change L = Fx
  have hobj_eq : ∀ i, L.obj i = Fx.obj i := fun _ ↦ rfl
  refine EnrichedFunctor.ext SSet.{u} hobj_eq fun i j ↦ ?_
  have hm := constBoolMap_zero b Fx φ0 i j (h0 i.as.down) (h0 j.as.down)
  exact (congrArg (· ≫ eqToHom _) hm).trans ((assoc_eqToHom_trans _ _ _).trans (by simp))

private theorem constBoolHomotopy_one {K : SSet.{u + 1}} (b : Bool) (F : K ⟶ spaces.{u}) :
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      constBoolHomotopy b F = SSet.const (spaces.ofKan (discreteKan (ULift.{u} Bool))) := by
  ext n x
  let Fx : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      KanCat.{u} := F.app n x
  let φ1 : Fin (n.unop.len + 1) →o Fin 2 :=
    (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app n x)).toOrderHom
  have h1 : ∀ t : Fin (n.unop.len + 1), φ1 t ≠ 0 := fun _ ↦ by
    change (1 : Fin 2) ≠ 0
    decide
  let L : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      KanCat.{u} := constBoolFunctor b Fx φ1
  let R : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      KanCat.{u} :=
    (SSet.const (spaces.ofKan (discreteKan (ULift.{u} Bool)))).app n x
  change L = R
  have hobj_eq : ∀ i, L.obj i = R.obj i := fun _ ↦ rfl
  refine EnrichedFunctor.ext SSet.{u} hobj_eq fun i j ↦ ?_
  have hm := constBoolMap_one b Fx φ1 i j (h1 i.as.down) (h1 j.as.down)
  exact (congrArg (· ≫ eqToHom _) hm).trans
    ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·)
      ((assoc_eqToHom_trans _ _ _).trans
        ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)))))

/-- Restricting `constBoolHomotopy b F` to a vertex `v` of `K` yields the edge of `constBoolKan b`. -/
private theorem constBoolHomotopy_at_vertex {K : SSet.{u + 1}} (b : Bool) (F : K ⟶ spaces.{u})
    (v : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ constBoolHomotopy b F) =
      (spacesEdgeOfHom (constBoolKan b (spaces.vertexEquiv (F.app (op ⦋0⦌) v)))).edge := by
  let G1 : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanCat.{u} :=
    F.app (op ⦋1⦌) (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)
  let G0 : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanCat.{u} :=
    spaces.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (F.app (op ⦋0⦌) v)
  have hnat : G1 = G0 :=
    ConcreteCategory.congr_hom (F.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) v
  let L : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanCat.{u} :=
    constBoolFunctor b G1 OrderHom.id
  let R : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanCat.{u} :=
    (spacesEdgeOfHom (constBoolKan b (spaces.vertexEquiv (F.app (op ⦋0⦌) v)))).edge
  change L = R
  have hobj_eq : ∀ i, L.obj i = R.obj i := by
    intro i
    rcases i with ⟨⟨i⟩⟩
    fin_cases i
    · change constBoolObj G1 OrderHom.id ⟨⟨0⟩⟩ = spaces.vertexEquiv (F.app (op ⦋0⦌) v)
      rw [hnat]
      rfl
    · rfl
  refine EnrichedFunctor.ext SSet.{u} hobj_eq fun i j ↦ ?_
  rcases i with ⟨⟨i⟩⟩
  rcases j with ⟨⟨j⟩⟩
  fin_cases i <;> fin_cases j
  · have hm := constBoolMap_zero b G1 OrderHom.id ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ rfl rfl
    refine (congrArg (· ≫ eqToHom _) hm).trans ((assoc_eqToHom_trans _ _ _).trans ?_)
    have hmap : G1.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫ eqToHom (by rw [hnat]) = G0.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ :=
      enrichedFunctor_map_eqToHom hnat ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
    refine hmap.trans ?_
    have hG := G0.map_id ⟨⟨0⟩⟩
    have hR := R.map_id ⟨⟨0⟩⟩
    ext d x
    have hsub : Subsingleton (((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}]
        ⟨⟨0⟩⟩).obj d) := by
      refine ⟨fun p q ↦ CategoryTheory.Functor.ext (fun x₀ ↦ ?_)
        (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))⟩
      apply SimplicialThickening.hom_ext
      intro t
      have hp : t = ULift.up (0 : Fin 2) ↔ t ∈ (p.obj x₀).I := by
        constructor
        · rintro rfl; exact (p.obj x₀).left
        · intro ht; exact le_antisymm ((p.obj x₀).le_right t ht) ((p.obj x₀).left_le t ht)
      have hq : t = ULift.up (0 : Fin 2) ↔ t ∈ (q.obj x₀).I := by
        constructor
        · rintro rfl; exact (q.obj x₀).left
        · intro ht; exact le_antisymm ((q.obj x₀).le_right t ht) ((q.obj x₀).left_le t ht)
      exact hp.symm.trans hq
    have hpt := ConcreteCategory.congr_hom (congr_app hG d) PUnit.unit
    have hptR := ConcreteCategory.congr_hom (congr_app hR d) PUnit.unit
    have hx : x = (eId SSet.{u} (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))).app d
        PUnit.unit := Subsingleton.elim _ _
    rw [hx]
    exact hpt.trans hptR.symm
  · have hm := constBoolMap_zero_one b G1 OrderHom.id ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ rfl (by decide)
    have hobj : G1.obj ⟨⟨0⟩⟩ = spaces.vertexEquiv (F.app (op ⦋0⦌) v) := by
      rw [hnat]
      rfl
    exact (congrArg (· ≫ eqToHom _) hm).trans
      ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·)
        ((assoc_eqToHom_trans _ _ _).trans (eHomEquiv_constBoolKan_eqToHom b hobj))))
  · exact eq_of_downward_thickening (ULift.up_lt.2 (by decide : (0 : Fin 2) < 1)) _ _
  · have hm := constBoolMap_one b G1 OrderHom.id ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ (by decide) (by decide)
    exact (congrArg (· ≫ eqToHom _) hm).trans
      ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·)
        ((assoc_eqToHom_trans _ _ _).trans
          ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)))))

private theorem sectionSpaceHomEquiv_precomp {B X Y K K' : SSet.{u + 1}} (p : X ⟶ Y) (g : B ⟶ Y)
    (k : K' ⟶ K) (h : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p g K' (k ≫ h)).val =
      (B ◁ k) ≫ (sectionSpaceHomEquiv p g K h).val := by
  change uncurry ((k ≫ h) ≫ pullback.fst _ _) = (B ◁ k) ≫ uncurry (h ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]

/-- Every section of `p : X ⟶ N([1])` has an inhabited value at `1`. -/
theorem hasPoint_eval_idx1 (y : (sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))) _⦋0⦌) :
    HasPoint (spaces.vertexEquiv
      ((inhabitedBridgeFiberIso.{u} idx1).hom.app (op ⦋0⦌)
        ((strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1)).app (op ⦋0⦌) y))) := by
  let s := (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y).val
  have hs : s ≫ inhabitedBridgeProj.{u} = 𝟙 (nerve IndexPoset.{u}) :=
    (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y).property
  let x1 : (spaces.{u} ⊗ nerve IndexPoset.{u}) _⦋1⦌ :=
    SSet.yonedaEquiv (edge01.{u} ≫ s ≫ inhabitedBridgeTotalSubcomplex.{u}.ι)
  have hmem : x1 ∈ inhabitedBridgeTotalSubcomplex.{u}.obj (op ⦋1⦌) := by
    change (inhabitedBridgeTotalSubcomplex.{u}.ι.app (op ⦋1⦌)
      (SSet.yonedaEquiv (edge01.{u} ≫ s))) ∈ _
    exact (SSet.yonedaEquiv (edge01.{u} ≫ s)).property
  have hx1_snd : projIdx x1 =
      ComposableArrows.mk₁ (homOfLE (show (idx0 : IndexPoset.{u}) ≤ idx1 from
        ULift.up_le.2 (by decide))) := by
    change SSet.yonedaEquiv (edge01.{u} ≫ s ≫ inhabitedBridgeProj.{u}) = _
    rw [hs, Category.comp_id]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv _
  have hpt : HasPoint ((projSpace x1).obj ⟨⟨1⟩⟩) :=
    hmem 0 1 (by rw [hx1_snd]; rfl) (by rw [hx1_snd]; rfl)
  -- Identify `(projSpace x1).obj ⟨⟨1⟩⟩` with the evaluation at `idx1`.
  have heval : spaces.vertexEquiv
      ((inhabitedBridgeFiberIso.{u} idx1).hom.app (op ⦋0⦌)
        ((strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1)).app (op ⦋0⦌) y)) =
      (projSpace x1).obj ⟨⟨1⟩⟩ := by
    have hcomp : SSet.yonedaEquiv.symm y ≫
        strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
        (inhabitedBridgeFiberIso.{u} idx1).hom =
        SSet.const (nerveVertex idx1) ≫ s ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst spaces.{u} _ := by
      dsimp only [inhabitedBridgeFiberIso]
      rw [comp_strictFiberSectionEvaluation_fst_assoc, sectionSpaceHomEquiv_yoneda_val,
        Category.assoc, CartesianMonoidalCategory.lift_fst_assoc]
    have hedge : SSet.stdSimplex.δ (0 : Fin 2) ≫ edge01.{u} =
        SSet.const (nerveVertex idx1) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, edge01]
      apply ComposableArrows.ext₀
      rfl
    have hcomp' : SSet.yonedaEquiv.symm y ≫
        strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
        (inhabitedBridgeFiberIso.{u} idx1).hom =
        SSet.stdSimplex.δ (0 : Fin 2) ≫
          (edge01.{u} ≫ s ≫ inhabitedBridgeTotalSubcomplex.{u}.ι) ≫ fst spaces.{u} _ := by
      rw [hcomp, ← hedge, Category.assoc, Category.assoc, Category.assoc]
    have hval := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦
      spaces.vertexEquiv (SSet.yonedaEquiv m)) hcomp'
    have hlhs : spaces.vertexEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫
        strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
        (inhabitedBridgeFiberIso.{u} idx1).hom)) =
      spaces.vertexEquiv ((inhabitedBridgeFiberIso.{u} idx1).hom.app (op ⦋0⦌)
        ((strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1)).app (op ⦋0⦌) y)) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [hlhs] at hval
    refine hval.trans ?_
    have hnat : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫
        (edge01.{u} ≫ s ≫ inhabitedBridgeTotalSubcomplex.{u}.ι) ≫ fst spaces.{u} _) =
        spaces.{u}.δ 0 (projSpace x1) :=
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (n := 0) 0)
        ((edge01.{u} ≫ s ≫ inhabitedBridgeTotalSubcomplex.{u}.ι) ≫ fst spaces.{u} _)).symm
    rw [hnat]
    rfl
  rw [heval]
  exact hpt

private def edgeToBoolBridgeHomotopy
    (y : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌) (b : Bool) :
    nerve IndexPoset.{u} ⊗ (Δ[1] : SSet.{u + 1}) ⟶ inhabitedBridgeTotal.{u} :=
  let s := (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y.val).val
  let hs : s ≫ inhabitedBridgeProj.{u} = 𝟙 (nerve IndexPoset.{u}) :=
    (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y.val).property
  let F : nerve IndexPoset.{u} ⟶ spaces.{u} := s ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst _ _
  liftToTotal (lift (constBoolHomotopy b F) (fst (nerve IndexPoset.{u}) Δ[1])) fun n p i j hi hj ↦ by
    rw [projIdx_lift] at hi hj
    rw [projSpace_lift]
    change HasPoint (if (stdSimplex.objEquiv ((snd (nerve IndexPoset.{u}) (Δ[1] : SSet.{u + 1})).app n p)).toOrderHom j = 0
      then (F.app n ((fst (nerve IndexPoset.{u}) (Δ[1] : SSet.{u + 1})).app n p)).obj ⟨⟨j⟩⟩
      else discreteKan (ULift.{u} Bool))
    split_ifs with hφj
    · have hs_mem := (s.app n ((fst (nerve IndexPoset.{u}) (Δ[1] : SSet.{u + 1})).app n p)).property
      have hs_snd : projIdx (s.app n ((fst (nerve IndexPoset.{u}) (Δ[1] : SSet.{u + 1})).app n p)).val =
          (fst (nerve IndexPoset.{u}) (Δ[1] : SSet.{u + 1})).app n p :=
        ConcreteCategory.congr_hom (congr_app hs n)
          ((fst (nerve IndexPoset.{u}) (Δ[1] : SSet.{u + 1})).app n p)
      exact hs_mem i j (by rw [hs_snd]; exact hi) (by rw [hs_snd]; exact hj)
    · exact ⟨ULift.up false⟩

private theorem edgeToBoolBridgeHomotopy_comp_ι
    (y : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌) (b : Bool) :
    edgeToBoolBridgeHomotopy y b ≫ inhabitedBridgeTotalSubcomplex.{u}.ι =
      lift (constBoolHomotopy b
        ((strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y.val).val ≫
          inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst _ _))
        (fst (nerve IndexPoset.{u}) Δ[1]) := by
  dsimp only [edgeToBoolBridgeHomotopy]
  exact liftToTotal_comp_ι _ _

private theorem edgeToBoolBridgeHomotopy_proj
    (y : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌) (b : Bool) :
    edgeToBoolBridgeHomotopy y b ≫ inhabitedBridgeProj.{u} =
      fst (nerve IndexPoset.{u}) Δ[1] ≫ 𝟙 (nerve IndexPoset.{u}) := by
  rw [inhabitedBridgeProj, ← Category.assoc, edgeToBoolBridgeHomotopy_comp_ι, Category.comp_id]
  exact CartesianMonoidalCategory.lift_snd _ _

private def edgeToBoolBridgeSec
    (y : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌) (b : Bool) :
    (Δ[1] : SSet.{u + 1}) ⟶ sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) :=
  (sectionSpaceHomEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) Δ[1]).symm
    ⟨edgeToBoolBridgeHomotopy y b, edgeToBoolBridgeHomotopy_proj y b⟩

/-- From any Cartesian section `y` and `b : Bool`, construct an edge `y ⟶ boolBridgeVertex` in
`cartesianSections p` whose evaluation at `idx1` is `constBoolKan b`. -/
private def edgeToBoolBridge (y : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌)
    (b : Bool) : Edge y boolBridgeVertex.{u} := by
  let s := (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y.val).val
  have hs : s ≫ inhabitedBridgeProj.{u} = 𝟙 (nerve IndexPoset.{u}) :=
    (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y.val).property
  let H := edgeToBoolBridgeHomotopy y b
  let eSec := edgeToBoolBridgeSec y b
  have hsrc : eSec.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y.val := by
    apply (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).injective
    apply Subtype.ext
    rw [← cancel_mono inhabitedBridgeTotalSubcomplex.{u}.ι]
    have heval : (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))
        (eSec.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).val =
        lift (𝟙 (nerve IndexPoset.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H := by
      have hp := strictSectionVertexEquiv_parameter inhabitedBridgeProj.{u}
        (𝟙 (nerve IndexPoset.{u})) eSec (stdSimplex.obj₀Equiv.symm 0)
      refine hp.trans ?_
      rw [PointwiseKanExtension.sectionSpaceParameterFamily_eq]
      dsimp only [eSec, edgeToBoolBridgeSec]
      rw [Equiv.apply_symm_apply, ← Category.assoc]
      congr 1
    rw [heval, Category.assoc, edgeToBoolBridgeHomotopy_comp_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, constBoolHomotopy_zero,
        Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
      exact hs.symm
  have htgt : eSec.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = boolBridgeVertex.{u}.val := by
    apply (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).injective
    apply Subtype.ext
    rw [← cancel_mono inhabitedBridgeTotalSubcomplex.{u}.ι]
    have heval : (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))
        (eSec.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).val =
        lift (𝟙 (nerve IndexPoset.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H := by
      have hp := strictSectionVertexEquiv_parameter inhabitedBridgeProj.{u}
        (𝟙 (nerve IndexPoset.{u})) eSec (stdSimplex.obj₀Equiv.symm 1)
      refine hp.trans ?_
      rw [PointwiseKanExtension.sectionSpaceParameterFamily_eq]
      dsimp only [eSec, edgeToBoolBridgeSec]
      rw [Equiv.apply_symm_apply, ← Category.assoc]
      congr 1
    rw [heval, Category.assoc, edgeToBoolBridgeHomotopy_comp_ι]
    have hbool : (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))
        boolBridgeVertex.{u}.val).val =
        constBridgeMap (discreteKan (ULift.{u} Bool)) ⟨ULift.up false⟩ := by
      dsimp only [boolBridgeVertex, constBridgeCartesianVertex, constBridgeSectionVertex]
      rw [Equiv.apply_symm_apply]
    have hBι : constBridgeMap (discreteKan (ULift.{u} Bool)) ⟨ULift.up false⟩ ≫
        inhabitedBridgeTotalSubcomplex.{u}.ι =
        lift (SSet.const (spaces.ofKan (discreteKan (ULift.{u} Bool)))) (𝟙 (nerve IndexPoset.{u})) :=
      liftToTotal_comp_ι _ _
    rw [hbool, hBι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, constBoolHomotopy_one,
        CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd]
  have hmem : SSet.yonedaEquiv eSec ∈
      (cartesianSections inhabitedBridgeProj.{u}).obj (op ⦋1⦌) := by
    have hrange : SSet.Subcomplex.range eSec ≤ cartesianSections inhabitedBridgeProj.{u} := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases k
      · change cartesianSectionsProperty inhabitedBridgeProj.{u}
          (HomotopyCategory.mk (eSec.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        rw [hsrc]
        exact (mem_fullSubcategory_obj_zero _ _).1 y.property
      · change cartesianSectionsProperty inhabitedBridgeProj.{u}
          (HomotopyCategory.mk (eSec.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        rw [htgt]
        exact (mem_fullSubcategory_obj_zero _ _).1 boolBridgeVertex.{u}.property
    exact hrange (op ⦋1⦌) ⟨stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), by
      change eSec.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = SSet.yonedaEquiv eSec
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]⟩
  refine Edge.mk ⟨SSet.yonedaEquiv eSec, hmem⟩ ?_ ?_
  · apply Subtype.ext
    change (sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).δ 1
      (SSet.yonedaEquiv eSec) = y.val
    rw [← hsrc]
    have h1 : (sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).δ 1
        (SSet.yonedaEquiv eSec) = SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ eSec) :=
      SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) eSec
    rw [h1, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  · apply Subtype.ext
    change (sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).δ 0
      (SSet.yonedaEquiv eSec) = boolBridgeVertex.{u}.val
    rw [← htgt]
    have h0 : (sectionSpace inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))).δ 0
        (SSet.yonedaEquiv eSec) = SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ eSec) :=
      SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) eSec
    rw [h0, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- Evaluating `edgeToBoolBridge y b` at `idx1` recovers the edge `constBoolKan b`. -/
private theorem edgeToBoolBridge_map_eval_idx1
    (y : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌) (b : Bool) :
    ((edgeToBoolBridge y b).map
      (cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
        (inhabitedBridgeFiberIso.{u} idx1).hom)).edge =
    (spacesEdgeOfHom (constBoolKan b (spaces.vertexEquiv
      ((inhabitedBridgeFiberIso.{u} idx1).hom.app (op ⦋0⦌)
        ((cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1)).app (op ⦋0⦌)
          y))))).edge := by
  let ev1 := cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
    (inhabitedBridgeFiberIso.{u} idx1).hom
  let s := (strictSectionVertexEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) y.val).val
  let F : nerve IndexPoset.{u} ⟶ spaces.{u} := s ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst _ _
  have hEvF : (inhabitedBridgeFiberIso.{u} idx1).hom.app (op ⦋0⦌)
      ((cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1)).app (op ⦋0⦌) y) =
      F.app (op ⦋0⦌) (nerveVertex idx1) := by
    have hcomp : SSet.yonedaEquiv.symm y ≫ ev1 = SSet.const (nerveVertex idx1) ≫ F := by
      change (SSet.yonedaEquiv.symm y ≫ (cartesianSections inhabitedBridgeProj.{u}).ι) ≫
        strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
        pullback.fst _ _ ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst spaces.{u} _ = _
      rw [comp_strictFiberSectionEvaluation_fst_assoc]
      have hpf : (sectionSpaceHomEquiv inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u})) Δ[0]
          (SSet.yonedaEquiv.symm y ≫ (cartesianSections inhabitedBridgeProj.{u}).ι)).val =
          fst (nerve IndexPoset.{u}) Δ[0] ≫ s := by
        have hy : SSet.yonedaEquiv.symm y ≫ (cartesianSections inhabitedBridgeProj.{u}).ι =
            SSet.yonedaEquiv.symm y.val := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        rw [hy]
        exact sectionSpaceHomEquiv_yoneda_val inhabitedBridgeProj.{u} (𝟙 (nerve IndexPoset.{u}))
          y.val
      rw [hpf, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc]
    have hv := congrArg SSet.yonedaEquiv hcomp
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at hv
    exact hv
  rw [hEvF]
  refine Eq.trans ?_ (constBoolHomotopy_at_vertex b F (nerveVertex idx1))
  have hedge : SSet.yonedaEquiv.symm ((edgeToBoolBridge y b).map ev1).edge =
      lift (SSet.const (nerveVertex idx1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ constBoolHomotopy b F := by
    have hmap : SSet.yonedaEquiv.symm ((edgeToBoolBridge y b).map ev1).edge =
        SSet.yonedaEquiv.symm (edgeToBoolBridge y b).edge ≫ ev1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [hmap]
    change (SSet.yonedaEquiv.symm (edgeToBoolBridge y b).edge ≫
        (cartesianSections inhabitedBridgeProj.{u}).ι) ≫
      strictFiberSectionEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
      pullback.fst _ _ ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst spaces.{u} _ = _
    rw [comp_strictFiberSectionEvaluation_fst_assoc]
    have hsec : SSet.yonedaEquiv.symm (edgeToBoolBridge y b).edge ≫
        (cartesianSections inhabitedBridgeProj.{u}).ι = edgeToBoolBridgeSec y b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [hsec]
    dsimp only [edgeToBoolBridgeSec]
    rw [Equiv.apply_symm_apply]
    change lift (SSet.const (nerveVertex idx1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        edgeToBoolBridgeHomotopy y b ≫ inhabitedBridgeTotalSubcomplex.{u}.ι ≫ fst spaces.{u} _ = _
    rw [← Category.assoc (edgeToBoolBridgeHomotopy y b), edgeToBoolBridgeHomotopy_comp_ι,
      CartesianMonoidalCategory.lift_fst]
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv hedge)

/-! ### Nonexistence of an initial object and refutation of printed HTT Proposition 6.3.3.8 -/

private theorem homMk_eq_of_edge_eq {C : SSet.{u + 1}} [C.Quasicategory]
    {x x' y y' : C _⦋0⦌} (hx : x = x') (hy : y = y')
    {e₁ e₂ : Edge x y} {e₁' e₂' : Edge x' y'}
    (h₁ : e₁.edge = e₁'.edge) (h₂ : e₂.edge = e₂'.edge)
    (h : homMk e₁ = homMk e₂) : homMk e₁' = homMk e₂' := by
  subst hx hy
  have he₁ : e₁ = e₁' := Edge.ext h₁
  have he₂ : e₂ = e₂' := Edge.ext h₂
  subst he₁ he₂
  exact h

/-- The quasicategory `cartesianSections inhabitedBridgeProj` has no initial object. -/
theorem not_exists_isInitial_cartesianSections_inhabitedBridgeProj :
    ¬ ∃ y : (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) _⦋0⦌,
      LeanFormalizations.Quasicategories.IsInitial
        (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) y := by
  rintro ⟨y, hy⟩
  obtain ⟨hInit⟩ := (SimplicialMap.IsHInitial.of_isInitial hy).isInitial_homotopyCategory
  have hhom : homMk (edgeToBoolBridge y false) = homMk (edgeToBoolBridge y true) :=
    hInit.hom_ext _ _
  let ev1 := cartesianSectionsEvaluation inhabitedBridgeProj.{u} (nerveVertex idx1) ≫
    (inhabitedBridgeFiberIso.{u} idx1).hom
  have hhom_ev : homMk ((edgeToBoolBridge y false).map ev1) =
      homMk ((edgeToBoolBridge y true).map ev1) :=
    (SSet.mapHomotopyCategory_map_homMk ev1 _).symm.trans
      ((congrArg (SSet.mapHomotopyCategory ev1).map hhom).trans
        (SSet.mapHomotopyCategory_map_homMk ev1 _))
  let X₁ : KanCat.{u} := spaces.vertexEquiv (ev1.app (op ⦋0⦌) y)
  have hsrc : ev1.app (op ⦋0⦌) y = spaces.ofKan X₁ := (spaces.ofKan_vertexEquiv _).symm
  have htgt : ev1.app (op ⦋0⦌) boolBridgeVertex.{u} =
      spaces.ofKan (discreteKan (ULift.{u} Bool)) := by
    have h := edgeToBoolBridge_map_eval_idx1 y false
    have ht := congrArg (spaces.{u}.δ 0) h
    exact ((edgeToBoolBridge y false).map ev1).tgt_eq.symm.trans (ht.trans
      (spacesEdgeOfHom (constBoolKan false X₁)).tgt_eq)
  have hhom_spaces : homMk (spacesEdgeOfHom (constBoolKan false X₁)) =
      homMk (spacesEdgeOfHom (constBoolKan true X₁)) :=
    homMk_eq_of_edge_eq hsrc htgt
      (edgeToBoolBridge_map_eval_idx1 y false) (edgeToBoolBridge_map_eval_idx1 y true) hhom_ev
  have hπ₀ := mapπ₀_spacesHom_eq_of_homMk_eq hhom_spaces
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hπ₀
  obtain ⟨x₀⟩ := hasPoint_eval_idx1 y.val
  have heq : mapπ₀ (constBoolKan false X₁).hom (π₀.mk x₀) =
      mapπ₀ (constBoolKan true X₁).hom (π₀.mk x₀) := congrFun hπ₀ (π₀.mk x₀)
  have hfalse : ULift.up false = ULift.up true := congrArg (π₀DiscreteKanEquiv (ULift.{u} Bool)) heq
  exact Bool.false_ne_true (congrArg ULift.down hfalse)

/-- Every ∞-topos in `SSet.{u + 1}` admits an initial object (the colimit of the empty diagram). -/
theorem exists_isInitial_of_isInfinityTopos {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    ∃ y : Y _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial Y y := by
  have hSmall : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦ by
    have hEmpty : IsEmpty ((⊥_ SSet.{u + 1}).obj d) := by
      refine ⟨fun x ↦ ?_⟩
      let E : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2}
      exact ((initial.to E).app d x).elim
    exact Small.mk' (Equiv.equivPEmpty.{u + 1} ((⊥_ SSet.{u + 1}).obj d))
  obtain ⟨c, -, hcol⟩ := hY.exists_smallColimitDiagram (initial.to Y)
  let c' : simplicialJoin (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶ Y := c
  let e₀ := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u + 1})) (Δ[0] : SSet.{u + 1})
  let y : Y _⦋0⦌ := SSet.yonedaEquiv (e₀.hom ≫ c')
  have hc : e₀.inv ≫ SSet.const y = c' := by
    have hconst : SSet.const y = e₀.hom ≫ c' := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [hconst, Iso.inv_hom_id_assoc]
  exact ⟨y, (isInitial_iff_isColimitDiagram_empty y).2 (hc.symm ▸ hcol)⟩

/-- The quasicategory of Cartesian sections of `inhabitedBridgeProj` is not an ∞-topos. -/
theorem not_isInfinityTopos_cartesianSections_inhabitedBridgeProj :
    ¬ IsInfinityTopos.{u, u + 1} (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}) :=
  fun hY ↦ not_exists_isInitial_cartesianSections_inhabitedBridgeProj
    (exists_isInitial_of_isInfinityTopos hY)

/-- There is no geometric morphism from `Δ⁰` (or any ∞-topos `Z`) into
`cartesianSections inhabitedBridgeProj`; in particular `pointBridgeFunctor` is not a geometric
morphism. -/
theorem not_exists_geometricMorphism_pointBridgeFunctor :
    ¬ ∃ g : GeometricMorphism.{u, u + 1} (Δ[0] : SSet.{u + 1})
        (cartesianSections inhabitedBridgeProj.{u} : SSet.{u + 1}),
      g.pushforward = pointBridgeFunctor.{u} :=
  fun ⟨g, _⟩ ↦ not_isInfinityTopos_cartesianSections_inhabitedBridgeProj g.targetTopos

/-- **Concrete counterexample to printed HTT Proposition 6.3.3.8.**
There exist a `u`-small filtered poset `A`, an inner fibration `p : X ⟶ N(A)` with quasicategory
total space and ∞-topos fibers, an ∞-topos `Z`, and a functor `π : Z ⟶ cartesianSections p` such
that every evaluation composite `π ≫ cartesianSectionsEvaluation p (nerveVertex α)` is a geometric
morphism of ∞-topoi, yet `cartesianSections p` is not an ∞-topos and `π` is not a geometric
morphism. -/
theorem exists_counterexample_printed_proposition_6_3_3_8 :
    ∃ (A : Type (u + 1)) (_ : PartialOrder A) (_ : Small.{u} A) (_ : Nonempty A)
      (_ : IsDirected A (· ≤ ·)) (_ : IsFiltered (nerve A))
      (X : SSet.{u + 1}) (p : X ⟶ nerve A),
      SSet.InnerFibration p ∧ X.Quasicategory ∧
      (∀ α : A, IsInfinityTopos.{u, u + 1}
        (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α)))) ∧
      ∃ (Z : SSet.{u + 1}) (_ : IsInfinityTopos.{u, u + 1} Z)
        (π : Z ⟶ (cartesianSections p : SSet.{u + 1})),
        (∀ α : A, ∃ g : GeometricMorphism.{u, u + 1} Z
            (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
          g.pushforward = π ≫ cartesianSectionsEvaluation p (nerveVertex α)) ∧
        ¬ IsInfinityTopos.{u, u + 1} (cartesianSections p : SSet.{u + 1}) ∧
        ¬ ∃ g : GeometricMorphism.{u, u + 1} Z (cartesianSections p : SSet.{u + 1}),
          g.pushforward = π :=
  ⟨IndexPoset.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    isFiltered_nerve_indexPoset.{u}, inhabitedBridgeTotal.{u}, inhabitedBridgeProj.{u},
    inferInstance, inferInstance, isInfinityTopos_inhabitedBridgeFiber.{u},
    (Δ[0] : SSet.{u + 1}), isInfinityTopos_trivialTopos.{u}, pointBridgeFunctor.{u},
    exists_geometricMorphism_pointBridgeFunctor_evaluation.{u},
    not_isInfinityTopos_cartesianSections_inhabitedBridgeProj.{u},
    not_exists_geometricMorphism_pointBridgeFunctor.{u}⟩

/-- **Refutation of printed HTT Proposition 6.3.3.8** (even assuming `p` is an inner fibration). -/
theorem not_printed_proposition_6_3_3_8 :
    ¬ (∀ (A : Type (u + 1)) [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]
        (X : SSet.{u + 1}) (p : X ⟶ nerve A) [SSet.InnerFibration p]
        (Z : SSet.{u + 1}) (_ : IsInfinityTopos.{u, u + 1} Z)
        (π : Z ⟶ (cartesianSections p : SSet.{u + 1})),
        (∀ α : A, ∃ g : GeometricMorphism.{u, u + 1} Z
            (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
          g.pushforward = π ≫ cartesianSectionsEvaluation p (nerveVertex α)) →
        ∃ g : GeometricMorphism.{u, u + 1} Z (cartesianSections p : SSet.{u + 1}),
          g.pushforward = π) := by
  intro h
  exact not_exists_geometricMorphism_pointBridgeFunctor.{u}
    (h IndexPoset.{u} inhabitedBridgeTotal.{u} inhabitedBridgeProj.{u}
      (Δ[0] : SSet.{u + 1}) isInfinityTopos_trivialTopos.{u} pointBridgeFunctor.{u}
      exists_geometricMorphism_pointBridgeFunctor_evaluation.{u})

end

end HigherToposTheory.CartesianSectionsPrintedCounterexample
