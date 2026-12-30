module

import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter5.FactorizationLocalization
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import all HigherToposTheory.Chapter4.PushoutPasting

/-! Squares whose parallel edges are equivalences.

* The square that is constant along the first factor at an edge `e` has identities as its two
  edges along the first factor, so it is a pullback and a pushout for every edge `e`.
* The square that is constant along the second factor at an equivalence `e` has `e` itself as
  both edges along the first factor, so it is a pullback and a pushout.
* Every edge of a Kan complex is an equivalence, so every square in a Kan complex is a pullback
  square and a pushout square.
* Negative cases in the nerve of the poset `0 ≤ 1`, where only identity edges are equivalences.
  The square with `0` at `(0, 0)` and `1` at the other corners has an identity at the edge
  `(0, 1) ⟶ (1, 1)` but not at `(0, 0) ⟶ (1, 0)`, so the converse direction of
  `isPullbackSquare_iff_isEquivalenceEdge_ι₀` shows that it is not a pullback square. Dually, the
  square with `1` at `(1, 1)` and `0` at the other corners is not a pushout square. The private
  `nerve_poset_hom_ext` of `Chapter4/PushoutPasting` is reused through `import all`. -/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace EquivalencePullbackSquaresExamples

/-- Restricting the projection `Δ¹ ⊗ Δ¹ ⟶ Δ¹` onto the second factor along an edge of the first
factor gives a constant edge. -/
private theorem ι_snd_comp_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C) (j : Fin 2) :
    IsEquivalenceEdge (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  rw [lift_snd_assoc, SSet.const_comp]
  exact isEquivalenceEdge_const _

/-- The square that is constant along the first factor at an edge `e`, sending `(i, j)` to
`e(j)`, is a pullback square and a pushout square. Its edges along the first factor are
identities. -/
example {C : SSet.{u}} [C.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) ∧
      IsPushoutSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) :=
  ⟨isPullbackSquare_of_isEquivalenceEdge_ι _ (ι_snd_comp_isEquivalenceEdge e 0)
      (ι_snd_comp_isEquivalenceEdge e 1),
    isPushoutSquare_of_isEquivalenceEdge_ι _ (ι_snd_comp_isEquivalenceEdge e 0)
      (ι_snd_comp_isEquivalenceEdge e 1)⟩

/-- The square that is constant along the second factor at an equivalence `e`, sending `(i, j)`
to `e(i)`, is a pullback square and a pushout square. Both of its edges along the first factor
are `e`. -/
example {C : SSet.{u}} [C.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ C)
    (he : IsEquivalenceEdge e) :
    IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) ∧
      IsPushoutSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  have h₀ : IsEquivalenceEdge (SSet.ι₀ ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
    rwa [ι₀_fst_assoc]
  have h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
    rwa [ι₁_fst_assoc]
  exact ⟨isPullbackSquare_of_isEquivalenceEdge_ι _ h₀ h₁,
    isPushoutSquare_of_isEquivalenceEdge_ι _ h₀ h₁⟩

/-- Every edge of a Kan complex is an equivalence. -/
private theorem isEquivalenceEdge_of_kanComplex {K : SSet.{u}} [K.KanComplex]
    (e : (Δ[1] : SSet.{u}) ⟶ K) : IsEquivalenceEdge e :=
  (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (Edge.mk' (yonedaEquiv e))).1
    (SSet.range_le_equivalenceCore_of_kanComplex (𝟙 K)
      (op ⦋1⦌) ⟨yonedaEquiv e, rfl⟩)

/-- Every square in a Kan complex is a pullback square and a pushout square. -/
example {K : SSet.{u}} [K.KanComplex] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) :
    IsPullbackSquare σ ∧ IsPushoutSquare σ :=
  ⟨isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint σ
      (isEquivalenceEdge_of_kanComplex _) (isEquivalenceEdge_of_kanComplex _),
    isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint σ
      (isEquivalenceEdge_of_kanComplex _) (isEquivalenceEdge_of_kanComplex _)⟩

/-! ### Negative cases in the nerve of `0 ≤ 1` -/

/-- The poset `0 ≤ 1`, lifted to `Type u`. -/
private abbrev TwoPoset : Type u := ULift.{u} (Fin 2)

/-- The nerve of the poset `0 ≤ 1`. -/
private abbrev Two : SSet.{u} := nerve TwoPoset.{u}

/-- The square in `Two` given by a monotone map `Fin 2 × Fin 2 → Fin 2`. -/
private def mkSquare (f : Fin 2 × Fin 2 → Fin 2)
    (hf : ∀ p q : Fin 2 × Fin 2, p ≤ q → f p ≤ f q) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
  squareIsoNerve.hom ≫ nerveMap
    { obj := fun p ↦ ⟨f p.down⟩
      map := fun {x y} h ↦ homOfLE (show (⟨f x.down⟩ : TwoPoset.{u}) ≤ ⟨f y.down⟩ from
        have hxy : x ≤ y := leOfHom h
        hf x.down y.down hxy) }

/-- An edge of `Two` from `0` to `1` is not an equivalence: an inverse would be an edge from `1`
to `0`. -/
private theorem not_isEquivalenceEdge_two (e : (Δ[1] : SSet.{u}) ⟶ Two.{u})
    (h₀ : ((yonedaEquiv e).obj 0).down = 0) (h₁ : ((yonedaEquiv e).obj 1).down = 1) :
    ¬ IsEquivalenceEdge e := by
  intro h
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h
  have hs := congrArg (fun v : Two.{u} _⦋0⦌ ↦ (v.obj 0).down) i.inv.src_eq
  have ht := congrArg (fun v : Two.{u} _⦋0⦌ ↦ (v.obj 0).down) i.inv.tgt_eq
  change (i.inv.edge.obj 0).down = ((yonedaEquiv e).obj 1).down at hs
  change (i.inv.edge.obj 1).down = ((yonedaEquiv e).obj 0).down at ht
  have hle := leOfHom (i.inv.edge.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have hle' : (i.inv.edge.obj 0).down ≤ (i.inv.edge.obj 1).down := hle
  rw [hs, ht, h₀, h₁] at hle'
  exact absurd hle' (by decide)

/-- The square with `0` at `(0, 0)` and `1` at the other three corners. -/
private abbrev bottomOnly : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
  mkSquare (fun p ↦ if p = (0, 0) then 0 else 1) (by decide)

/-- The square with `1` at `(1, 1)` and `0` at the other three corners. -/
private abbrev topOnly : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
  mkSquare (fun p ↦ if p = (1, 1) then 1 else 0) (by decide)

/-- The edge `(0, 1) ⟶ (1, 1)` of `bottomOnly` is an identity, but the edge `(0, 0) ⟶ (1, 0)` is
not an equivalence, so `bottomOnly` is not a pullback square. -/
example : ¬ IsPullbackSquare bottomOnly.{u} := by
  have he : SSet.ι₁ ≫ bottomOnly.{u} = SSet.const (ComposableArrows.mk₀ (⟨1⟩ : TwoPoset.{u})) := by
    apply nerve_poset_hom_ext
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> fin_cases k <;> rfl
  have h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ bottomOnly.{u}) := by
    rw [he]
    exact isEquivalenceEdge_const _
  rw [isPullbackSquare_iff_isEquivalenceEdge_ι₀ _ h₁]
  exact not_isEquivalenceEdge_two _ rfl rfl

/-- The edge `(0, 0) ⟶ (1, 0)` of `topOnly` is an identity, but the edge `(0, 1) ⟶ (1, 1)` is not
an equivalence, so `topOnly` is not a pushout square. -/
example : ¬ IsPushoutSquare topOnly.{u} := by
  have he : SSet.ι₀ ≫ topOnly.{u} = SSet.const (ComposableArrows.mk₀ (⟨0⟩ : TwoPoset.{u})) := by
    apply nerve_poset_hom_ext
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> fin_cases k <;> rfl
  have h₀ : IsEquivalenceEdge (SSet.ι₀ ≫ topOnly.{u}) := by
    rw [he]
    exact isEquivalenceEdge_const _
  rw [isPushoutSquare_iff_isEquivalenceEdge_ι₁ _ h₀]
  exact not_isEquivalenceEdge_two _ rfl rfl

end EquivalencePullbackSquaresExamples
