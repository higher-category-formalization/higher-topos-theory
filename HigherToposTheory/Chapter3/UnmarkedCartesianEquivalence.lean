module

public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
public import HigherToposTheory.Chapter3.CartesianFiberwiseCounterexample
public import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CartesianOvercategories
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.Tactic.TFAE

/-!
# Unmarked Cartesian equivalences and HTT Proposition 3.1.3.5

[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
starts from an unmarked diagram `X ⟶ Y ⟶ S` where both `q : Y ⟶ S` and
`p = f ≫ q : X ⟶ S` are Cartesian fibrations, without assuming a priori that
`f` preserves Cartesian edges.

This module completes the analysis of that unmarked printed diagram:
* Any unmarked coherent (or flat strong) homotopy inverse over `S` forces `f`
  to preserve Cartesian edges (`isCartesianEdge_comp_of_coherentInverse`).
  Consequently, clauses (1) and (2) of HTT Proposition 3.1.3.5 are equivalent
  unconditionally, in both the marked and unmarked readings of strong homotopy,
  and are equivalent to Cartesian-edge preservation together with clause (3)
  (`MarkedSSet.unmarkedCartesianEquivalence_tfae`).
* When `S` is a Kan complex or `q` is a right fibration, Cartesian-edge
  preservation is automatic and the literal printed three-way equivalence holds
  without extra hypotheses (`MarkedSSet.cartesianEquivalence_tfae_of_kanBase`,
  `MarkedSSet.cartesianEquivalence_tfae_of_isRightFibration`).
* In general, the counterexample of `CartesianFiberwiseCounterexample`
  satisfies clause (3) while failing both clause (1) and the unmarked clause (2)
  (`MarkedSSet.exists_fiberwiseEquiv_not_unmarkedStrongInverse`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Simplicial identities for the `Λ[3, 1]` horn comparison -/

private theorem δ_two_comp_σ_zero_σ_zero :
    stdSimplex.δ.{u} (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem δ_zero_comp_σ_zero_three :
    stdSimplex.δ.{u} (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ := by
  decide

private theorem δ_three_comp_σ_zero_σ_zero :
    stdSimplex.δ.{u} (3 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ ≫ stdSimplex.map _ =
    stdSimplex.map _ ≫ stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem δ_zero_comp_δ_one_three :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem δ_one_comp_δ_one_three :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem δ_two_comp_δ_one_three :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem δ_zero_comp_δ_two :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem δ_one_comp_δ_two :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem δ_zero_comp_δ_one :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

/-! ### Mutual vertical comparison triangles in a Cartesian fibration -/

/-- Given two edges `A, B` over `eS` with `A` Cartesian, and two triangles over `σ₀(eS)`
exhibiting vertical comparison edges `a` (from `src B` to `src A`) and `b` (from `src A`
to `src B`), any vertical composite `w` of `b` followed by `a` in the strict fiber over
`src eS` is Cartesian (hence an isomorphism in the fiber homotopy category). -/
private theorem exists_cartesian_comp_of_mutual_triangles
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    {eS : (Δ[1] : SSet.{u}) ⟶ S} {s : (Δ[0] : SSet.{u}) ⟶ S}
    (hs : stdSimplex.δ (1 : Fin 2) ≫ eS = s)
    {A B : (Δ[1] : SSet.{u}) ⟶ X}
    (hA : IsCartesianEdge p A)
    {t₁ t₂ : (Δ[2] : SSet.{u}) ⟶ X}
    (ht₁₀ : stdSimplex.δ (0 : Fin 3) ≫ t₁ = A)
    (ht₁₁ : stdSimplex.δ (1 : Fin 3) ≫ t₁ = B)
    (ht₁p : t₁ ≫ p = stdSimplex.σ (0 : Fin 2) ≫ eS)
    (ht₂₀ : stdSimplex.δ (0 : Fin 3) ≫ t₂ = B)
    (ht₂₁ : stdSimplex.δ (1 : Fin 3) ≫ t₂ = A)
    (ht₂p : t₂ ≫ p = stdSimplex.σ (0 : Fin 2) ≫ eS) :
    ∃ (αFib : (Δ[2] : SSet.{u}) ⟶ pullback p s),
      (stdSimplex.δ (2 : Fin 3) ≫ αFib) ≫ pullback.fst p s = stdSimplex.δ (2 : Fin 3) ≫ t₂ ∧
      (stdSimplex.δ (0 : Fin 3) ≫ αFib) ≫ pullback.fst p s = stdSimplex.δ (2 : Fin 3) ≫ t₁ ∧
      IsCartesianEdge (pullback.snd p s) (stdSimplex.δ (1 : Fin 3) ≫ αFib) := by
  have ha : (stdSimplex.δ (2 : Fin 3) ≫ t₁) ≫ p = stdSimplex.σ (0 : Fin 1) ≫ s := by
    rw [Category.assoc, ht₁p, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc, hs]
  have hb : (stdSimplex.δ (2 : Fin 3) ≫ t₂) ≫ p = stdSimplex.σ (0 : Fin 1) ≫ s := by
    rw [Category.assoc, ht₂p, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc, hs]
  let : InnerFibration p := hp.innerFibration
  let a := stdSimplex.δ (2 : Fin 3) ≫ t₁
  let b := stdSimplex.δ (2 : Fin 3) ≫ t₂
  let aFib : (Δ[1] : SSet.{u}) ⟶ pullback p s := pullback.lift a (stdSimplex.σ 0) ha
  let bFib : (Δ[1] : SSet.{u}) ⟶ pullback p s := pullback.lift b (stdSimplex.σ 0) hb
  have hba : stdSimplex.δ (0 : Fin 2) ≫ bFib = stdSimplex.δ (1 : Fin 2) ≫ aFib := by
    apply pullback.hom_ext
    · simp only [Category.assoc, aFib, bFib, pullback.lift_fst]
      change stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ t₂ = stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ t₁
      rw [← Category.assoc, δ_zero_comp_δ_two, Category.assoc, ht₂₀,
        ← Category.assoc, δ_one_comp_δ_two, Category.assoc, ht₁₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Fill the inner horn `Λ[2, 1]` in the quasicategory `pullback p s`.
  let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
  let H₂ := horn₂₁.isPushout.{u}
  let hornMap : (Λ[2, 1] : SSet.{u}) ⟶ pullback p s := H₂.desc bFib aFib hba
  obtain ⟨αFib, hαFib⟩ := SSet.Quasicategory.hornFilling
    (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < Fin.last 2 by decide) hornMap
  have hα₂ : stdSimplex.δ (2 : Fin 3) ≫ αFib = bFib := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hαFib]
    exact H₂.inl_desc ..
  have hα₀ : stdSimplex.δ (0 : Fin 3) ≫ αFib = aFib := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hαFib]
    exact H₂.inr_desc ..
  let α : (Δ[2] : SSet.{u}) ⟶ X := αFib ≫ pullback.fst p s
  have hα₂X : stdSimplex.δ (2 : Fin 3) ≫ α = b := by
    rw [← Category.assoc, hα₂]
    exact pullback.lift_fst _ _ _
  have hα₀X : stdSimplex.δ (0 : Fin 3) ≫ α = a := by
    rw [← Category.assoc, hα₀]
    exact pullback.lift_fst _ _ _
  refine ⟨αFib, by simpa only [Category.assoc] using hα₂X,
    by simpa only [Category.assoc] using hα₀X, ?_⟩
  have hαp : α ≫ p = stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) ≫ s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext (αFib ≫ pullback.snd p s)
      (stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1)))
  -- Assemble the `Λ[3, 1]` horn `(t₁, t₂, α)` over `σ₀ ≫ σ₀ ≫ eS`.
  let top : (Λ[3, 1] : SSet.{u}) ⟶ X := horn₃₁.desc t₁ t₂ α
    (by rw [hα₀X]) (by rw [ht₁₁, ht₂₀]) (by rw [hα₂X])
  let bot : (Δ[3] : SSet.{u}) ⟶ S := stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ eS
  have sq : CommSq top (horn 3 (1 : Fin 4)).ι p bot := ⟨by
    apply horn.hom_ext'
    intro i hi
    fin_cases i
    · change horn₃₁.ι₀ ≫ (top ≫ p) = horn₃₁.ι₀ ≫ ((horn 3 1).ι ≫ bot)
      rw [← Category.assoc, show horn₃₁.ι₀ ≫ top = t₁ from horn₃₁.ι₀_desc ..,
        ← Category.assoc, horn.ι_ι, ht₁p]
      dsimp only [bot]
      rw [← Category.assoc, δ_zero_comp_σ_zero_three, Category.id_comp]
    · exact (hi rfl).elim
    · change horn₃₁.ι₂ ≫ (top ≫ p) = horn₃₁.ι₂ ≫ ((horn 3 1).ι ≫ bot)
      rw [← Category.assoc, show horn₃₁.ι₂ ≫ top = t₂ from horn₃₁.ι₂_desc ..,
        ← Category.assoc, horn.ι_ι, ht₂p]
      dsimp only [bot]
      rw [← Category.assoc (stdSimplex.δ 2), ← Category.assoc,
        show (stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3)) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 2) by rw [Category.assoc, δ_two_comp_σ_zero_σ_zero]]
    · change horn₃₁.ι₃ ≫ (top ≫ p) = horn₃₁.ι₃ ≫ ((horn 3 1).ι ≫ bot)
      rw [← Category.assoc, show horn₃₁.ι₃ ≫ top = α from horn₃₁.ι₃_desc ..,
        ← Category.assoc, horn.ι_ι, hαp]
      dsimp only [bot]
      rw [show stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ eS =
          (stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2)) ≫ eS by
            simp only [Category.assoc],
        δ_three_comp_σ_zero_σ_zero]
      simp only [← hs, Category.assoc]⟩
  have liftProp := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions
    (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < Fin.last 3 by decide))
  obtain ⟨l⟩ := (liftProp.sq_hasLift sq).exists_lift
  have hl₀ : stdSimplex.δ (0 : Fin 4) ≫ l.l = t₁ := by
    rw [← horn.ι_ι_assoc (1 : Fin 4) 0 (by decide), l.fac_left]
    exact horn₃₁.ι₀_desc ..
  have hl₂ : stdSimplex.δ (2 : Fin 4) ≫ l.l = t₂ := by
    rw [← horn.ι_ι_assoc (1 : Fin 4) 2 (by decide), l.fac_left]
    exact horn₃₁.ι₂_desc ..
  have hl₃ : stdSimplex.δ (3 : Fin 4) ≫ l.l = α := by
    rw [← horn.ι_ι_assoc (1 : Fin 4) 3 (by decide), l.fac_left]
    exact horn₃₁.ι₃_desc ..
  let d₁ : (Δ[2] : SSet.{u}) ⟶ X := stdSimplex.δ (1 : Fin 4) ≫ l.l
  have hd₁₀ : stdSimplex.δ (0 : Fin 3) ≫ d₁ = A := by
    dsimp only [d₁]
    rw [← Category.assoc, δ_zero_comp_δ_one_three, Category.assoc, hl₀, ht₁₀]
  have hd₁₁ : stdSimplex.δ (1 : Fin 3) ≫ d₁ = A := by
    dsimp only [d₁]
    rw [← Category.assoc, δ_one_comp_δ_one_three, Category.assoc, hl₂, ht₂₁]
  have hd₁₂ : stdSimplex.δ (2 : Fin 3) ≫ d₁ = (stdSimplex.δ (1 : Fin 3) ≫ αFib) ≫ pullback.fst p s := by
    dsimp only [d₁, α]
    rw [← Category.assoc, δ_two_comp_δ_one_three, Category.assoc, hl₃, Category.assoc]
  have hwX : IsCartesianEdge p ((stdSimplex.δ (1 : Fin 3) ≫ αFib) ≫ pullback.fst p s) := by
    rw [← hd₁₂]
    exact (hp.isCartesianEdge_first_iff_long d₁ (hd₁₀.symm ▸ hA)).2 (hd₁₁.symm ▸ hA)
  exact isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p s) _ hwX

/-! ### Restricting a coherent cylinder over `S` to a Cartesian `Δ[1]`-cylinder -/

private theorem exists_cartesianIntervalCylinder_of_coherentCylinder
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    {g : X ⟶ X} (H : X ⊗ coherentIso.{u} ⟶ X)
    (hH : H ≫ p = fst _ _ ≫ p)
    (h₀ : lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ H = g)
    (h₁ : lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ H = 𝟙 X) :
    ∃ H₁ : X ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      SSet.ι₀ ≫ H₁ = g ∧ SSet.ι₁ ≫ H₁ = 𝟙 X ∧
      ∀ x : X _⦋0⦌, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₁) := by
  let : InnerFibration p := hp.innerFibration
  let i : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let H₁ : X ⊗ (Δ[1] : SSet.{u}) ⟶ X := (X ◁ i) ≫ H
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ i = SSet.const coherentIso.x₀ := by
    dsimp only [i]
    rw [coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ i = SSet.const coherentIso.x₁ := by
    dsimp only [i]
    rw [coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  refine ⟨H₁, ?_, ?_, ?_⟩
  · have hcomp : SSet.ι₀ ≫ (X ◁ i) = lift (𝟙 X) (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [SSet.ι₀, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd,
          show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
            stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ (1 : Fin 2) by
              rw [stdSimplex.δ_one_eq_const, SSet.comp_const],
          Category.assoc, hδ₁, SSet.comp_const]
    rw [← Category.assoc, hcomp, h₀]
  · have hcomp : SSet.ι₁ ≫ (X ◁ i) = lift (𝟙 X) (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd,
          show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
            stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ (0 : Fin 2) by
              rw [stdSimplex.δ_zero_eq_const, SSet.comp_const],
          Category.assoc, hδ₀, SSet.comp_const]
    rw [← Category.assoc, hcomp, h₁]
  · intro x
    let s : (Δ[0] : SSet.{u}) ⟶ S := SSet.const x ≫ p
    let c : coherentIso.{u} ⟶ X := lift (SSet.const x) (𝟙 coherentIso.{u}) ≫ H
    have hcBase : c ≫ p = stdSimplex.isTerminalObj₀.from coherentIso.{u} ≫ s := by
      dsimp only [c, s]
      rw [Category.assoc, hH, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
        ← Category.assoc, SSet.comp_const]
    let cFib : coherentIso.{u} ⟶ pullback p s :=
      pullback.lift c (stdSimplex.isTerminalObj₀.from coherentIso.{u}) hcBase
    let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
    have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (i ≫ cFib))).InvStruct := by
      have hEdge : (coherentIso.hom.map cFib).edge = SSet.yonedaEquiv (i ≫ cFib) := by
        rw [SSet.yonedaEquiv_comp]
        change cFib.app (op ⦋1⦌) coherentIso.hom.edge =
          cFib.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm coherentIso.hom.edge))
        rw [Equiv.apply_symm_apply]
      exact ⟨(coherentIso.invStructHom.map cFib).ofEq hEdge⟩
    have hFibCart : IsCartesianEdge (pullback.snd p s) (i ≫ cFib) := by
      have he : SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv (i ≫ cFib))).edge = i ≫ cFib := by
        rw [Edge.mk'_edge, Equiv.symm_apply_apply]
      rw [← he, isCartesianEdge_iff_shared,
        isCartesianEdge_iff_invStruct_of_isTerminal (pullback.snd p s) stdSimplex.isTerminalObj₀]
      exact hInv
    have hEq : (i ≫ cFib) ≫ pullback.fst p s = lift (SSet.const x) (𝟙 _) ≫ H₁ := by
      rw [Category.assoc, pullback.lift_fst]
      dsimp only [c, H₁]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ H) (by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const])
    rw [← hEq]
    exact (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p s) _).1 hFibCart

private theorem isIso_of_isIso_comp_both {C : Type*} [Category C] {X Y : C}
    (a : X ⟶ Y) (b : Y ⟶ X) (hba : IsIso (b ≫ a)) (hab : IsIso (a ≫ b)) : IsIso a :=
  ⟨b ≫ inv (a ≫ b), by
    simpa only [Category.assoc] using IsIso.hom_inv_id (a ≫ b), by
    have h1 : inv (b ≫ a) ≫ (b ≫ a) = 𝟙 Y := IsIso.inv_hom_id (b ≫ a)
    have h2 : (a ≫ b) ≫ inv (a ≫ b) = 𝟙 X := IsIso.hom_inv_id (a ≫ b)
    calc
      (b ≫ inv (a ≫ b)) ≫ a = (inv (b ≫ a) ≫ (b ≫ a)) ≫ (b ≫ inv (a ≫ b)) ≫ a := by
        rw [h1, Category.id_comp]
      _ = inv (b ≫ a) ≫ b ≫ ((a ≫ b) ≫ inv (a ≫ b)) ≫ a := by
        simp only [Category.assoc]
      _ = inv (b ≫ a) ≫ (b ≫ a) := by
        rw [h2, Category.id_comp]
      _ = 𝟙 Y := h1⟩

private theorem isIso_homMk_of_isCartesianEdge_fiber {X S : SSet.{u}} {p : X ⟶ S}
    [InnerFibration p] {s : (Δ[0] : SSet.{u}) ⟶ S}
    {x y : (pullback p s) _⦋0⦌}
    (e : (pullback p s).Edge x y)
    (he : IsCartesianEdge (pullback.snd p s) (SSet.yonedaEquiv.symm e.edge)) :
    let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
    IsIso (HomotopyCategory.homMk e) := by
  let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
  apply (isIso_homMk_iff_nonempty_invStruct e).2
  exact (isCartesianEdge_iff_invStruct_of_isTerminal (pullback.snd p s)
    stdSimplex.isTerminalObj₀ e).1 ((isCartesianEdge_iff_shared _ _).1 he)

private theorem isCartesianEdge_fiber_of_isIso_homMk {X S : SSet.{u}} {p : X ⟶ S}
    [InnerFibration p] {s : (Δ[0] : SSet.{u}) ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ pullback p s}
    (he : let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))) :
    IsCartesianEdge (pullback.snd p s) e := by
  let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
  have hInv := (isIso_homMk_iff_nonempty_invStruct _).1 he
  have hSh := (isCartesianEdge_iff_invStruct_of_isTerminal (pullback.snd p s)
    stdSimplex.isTerminalObj₀ _).2 hInv
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at hSh
  exact (isCartesianEdge_iff_shared _ _).2 hSh

private theorem homMk_comp_of_triangle {C : SSet.{u}} [C.Quasicategory]
    (α : (Δ[2] : SSet.{u}) ⟶ C) {x y z : C _⦋0⦌}
    (e₂ : C.Edge x y) (e₀ : C.Edge y z) (e₁ : C.Edge x z)
    (h₂ : e₂.edge = SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ α))
    (h₀ : e₀.edge = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ α))
    (h₁ : e₁.edge = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ α)) :
    HomotopyCategory.homMk e₂ ≫ HomotopyCategory.homMk e₀ = HomotopyCategory.homMk e₁ :=
  HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv α)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁]))

/-- Given mutual composition triangles in the strict fibers `pullback p s` and `pullback q s`
whose long edges are fiber-Cartesian and where `rs ≫ fs` is a categorical equivalence on the
target fiber, the vertical edge `u` is `q`-Cartesian. -/
private theorem isCartesianEdge_vertical_of_mutual_fiber_triangles
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (hf : f ≫ q = p) {r : Y ⟶ X} (hr : r ≫ p = q)
    {s : (Δ[0] : SSet.{u}) ⟶ S}
    {u : (Δ[1] : SSet.{u}) ⟶ Y} (huq : u ≫ q = stdSimplex.σ (0 : Fin 1) ≫ s)
    (αY : (Δ[2] : SSet.{u}) ⟶ pullback q s)
    (αX : (Δ[2] : SSet.{u}) ⟶ pullback p s)
    (hαYCart : IsCartesianEdge (pullback.snd q s) (stdSimplex.δ (1 : Fin 3) ≫ αY))
    (hαXCart : IsCartesianEdge (pullback.snd p s) (stdSimplex.δ (1 : Fin 3) ≫ αX))
    (haY_eq : stdSimplex.δ (0 : Fin 3) ≫ αY =
      pullback.lift u (stdSimplex.σ 0) huq ≫ baseChangeMap hr s ≫ baseChangeMap hf s)
    (hαXf₂ : stdSimplex.δ (2 : Fin 3) ≫ (αX ≫ baseChangeMap hf s) = stdSimplex.δ (0 : Fin 3) ≫ αY)
    (hαXf₀ : stdSimplex.δ (0 : Fin 3) ≫ (αX ≫ baseChangeMap hf s) = stdSimplex.δ (2 : Fin 3) ≫ αY)
    (hEquivRF : SimplicialMap.IsCategoricalEquivalence (baseChangeMap hr s ≫ baseChangeMap hf s)) :
    IsCartesianEdge q u := by
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration q := hq.innerFibration
  let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
  let : (pullback q s).Quasicategory := quasicategory_of_innerFibration (pullback.snd q s)
  let fs : pullback p s ⟶ pullback q s := baseChangeMap hf s
  let rs : pullback q s ⟶ pullback p s := baseChangeMap hr s
  let uFib : (Δ[1] : SSet.{u}) ⟶ pullback q s := pullback.lift u (stdSimplex.σ 0) huq
  let aY : (Δ[1] : SSet.{u}) ⟶ pullback q s := stdSimplex.δ (0 : Fin 3) ≫ αY
  let bY : (Δ[1] : SSet.{u}) ⟶ pullback q s := stdSimplex.δ (2 : Fin 3) ≫ αY
  let x₀ : (pullback q s) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ aY)
  let x₁ : (pullback q s) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ aY)
  have hbY_src : (pullback q s).δ (1 : Fin 2) (SSet.yonedaEquiv bY) = x₁ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [x₁, aY, bY]
    rw [← hαXf₂, ← hαXf₀]
    exact congrArg SSet.yonedaEquiv (by simp only [← Category.assoc, δ_zero_comp_δ_two])
  have hbY_tgt : (pullback q s).δ (0 : Fin 2) (SSet.yonedaEquiv bY) = x₀ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [x₀, aY, bY]
    exact congrArg SSet.yonedaEquiv (by simp only [← Category.assoc, δ_zero_comp_δ_two])
  let eA : (pullback q s).Edge x₀ x₁ :=
    ⟨SSet.yonedaEquiv aY, (stdSimplex.yonedaEquiv_δ_comp _ _).symm,
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm⟩
  let eB : (pullback q s).Edge x₁ x₀ := ⟨SSet.yonedaEquiv bY, hbY_src, hbY_tgt⟩
  let wBA : (pullback q s).Edge x₁ x₁ :=
    ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ αY), by
      change (pullback q s).δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ αY)) = x₁
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← δ_one_comp_δ_two,
        Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
      exact hbY_src, by
      change (pullback q s).δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ αY)) = x₁
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_δ_one,
        Category.assoc]⟩
  let wAB : (pullback q s).Edge x₀ x₀ :=
    ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ (αX ≫ fs)), by
      change (pullback q s).δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ (αX ≫ fs))) = x₀
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← δ_one_comp_δ_two,
        Category.assoc, hαXf₂], by
      change (pullback q s).δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ (αX ≫ fs))) = x₀
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_δ_one,
        Category.assoc, hαXf₀, stdSimplex.yonedaEquiv_δ_comp]
      exact hbY_tgt⟩
  have hCompBA : HomotopyCategory.homMk eB ≫ HomotopyCategory.homMk eA =
      HomotopyCategory.homMk wBA :=
    homMk_comp_of_triangle αY eB eA wBA rfl rfl rfl
  have hCompAB : HomotopyCategory.homMk eA ≫ HomotopyCategory.homMk eB =
      HomotopyCategory.homMk wAB :=
    homMk_comp_of_triangle (αX ≫ fs) eA eB wAB
      (congrArg SSet.yonedaEquiv hαXf₂.symm) (congrArg SSet.yonedaEquiv hαXf₀.symm) rfl
  have hIsoBA : IsIso (HomotopyCategory.homMk eB ≫ HomotopyCategory.homMk eA) := by
    rw [hCompBA]
    exact isIso_homMk_of_isCartesianEdge_fiber wBA (by
      change IsCartesianEdge (pullback.snd q s)
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ αY)))
      rw [Equiv.symm_apply_apply]
      exact hαYCart)
  have hIsoX : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ αX)))) :=
    isIso_homMk_of_isCartesianEdge_fiber _ (by
      change IsCartesianEdge (pullback.snd p s)
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ αX)))
      rw [Equiv.symm_apply_apply]
      exact hαXCart)
  have hIsoAB : IsIso (HomotopyCategory.homMk eA ≫ HomotopyCategory.homMk eB) := by
    rw [hCompAB]
    have hMapInv : Nonempty wAB.InvStruct := by
      obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIsoX
      exact ⟨(I.map fs).ofEq (by
        rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
        rfl)⟩
    exact (isIso_homMk_iff_nonempty_invStruct wAB).2 hMapInv
  have hIsoEA : IsIso (HomotopyCategory.homMk eA) :=
    isIso_of_isIso_comp_both (HomotopyCategory.homMk eA) (HomotopyCategory.homMk eB) hIsoBA hIsoAB
  let : (mapHomotopyCategory (rs ≫ fs)).IsEquivalence := hEquivRF.isEquivalence_mapHomotopyCategory
  have hIsoMapU : IsIso ((mapHomotopyCategory (rs ≫ fs)).map
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv uFib)))) := by
    rw [mapHomotopyCategory_map_homMk]
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct eA).1 hIsoEA
    exact ⟨I.ofEq (by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← haY_eq]
      rfl)⟩
  have hIsoU : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv uFib))) :=
    isIso_of_reflects_iso _ (mapHomotopyCategory (rs ≫ fs))
  have huFibCart : IsCartesianEdge (pullback.snd q s) uFib :=
    isCartesianEdge_fiber_of_isIso_homMk hIsoU
  have huEq : uFib ≫ pullback.fst q s = u := pullback.lift_fst _ _ _
  rw [← huEq]
  exact (hq.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q s) uFib).1 huFibCart

private theorem overPullback_map_left_eq_baseChangeMap {X Y S T : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} (hf : f ≫ q = p) (t : T ⟶ S) :
    ((Over.pullback t).map (Over.homMk (U := Over.mk p) (V := Over.mk q) f hf)).left =
      baseChangeMap hf t := by
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ pullback.fst q t = baseChangeMap hf t ≫ pullback.fst q t
    rw [pullback.lift_fst, baseChangeMap_fst]
    rfl
  · change pullback.lift _ _ _ ≫ pullback.snd q t = baseChangeMap hf t ≫ pullback.snd q t
    rw [pullback.lift_snd, baseChangeMap_snd]
    rfl

private theorem isCartesianEdge_comp_of_coherentInverse_fiberEquiv
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (hf : f ≫ q = p) {r : Y ⟶ X} (hr : r ≫ p = q)
    (HX : X ⊗ coherentIso.{u} ⟶ X) (HY : Y ⊗ coherentIso.{u} ⟶ Y)
    (hHX : HX ≫ p = fst _ _ ≫ p) (hHY : HY ≫ q = fst _ _ ≫ q)
    (hX₀ : lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ HX = f ≫ r)
    (hX₁ : lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ HX = 𝟙 X)
    (hY₀ : lift (𝟙 Y) (SSet.const coherentIso.x₀) ≫ HY = r ≫ f)
    (hY₁ : lift (𝟙 Y) (SSet.const coherentIso.x₁) ≫ HY = 𝟙 Y)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap hf s) := by
  rw [← overPullback_map_left_eq_baseChangeMap hf s]
  exact SimplicialSliceCylinder.isCategoricalEquivalence_vertexFiber_of_coherentInverse
    s hp hq (Over.homMk (U := Over.mk p) (V := Over.mk q) f hf)
    (Over.homMk (U := Over.mk q) (V := Over.mk p) r hr)
    HX HY hHX hHY hX₀ hX₁ hY₀ hY₁

/-- An unmarked map over `S` between Cartesian fibrations that admits a coherent
homotopy inverse over `S` automatically preserves Cartesian edges. -/
theorem isCartesianEdge_comp_of_coherentInverse
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (hf : f ≫ q = p) {r : Y ⟶ X} (hr : r ≫ p = q)
    (HX : X ⊗ coherentIso.{u} ⟶ X) (HY : Y ⊗ coherentIso.{u} ⟶ Y)
    (hHX : HX ≫ p = fst _ _ ≫ p) (hHY : HY ≫ q = fst _ _ ≫ q)
    (hX₀ : lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ HX = f ≫ r)
    (hX₁ : lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ HX = 𝟙 X)
    (hY₀ : lift (𝟙 Y) (SSet.const coherentIso.x₀) ≫ HY = r ≫ f)
    (hY₁ : lift (𝟙 Y) (SSet.const coherentIso.x₁) ≫ HY = 𝟙 Y)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCartesianEdge p e) :
    IsCartesianEdge q (e ≫ f) := by
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration q := hq.innerFibration
  obtain ⟨H₁, h₁Zero, h₁One, h₁Vert⟩ :=
    exists_cartesianIntervalCylinder_of_coherentCylinder hp HX hHX hX₀ hX₁
  obtain ⟨H₂, h₂Zero, h₂One, h₂Vert⟩ :=
    exists_cartesianIntervalCylinder_of_coherentCylinder hq HY hHY hY₀ hY₁
  have hefr : IsCartesianEdge p (e ≫ f ≫ r) :=
    SimplicialSliceCylinder.isCartesianEdge_comp_of_cartesianCylinder_to_id
      hp H₁ h₁Vert h₁Zero h₁One he
  let eS : (Δ[1] : SSet.{u}) ⟶ S := e ≫ p
  have hTgt : (stdSimplex.δ (0 : Fin 2) ≫ e ≫ f) ≫ q = stdSimplex.δ (0 : Fin 2) ≫ eS := by
    simp only [eS, Category.assoc, hf]
  obtain ⟨c, hcTgt, hcBase, hc⟩ := hq.2 eS (stdSimplex.δ (0 : Fin 2) ≫ e ≫ f) hTgt
  have hefq : (e ≫ f) ≫ q = eS := by rw [Category.assoc, hf]
  obtain ⟨σ, hσ₀, hσ₁, hσq⟩ :=
    exists_triangle_of_isCartesianEdge q hc hcTgt (hcBase.trans hefq.symm)
  rw [hefq] at hσq
  have hcrf : IsCartesianEdge q (c ≫ r ≫ f) :=
    SimplicialSliceCylinder.isCartesianEdge_comp_of_cartesianCylinder_to_id
      hq H₂ h₂Vert h₂Zero h₂One hc
  let u : (Δ[1] : SSet.{u}) ⟶ Y := stdSimplex.δ (2 : Fin 3) ≫ σ
  suffices hu : IsCartesianEdge q u by
    have h := (hq.isCartesianEdge_first_iff_long σ (hσ₀.symm ▸ hc)).1 hu
    rwa [hσ₁] at h
  have hcrTgt : stdSimplex.δ (0 : Fin 2) ≫ e ≫ f ≫ r = stdSimplex.δ (0 : Fin 2) ≫ c ≫ r := by
    simpa only [Category.assoc] using congrArg (· ≫ r) hcTgt.symm
  have hcrBase : (e ≫ f ≫ r) ≫ p = (c ≫ r) ≫ p := by
    simp only [Category.assoc, hr, hf, hcBase, eS]
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := exists_triangle_of_isCartesianEdge p hefr hcrTgt hcrBase
  have hcrp : (c ≫ r) ≫ p = eS := by rw [Category.assoc, hr, hcBase]
  rw [hcrp] at hτp
  let s : (Δ[0] : SSet.{u}) ⟶ S := stdSimplex.δ (1 : Fin 2) ≫ eS
  have huq : u ≫ q = stdSimplex.σ (0 : Fin 1) ≫ s := by
    dsimp only [u, s]
    rw [Category.assoc, hσq, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have hσr₀ : stdSimplex.δ (0 : Fin 3) ≫ (σ ≫ r) = c ≫ r := by rw [← Category.assoc, hσ₀]
  have hσr₁ : stdSimplex.δ (1 : Fin 3) ≫ (σ ≫ r) = e ≫ f ≫ r := by
    rw [← Category.assoc, hσ₁, Category.assoc]
  have hσrp : (σ ≫ r) ≫ p = stdSimplex.σ (0 : Fin 2) ≫ eS := by rw [Category.assoc, hr, hσq]
  have hσrf₀ : stdSimplex.δ (0 : Fin 3) ≫ (σ ≫ r ≫ f) = c ≫ r ≫ f := by
    rw [← Category.assoc, hσ₀]
  have hσrf₁ : stdSimplex.δ (1 : Fin 3) ≫ (σ ≫ r ≫ f) = e ≫ f ≫ r ≫ f := by
    rw [← Category.assoc, hσ₁, Category.assoc]
  have hσrfq : (σ ≫ r ≫ f) ≫ q = stdSimplex.σ (0 : Fin 2) ≫ eS := by
    rw [Category.assoc, Category.assoc, hf, hr, hσq]
  have hτf₀ : stdSimplex.δ (0 : Fin 3) ≫ (τ ≫ f) = e ≫ f ≫ r ≫ f := by
    rw [← Category.assoc, hτ₀, Category.assoc, Category.assoc]
  have hτf₁ : stdSimplex.δ (1 : Fin 3) ≫ (τ ≫ f) = c ≫ r ≫ f := by
    rw [← Category.assoc, hτ₁, Category.assoc]
  have hτfq : (τ ≫ f) ≫ q = stdSimplex.σ (0 : Fin 2) ≫ eS := by
    rw [Category.assoc, hf, hτp]
  obtain ⟨αY, hαY₂, hαY₀, hαYCart⟩ :=
    exists_cartesian_comp_of_mutual_triangles (s := s) hq rfl hcrf hσrf₀ hσrf₁ hσrfq hτf₀ hτf₁ hτfq
  obtain ⟨αX, hαX₂, hαX₀, hαXCart⟩ :=
    exists_cartesian_comp_of_mutual_triangles (s := s) hp rfl hefr hτ₀ hτ₁ hτp hσr₀ hσr₁ hσrp
  have haY_eq : stdSimplex.δ (0 : Fin 3) ≫ αY =
      pullback.lift u (stdSimplex.σ 0) huq ≫ baseChangeMap hr s ≫ baseChangeMap hf s := by
    apply pullback.hom_ext
    · rw [hαY₀, Category.assoc, Category.assoc, baseChangeMap_fst, ← Category.assoc,
        baseChangeMap_fst_assoc, pullback.lift_fst_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hαXf₂ : stdSimplex.δ (2 : Fin 3) ≫ (αX ≫ baseChangeMap hf s) =
      stdSimplex.δ (0 : Fin 3) ≫ αY := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, baseChangeMap_fst, ← Category.assoc,
        ← Category.assoc, hαX₂, hαY₀]
      simp only [Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hαXf₀ : stdSimplex.δ (0 : Fin 3) ≫ (αX ≫ baseChangeMap hf s) =
      stdSimplex.δ (2 : Fin 3) ≫ αY := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, baseChangeMap_fst, ← Category.assoc,
        ← Category.assoc, hαX₀, hαY₂]
      simp only [Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hEquivF : SimplicialMap.IsCategoricalEquivalence (baseChangeMap hf s) :=
    isCartesianEdge_comp_of_coherentInverse_fiberEquiv hp hq hf hr HX HY hHX hHY hX₀ hX₁ hY₀ hY₁ s
  have hEquivR : SimplicialMap.IsCategoricalEquivalence (baseChangeMap hr s) :=
    isCartesianEdge_comp_of_coherentInverse_fiberEquiv hq hp hr hf HY HX hHY hHX hY₀ hY₁ hX₀ hX₁ s
  exact isCartesianEdge_vertical_of_mutual_fiber_triangles hp hq hf hr huq
    αY αX hαYCart hαXCart haY_eq hαXf₂ hαXf₀ (hEquivR.comp hEquivF)

/-! ### Unmarked strong homotopies in the slice over `S` -/

namespace MarkedSSet

/-- Every strong homotopy in `MarkedSSetOver S` induces an underlying coherent
cylinder over `S`. -/
theorem exists_coherentCylinder_of_stronglyHomotopic {S : SSet.{u}} {X Y : MarkedSSetOver S}
    {f g : X ⟶ Y} (h : StronglyHomotopic f g) :
    ∃ H : X.left.obj ⊗ coherentIso.{u} ⟶ Y.left.obj,
      H ≫ Y.hom.hom = fst _ _ ≫ X.hom.hom ∧
      lift (𝟙 X.left.obj) (SSet.const coherentIso.x₀) ≫ H = f.left.hom ∧
      lift (𝟙 X.left.obj) (SSet.const coherentIso.x₁) ≫ H = g.left.hom := by
  obtain ⟨k, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso f g).1 h
  let F := flatMapOverEquiv coherentIso.{u} X Y k
  let H : coherentIso.{u} ⊗ X.left.obj ⟶ Y.left.obj := F.1.hom
  have endpoint (j : coherentIso.{u} _⦋0⦌) (a : X ⟶ Y)
      (ha : SSet.const j ≫ k = flatMapOverVertexEquiv X Y a) :
      lift (𝟙 X.left.obj) (SSet.const j) ≫ (β_ X.left.obj coherentIso.{u}).hom ≫ H =
        a.left.hom := by
    have hF := flatMapOverEquiv_comp_parameter X Y (SSet.const j : (Δ[0] : SSet.{u}) ⟶ _) k
    rw [ha, flatMapOverEquiv_vertex] at hF
    have hFamily : ((SSet.const j : (Δ[0] : SSet.{u}) ⟶ _) ▷ X.left.obj) ≫ H =
        snd _ _ ≫ a.left.hom := by
      have hUnderlying := (congrArg Hom.hom hF).symm
      simp only [comp_hom, whiskerRight_hom, snd_hom] at hUnderlying
      exact hUnderlying
    let pt := stdSimplex.isTerminalObj₀.from X.left.obj
    have hLift : lift (𝟙 X.left.obj) (SSet.const j) ≫ (β_ X.left.obj coherentIso.{u}).hom =
        lift pt (𝟙 X.left.obj) ≫ (SSet.const j ▷ X.left.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp
    rw [← Category.assoc, hLift, Category.assoc, hFamily,
      ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  refine ⟨(β_ X.left.obj coherentIso.{u}).hom ≫ H, ?_,
    endpoint coherentIso.x₀ f h₀, endpoint coherentIso.x₁ g h₁⟩
  have hBase : H ≫ Y.hom.hom = snd _ _ ≫ X.hom.hom := congrArg Hom.hom F.2
  rw [Category.assoc, hBase, ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd]

/-- Strong homotopy between minimally marked slice maps is equivalent to a
coherent cylinder over `S`. -/
theorem stronglyHomotopic_flatOver_iff_coherentCylinder {S : SSet.{u}} {A B : Over S}
    (f g : A ⟶ B) :
    StronglyHomotopic ((flatOver S).map f) ((flatOver S).map g) ↔
      ∃ H : A.left ⊗ coherentIso.{u} ⟶ B.left,
        H ≫ B.hom = fst _ _ ≫ A.hom ∧
        lift (𝟙 A.left) (SSet.const coherentIso.x₀) ≫ H = f.left ∧
        lift (𝟙 A.left) (SSet.const coherentIso.x₁) ≫ H = g.left := by
  constructor
  · intro h
    obtain ⟨H, hBase, h₀, h₁⟩ := exists_coherentCylinder_of_stronglyHomotopic h
    exact ⟨H, hBase, h₀, h₁⟩
  · rintro ⟨H, hBase, h₀, h₁⟩
    let X := (flatOver S).obj A
    let Y := (flatOver S).obj B
    let H' : flat.obj coherentIso.{u} ⊗ X.left ⟶ Y.left :=
      { hom := (β_ A.left coherentIso.{u}).inv ≫ H
        map_mem := by
          intro e he
          rcases he with ⟨⟨c, hc⟩, ⟨a, ha⟩⟩
          let e' : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} ⊗ A.left := e
          have hc' : SSet.const c = e' ≫ fst coherentIso.{u} A.left := hc
          have ha' : SSet.const a = e' ≫ snd coherentIso.{u} A.left := ha
          have heConst : e' = SSet.const (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [← hc']
              have h0 := congrArg (fun m : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} ↦
                SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) hc'
              rw [SSet.comp_const, SSet.yonedaEquiv_const] at h0
              have h1 : (SSet.const (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
                  (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} ⊗ A.left) ≫ fst coherentIso.{u} A.left =
                  SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e' ≫ fst coherentIso.{u} A.left)) := by
                rw [SSet.const_comp]
                congr 1
                rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
                rfl
              rw [h1, ← h0]
            · rw [← ha']
              have h0 := congrArg (fun m : (Δ[1] : SSet.{u}) ⟶ A.left ↦
                SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) ha'
              rw [SSet.comp_const, SSet.yonedaEquiv_const] at h0
              have h1 : (SSet.const (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
                  (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} ⊗ A.left) ≫ snd coherentIso.{u} A.left =
                  SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e' ≫ snd coherentIso.{u} A.left)) := by
                rw [SSet.const_comp]
                congr 1
                rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
                rfl
              rw [h1, ← h0]
          change e' ≫ ((β_ A.left coherentIso.{u}).inv ≫ H) ∈ (flat.obj B.left).marked
          rw [heConst, SSet.const_comp]
          exact (flat.obj B.left).const_mem _ }
    have hH'Base : H' ≫ Y.hom = snd (flat.obj coherentIso.{u}) X.left ≫ X.hom := by
      apply MarkedSSet.hom_ext
      change ((β_ A.left coherentIso.{u}).inv ≫ H) ≫ B.hom = snd coherentIso.{u} A.left ≫ A.hom
      rw [Category.assoc, hBase, ← Category.assoc, CartesianMonoidalCategory.braiding_inv_fst]
    let k : coherentIso.{u} ⟶ (flatMapOver X Y : SSet.{u}) :=
      (flatMapOverEquiv coherentIso.{u} X Y).symm ⟨H', hH'Base⟩
    have hk : (flatMapOverEquiv coherentIso.{u} X Y k).1 = H' := by
      dsimp only [k]
      rw [Equiv.apply_symm_apply]
    have checkEnd (j : coherentIso.{u} _⦋0⦌) (m : A ⟶ B)
        (hm : lift (𝟙 A.left) (SSet.const j) ≫ H = m.left) :
        SSet.const j ≫ k = flatMapOverVertexEquiv X Y ((flatOver S).map m) := by
      apply (flatMapOverEquiv (Δ[0] : SSet.{u}) X Y).injective
      apply Subtype.ext
      rw [flatMapOverEquiv_comp_parameter, flatMapOverEquiv_vertex, hk]
      apply MarkedSSet.hom_ext
      change ((SSet.const j : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ▷ A.left) ≫
        (β_ A.left coherentIso.{u}).inv ≫ H = snd (Δ[0] : SSet.{u}) A.left ≫ m.left
      have hSwap : ((SSet.const j : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ▷ A.left) ≫
          (β_ A.left coherentIso.{u}).inv =
          snd (Δ[0] : SSet.{u}) A.left ≫ lift (𝟙 A.left) (SSet.const j) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.comp_const]
      rw [← Category.assoc, hSwap, Category.assoc, hm]
    exact (stronglyHomotopic_iff_coherentIso _ _).2
      ⟨k, checkEnd coherentIso.x₀ f h₀, checkEnd coherentIso.x₁ g h₁⟩

/-- **HTT Proposition 3.1.3.5 for an unmarked diagram `X ⟶ Y ⟶ S`.**
Without assuming Cartesian-edge preservation a priori, (1) inducing a Cartesian
equivalence `X♮ ⟶ Y♮`, (2a) lifting to a marked strong homotopy inverse,
(2b) admitting an unmarked strong homotopy inverse over `S`, and
(3') preserving Cartesian edges while inducing categorical equivalences on all
strict vertex fibers are all equivalent. -/
theorem unmarkedCartesianEquivalence_tfae
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    List.TFAE
      [∃ m : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q,
        m.left.hom = f ∧ IsCartesianEquivalence m,
       ∃ (m : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
         (r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p),
        m.left.hom = f ∧ StronglyHomotopic (m ≫ r) (𝟙 _) ∧ StronglyHomotopic (r ≫ m) (𝟙 _),
       ∃ r : Over.mk q ⟶ Over.mk p,
        StronglyHomotopic ((flatOver S).map ((Over.homMk (V := Over.mk q) f hf) ≫ r)) (𝟙 _) ∧
        StronglyHomotopic ((flatOver S).map (r ≫ (Over.homMk (V := Over.mk q) f hf))) (𝟙 _),
       (∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) ∧
       (∀ s : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence (baseChangeMap hf s))] := by
  let fOver : Over.mk p ⟶ Over.mk q := Over.homMk f hf
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨m, hmf, hm⟩
      obtain ⟨r, hL, hR⟩ := ((cartesianEquivalence_tfae hp hq m).out 1 2).1 hm
      exact ⟨m, r, hmf, hL, hR⟩
    · rintro ⟨m, r, hmf, hL, hR⟩
      have h12 := (cartesianEquivalence_tfae hp hq m).out 1 2
      exact ⟨m, hmf, h12.2 ⟨r, hL, hR⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨m, r, hmf, hL, hR⟩
    obtain ⟨HX, hHX, hX₀, hX₁⟩ := exists_coherentCylinder_of_stronglyHomotopic hL
    obtain ⟨HY, hHY, hY₀, hY₁⟩ := exists_coherentCylinder_of_stronglyHomotopic hR
    let r' : Over.mk q ⟶ Over.mk p := Over.homMk r.left.hom (congrArg Hom.hom (Over.w r))
    have hX₀' : lift (𝟙 (Over.mk p).left) (SSet.const coherentIso.x₀) ≫ HX = (fOver ≫ r').left :=
      hX₀.trans (by
        change (m.left ≫ r.left).hom = f ≫ r.left.hom
        rw [comp_hom, hmf]
        rfl)
    have hY₀' : lift (𝟙 (Over.mk q).left) (SSet.const coherentIso.x₀) ≫ HY = (r' ≫ fOver).left :=
      hY₀.trans (by
        change (r.left ≫ m.left).hom = r.left.hom ≫ f
        rw [comp_hom, hmf]
        rfl)
    refine ⟨r', ?_, ?_⟩
    · rw [show (𝟙 ((flatOver S).obj (Over.mk p))) = (flatOver S).map (𝟙 (Over.mk p)) from
        ((flatOver S).map_id _).symm]
      exact (stronglyHomotopic_flatOver_iff_coherentCylinder (fOver ≫ r') (𝟙 _)).2
        ⟨HX, hHX, hX₀', hX₁⟩
    · rw [show (𝟙 ((flatOver S).obj (Over.mk q))) = (flatOver S).map (𝟙 (Over.mk q)) from
        ((flatOver S).map_id _).symm]
      exact (stronglyHomotopic_flatOver_iff_coherentCylinder (r' ≫ fOver) (𝟙 _)).2
        ⟨HY, hHY, hY₀', hY₁⟩
  tfae_have 3 → 4 := by
    rintro ⟨r, hL, hR⟩
    rw [show (𝟙 ((flatOver S).obj (Over.mk p))) = (flatOver S).map (𝟙 (Over.mk p)) from
      ((flatOver S).map_id _).symm] at hL
    rw [show (𝟙 ((flatOver S).obj (Over.mk q))) = (flatOver S).map (𝟙 (Over.mk q)) from
      ((flatOver S).map_id _).symm] at hR
    obtain ⟨HX, hHX, hX₀, hX₁⟩ :=
      (stronglyHomotopic_flatOver_iff_coherentCylinder (fOver ≫ r) (𝟙 _)).1 hL
    obtain ⟨HY, hHY, hY₀, hY₁⟩ :=
      (stronglyHomotopic_flatOver_iff_coherentCylinder (r ≫ fOver) (𝟙 _)).1 hR
    refine ⟨fun e he ↦ isCartesianEdge_comp_of_coherentInverse hp hq hf r.w HX HY hHX hHY
      hX₀ hX₁ hY₀ hY₁ he, fun s ↦ ?_⟩
    exact SimplicialSliceCylinder.isCategoricalEquivalence_vertexFiber_of_coherentInverse
      s hp hq fOver r HX HY hHX hHY hX₀ hX₁ hY₀ hY₁
  tfae_have 4 → 1 := by
    rintro ⟨hPres, hFib⟩
    let m : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q :=
      (naturalOverHomEquiv hp hq).symm ⟨fOver, hPres⟩
    have h13 := (cartesianEquivalence_tfae hp hq m).out 1 3
    exact ⟨m, rfl, h13.2 hFib⟩
  tfae_finish

/-- Over a Kan complex, every map between Cartesian fibrations automatically
preserves Cartesian edges, so the literal printed three-way equivalence of
HTT Proposition 3.1.3.5 holds unconditionally. -/
theorem cartesianEquivalence_tfae_of_kanBase
    {X Y S : SSet.{u}} [S.KanComplex] {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    List.TFAE
      [∃ m : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q,
        m.left.hom = f ∧ IsCartesianEquivalence m,
       ∃ r : Over.mk q ⟶ Over.mk p,
        StronglyHomotopic ((flatOver S).map ((Over.homMk (V := Over.mk q) f hf) ≫ r)) (𝟙 _) ∧
        StronglyHomotopic ((flatOver S).map (r ≫ (Over.homMk (V := Over.mk q) f hf))) (𝟙 _),
       ∀ s : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence (baseChangeMap hf s)] := by
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration q := hq.innerFibration
  have hPres : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f) := by
    intro e he
    obtain ⟨inv⟩ := (isCartesianEdge_iff_invStruct_of_kanBase p e).1 he
    apply (isCartesianEdge_iff_invStruct_of_kanBase q (e ≫ f)).2
    exact ⟨(inv.map f).ofEq (by rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp])⟩
  have hAll := unmarkedCartesianEquivalence_tfae hp hq f hf
  tfae_have 1 ↔ 2 := hAll.out 1 3
  tfae_have 2 ↔ 3 := by
    have h34 := hAll.out 3 4
    exact h34.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hPres, h⟩⟩
  tfae_finish

/-- When the target fibration `q : Y ⟶ S` is a right fibration, every edge of `Y`
is `q`-Cartesian, so the literal printed three-way equivalence of
HTT Proposition 3.1.3.5 holds unconditionally. -/
theorem cartesianEquivalence_tfae_of_isRightFibration
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsRightFibration q)
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    let hqC : IsCartesianFibration q :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq).1
    List.TFAE
      [∃ m : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hqC) q,
        m.left.hom = f ∧ IsCartesianEquivalence m,
       ∃ r : Over.mk q ⟶ Over.mk p,
        StronglyHomotopic ((flatOver S).map ((Over.homMk (V := Over.mk q) f hf) ≫ r)) (𝟙 _) ∧
        StronglyHomotopic ((flatOver S).map (r ≫ (Over.homMk (V := Over.mk q) f hf))) (𝟙 _),
       ∀ s : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence (baseChangeMap hf s)] := by
  intro hqC
  have hPres : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f) :=
    fun e _ ↦ ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq).2 (e ≫ f)
  have hAll := unmarkedCartesianEquivalence_tfae hp hqC f hf
  tfae_have 1 ↔ 2 := hAll.out 1 3
  tfae_have 2 ↔ 3 := by
    have h34 := hAll.out 3 4
    exact h34.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hPres, h⟩⟩
  tfae_finish

/-- Formal refutation of the literal printed implications `(3) ⇒ (1)` and `(3) ⇒ (2)` of
HTT Proposition 3.1.3.5 without Cartesian-edge preservation: a comparison of Cartesian
fibrations can induce categorical equivalences (in fact isomorphisms) on every strict vertex
fiber while failing both to induce a Cartesian equivalence `X♮ ⟶ Y♮` and to admit an unmarked
strong homotopy inverse over the base. -/
theorem exists_fiberwiseEquiv_not_unmarkedStrongInverse :
    ∃ (X Y S : SSet.{0}) (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (w : f ≫ q = p)
      (hp : IsCartesianFibration p) (hq : IsCartesianFibration q),
      (∀ s : (Δ[0] : SSet.{0}) ⟶ S, SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s)) ∧
      (¬ ∃ m : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q,
        m.left.hom = f ∧ IsCartesianEquivalence m) ∧
      (¬ ∃ r : Over.mk q ⟶ Over.mk p,
        StronglyHomotopic ((flatOver S).map ((Over.homMk (V := Over.mk q) f w) ≫ r)) (𝟙 _) ∧
        StronglyHomotopic ((flatOver S).map (r ≫ (Over.homMk (V := Over.mk q) f w))) (𝟙 _)) := by
  obtain ⟨X, Y, S, p, q, f, w, hp, hq, hIso, e, _, he, hNotCart⟩ :=
    CartesianFiberwiseCounterexample.exists_fiberwiseIso_not_preservesCartesian
  have hFib : ∀ s : (Δ[0] : SSet.{0}) ⟶ S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s) := fun s ↦ by
    have : IsIso (baseChangeMap w s) := hIso s
    exact SimplicialMap.IsCategoricalEquivalence.of_isIso _
  have hAll := unmarkedCartesianEquivalence_tfae hp hq f w
  refine ⟨X, Y, S, p, q, f, w, hp, hq, hFib, ?_, ?_⟩
  · intro h1
    have h14 := (hAll.out 1 4).1 h1
    exact hNotCart (h14.1 e he)
  · intro h2
    have h34 := (hAll.out 3 4).1 h2
    exact hNotCart (h34.1 e he)

end MarkedSSet

end HigherToposTheory
