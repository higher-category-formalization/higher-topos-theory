module

import HigherToposTheory.Chapter5.HomotopyPullbackCompactObjects
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter1.GeometricRealizationUniverse

/-!
# Examples for HTT Lemma 5.4.5.7

Concrete positive witnesses and sharpness negative controls for
`HigherToposTheory.Chapter5.HomotopyPullbackCompactObjects`:

1. A **non-strict Joyal homotopy Cartesian square** with `P = coherentIso.{0}` and
   `X = B = Y = Δ[0]`: `coherentIso.{0}` has two distinct vertices `x₀ ≠ x₁` (so the
   square is not a strict pullback), yet HTT Lemma 5.4.5.7 yields both small
   `ℵ₀`-filtered colimits in `coherentIso.{0}` and `ℵ₀`-compactness of both distinct
   vertices `x₀` and `x₁`.
2. A **strict pullback** witness `pullback (𝟙 Δ[0]) (𝟙 Δ[0])` via
   `IsJoyalHomotopyCartesian.of_isPullback`, demonstrating clause (1), projection
   continuity, and clause (2).
3. **Sharpness negative control (Clause (1))**: replacing `coherentIso.{0}` by
   `nerve ℕ` yields a strictly commutative square of quasicategories whose cospan legs
   are `ℵ₀`-continuous, yet `nerve ℕ` does not admit small `ℵ₀`-filtered colimits
   (so the Joyal homotopy Cartesian hypothesis cannot be omitted).
4. **Sharpness negative control (Clause (2))**: in the identity Joyal homotopy Cartesian
   square on `C`, dropping the `κ`-compactness hypothesis on a projected vertex causes
   the conclusion to fail whenever that vertex is not `κ`-compact.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.HomotopyPullbackCompactObjects

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev κ : Cardinal.{0} := Cardinal.aleph0.{0}

private theorem pointSmallColimits : HasSmallKappaFilteredColimits.{0, 0, 0} Point κ := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
  intro K _ hK f
  let x : Point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  exact ⟨SSet.const x, stdSimplex.isTerminalObj₀.hom_ext _ _,
    isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible x⟩

private theorem pointIdContinuous : IsSmallKappaContinuous.{0, 0, 0} (𝟙 Point) κ :=
  ⟨pointSmallColimits, inferInstance, fun _ c hc ↦
    (congrArg (IsColimitDiagram (K := _)) (Category.comp_id c)).mpr hc⟩

private theorem pointSmallCompact (v : Point _⦋0⦌) :
    IsKappaCompactObject.{0, 0, 0} κ v := by
  rw [← SSet.yonedaEquiv_const v]
  apply (isKappaCompactObject_iff_corepresentingSpaces pointSmallColimits (SSet.const v)).2
  intro K _ hK c _
  let F := SSet.uliftFunctor.{1, 0}
  let hT : IsTerminal (F.obj Point) :=
    SSet.stdSimplex.isTerminalObj₀.ofIso (uliftStdIso.{0, 1} ⦋0⦌).symm
  let y : (F.obj Point) _⦋0⦌ :=
    SSet.yonedaEquiv ((uliftStdIso.{0, 1} ⦋0⦌).inv ≫ F.map (SSet.const v))
  let L := F.obj K
  have h : liftCorepresentingCone c =
      (SSet.const y : simplicialJoin L (Δ[0] : SSet.{1}) ⟶ F.obj Point) :=
    hT.hom_ext _ _
  change IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces (SSet.const v) :
    simplicialJoin L (Δ[0] : SSet.{1}) ⟶ spaces.{0})
  rw [h, SSet.const_comp]
  exact isColimitDiagram_const_of_isWeaklyContractible
    ((isWeaklyContractible_ulift_iff K).2 hK.isWeaklyContractible) _

/-! ### Positive witness 1: non-strict Joyal homotopy Cartesian square on `coherentIso` -/

private abbrev IsoCat : SSet.{0} := coherentIso.{0}
private abbrev toPoint : IsoCat ⟶ Point := stdSimplex.isTerminalObj₀.from IsoCat

private theorem categoricalEquivalence_toPoint : categoricalEquivalences toPoint := by
  have hcomp : coherentIso.sourceInclusion.{0} ≫ toPoint = 𝟙 Point :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact categoricalEquivalences.of_precomp coherentIso.sourceInclusion.{0} toPoint
    coherentIso.categoricalEquivalence_sourceInclusion
    (hcomp.symm ▸ categoricalEquivalences.id_mem Point)

private theorem coherentIsoSquare_homotopyCartesian :
    IsJoyalHomotopyCartesian toPoint toPoint (𝟙 Point) (𝟙 Point) := by
  have hcomm : CommSq toPoint toPoint (𝟙 Point) (𝟙 Point) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨hcomm, Point, Point, inferInstance, 𝟙 Point, 𝟙 Point, 𝟙 Point, 𝟙 Point,
    Category.id_comp _, Category.id_comp _,
    categoricalFibrations.of_isIso _, categoricalEquivalences.id_mem _,
    categoricalEquivalences.id_mem _, ?_⟩
  let isoPb : pullback (𝟙 Point) (𝟙 Point) ≅ Point :=
    (IsPullback.of_hasPullback (𝟙 Point) (𝟙 Point)).isoPullback.symm ≪≫
      asIso (pullback.fst (𝟙 Point) (𝟙 Point))
  have hgap : joyalPullbackGap hcomm (𝟙 Point) (𝟙 Point) (Category.id_comp _) (Category.id_comp _) ≫
      pullback.fst (𝟙 Point) (𝟙 Point) = toPoint := by
    rw [joyalPullbackGap_fst, Category.comp_id]
  exact categoricalEquivalences.of_postcomp _ (pullback.fst (𝟙 Point) (𝟙 Point))
    (categoricalEquivalences.of_isIso _) (hgap.symm ▸ categoricalEquivalence_toPoint)

/-- Positive witness (non-strict Joyal homotopy pullback): `coherentIso.{0}` has two
distinct vertices `x₀ ≠ x₁` (so `coherentIso.{0} ⟶ Δ[0]` is not an isomorphism and the
square is not a strict pullback), yet HTT Lemma 5.4.5.7 yields small `ℵ₀`-filtered
colimits in `coherentIso.{0}` and `ℵ₀`-compactness of both `x₀` and `x₁`. -/
example :
    coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} ∧
    HasSmallKappaFilteredColimits.{0, 0, 0} IsoCat κ ∧
    IsKappaCompactObject.{0, 0, 0} κ coherentIso.x₀.{0} ∧
    IsKappaCompactObject.{0, 0, 0} κ coherentIso.x₁.{0} := by
  have hBoth := coherentIsoSquare_homotopyCartesian.smallKappaFilteredColimits_and_compactObjects_of_isSmallKappaContinuous
    pointIdContinuous pointIdContinuous
  refine ⟨?_, hBoth.1,
    hBoth.2 coherentIso.x₀.{0} (pointSmallCompact _) (pointSmallCompact _) (pointSmallCompact _),
    hBoth.2 coherentIso.x₁.{0} (pointSmallCompact _) (pointSmallCompact _) (pointSmallCompact _)⟩
  intro he
  exact Bool.false_ne_true (congrArg (fun x : IsoCat _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) he)

/-! ### Positive witness 2: strict pullback witness -/

/-- Positive witness (strict pullback): `pullback (𝟙 Δ[0]) (𝟙 Δ[0])` inherits small
`ℵ₀`-filtered colimits, `ℵ₀`-continuous projections, and `ℵ₀`-compactness of every
vertex via `IsJoyalHomotopyCartesian.of_isPullback`. -/
example :
    HasSmallKappaFilteredColimits.{0, 0, 0} (pullback (𝟙 Point) (𝟙 Point)) κ ∧
    IsSmallKappaContinuous.{0, 0, 0} (pullback.fst (𝟙 Point) (𝟙 Point)) κ ∧
    IsSmallKappaContinuous.{0, 0, 0} (pullback.snd (𝟙 Point) (𝟙 Point)) κ ∧
    ∀ v : (pullback (𝟙 Point) (𝟙 Point)) _⦋0⦌, IsKappaCompactObject.{0, 0, 0} κ v := by
  let : (pullback (𝟙 Point) (𝟙 Point)).Quasicategory := by
    have h := categoricalFibrations.of_isIso (pullback.fst (𝟙 Point) (𝟙 Point))
    let : InnerFibration (pullback.fst (𝟙 Point) (𝟙 Point)) :=
      ((quasicategoryIsofibrations_iff _).1
        ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 h)).1
    exact quasicategory_of_innerFibration (pullback.fst (𝟙 Point) (𝟙 Point))
  have hSq : IsJoyalHomotopyCartesian
      (pullback.fst (𝟙 Point) (𝟙 Point)) (pullback.snd (𝟙 Point) (𝟙 Point))
      (𝟙 Point) (𝟙 Point) :=
    IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback (𝟙 Point) (𝟙 Point))
      (categoricalFibrations.of_isIso _)
  exact ⟨hSq.hasSmallKappaFilteredColimits pointIdContinuous pointIdContinuous,
    hSq.isSmallKappaContinuous_fst pointIdContinuous pointIdContinuous,
    hSq.isSmallKappaContinuous_snd pointIdContinuous pointIdContinuous,
    fun v ↦ hSq.isKappaCompactObject pointIdContinuous pointIdContinuous v
      (pointSmallCompact _) (pointSmallCompact _) (pointSmallCompact _)⟩

/-! ### Sharpness negative controls -/

private theorem not_hasSmallKappaFilteredColimits_nerveNat :
    ¬ HasSmallKappaFilteredColimits.{0, 0, 0} (nerve ℕ) κ := by
  intro hN
  have hFilt : HigherToposTheory.IsKappaFiltered (nerve ℕ) κ := by
    rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
    intro S hS
    have hFin : Finite S := Cardinal.lt_aleph0_iff_finite.1 (by
      simpa only [HasCardinalLT, Cardinal.lift_id] using hS)
    have hSetFin : S.Finite := Set.finite_coe_iff.1 hFin
    obtain ⟨b, hb⟩ := hSetFin.bddAbove
    exact ⟨b, hb⟩
  let : FunctorToTypes.Small.{0} (nerve ℕ) := fun _ ↦ inferInstance
  obtain ⟨c, hc, _⟩ := hN.exists_colimit hFilt (𝟙 (nerve ℕ))
  let apex : ℕ := nerveEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app (nerve ℕ) ≫ c))
  let v₁ : (Δ[0] : SSet.{0}) ⟶ nerve ℕ := SSet.const (nerveEquiv.symm (apex + 1))
  let e : (Δ[1] : SSet.{0}) ⟶ simplicialRightCone (nerve ℕ) :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map v₁
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ e ≫ c = v₁ := by
    have hd : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialRightConeDiagram.app (Δ[0] : SSet.{0}) := by
      change stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})
      rw [Iso.comp_inv_eq]
      refine (show stdSimplex.δ (1 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) from by
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
        congr 1
        ext i
        fin_cases i
        rfl).trans (simplicialJoinStdIso_inl 0 0).symm
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ e =
        v₁ ≫ simplicialRightConeDiagram.app (nerve ℕ) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ simplicialRightConeFunctor.map v₁) hd).trans
          (simplicialRightConeDiagram.naturality v₁).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c) h1).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (v₁ ≫ ·) hc).trans (Category.comp_id v₁))))
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ e ≫ c =
      simplicialRightConePoint.app (nerve ℕ) ≫ c := by
    have hd : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialRightConePoint.app (Δ[0] : SSet.{0}) := by
      change stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})
      rw [Iso.comp_inv_eq]
      refine (show stdSimplex.δ (0 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) from by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
        congr 1
        ext i
        fin_cases i
        rfl).trans (simplicialJoinStdIso_inr 0 0).symm
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ e =
        simplicialRightConePoint.app (nerve ℕ) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ simplicialRightConeFunctor.map v₁) hd).trans
          ((simplicialRightConePoint.naturality v₁).symm.trans (Category.id_comp _)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) h1)
  let σ : (nerve ℕ) _⦋1⦌ := SSet.yonedaEquiv (e ≫ c)
  have hmap (i : Fin 2) :
      SSet.yonedaEquiv (stdSimplex.δ i ≫ e ≫ c) =
        (nerve ℕ).map (SimplexCategory.δ i).op σ := by
    rw [SSet.yonedaEquiv_comp]
    exact NatTrans.naturality_apply (e ≫ c) (SimplexCategory.δ i).op
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
  have h0 : σ.obj 0 = apex + 1 := by
    have h := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ nerve ℕ ↦ nerveEquiv (SSet.yonedaEquiv f)) hsrc
    rw [hmap 1, show SSet.yonedaEquiv v₁ = nerveEquiv.symm (apex + 1) from SSet.yonedaEquiv_const _,
      Equiv.apply_symm_apply] at h
    exact h
  have h1 : σ.obj 1 = apex := by
    have h := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ nerve ℕ ↦ nerveEquiv (SSet.yonedaEquiv f)) htgt
    rw [hmap 0] at h
    exact h
  have hle : apex + 1 ≤ apex := h0 ▸ h1 ▸ leOfHom (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  omega

/-- Negative control 1 (sharpness of `IsJoyalHomotopyCartesian` in Clause (1)):
the strictly commutative square `nerve ℕ ⟶ Δ[0]` over `𝟙 Δ[0]` satisfies every
other hypothesis of HTT Lemma 5.4.5.7 (1), yet `nerve ℕ` fails to admit small
`ℵ₀`-filtered colimits and hence the square is not Joyal homotopy Cartesian. -/
example :
    CommSq (stdSimplex.isTerminalObj₀.from (nerve ℕ))
      (stdSimplex.isTerminalObj₀.from (nerve ℕ)) (𝟙 Point) (𝟙 Point) ∧
    ¬ HasSmallKappaFilteredColimits.{0, 0, 0} (nerve ℕ) κ ∧
    ¬ IsJoyalHomotopyCartesian (stdSimplex.isTerminalObj₀.from (nerve ℕ))
      (stdSimplex.isTerminalObj₀.from (nerve ℕ)) (𝟙 Point) (𝟙 Point) := by
  refine ⟨⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩, not_hasSmallKappaFilteredColimits_nerveNat, ?_⟩
  intro hSq
  exact not_hasSmallKappaFilteredColimits_nerveNat
    (hSq.hasSmallKappaFilteredColimits pointIdContinuous pointIdContinuous)

/-- Negative control 2 (sharpness of the `κ`-compactness hypotheses in Clause (2)):
on the identity Joyal homotopy Cartesian square for any quasicategory `C`, a vertex `v`
that is not `κ`-compact cannot become `κ`-compact in the homotopy pullback. -/
example {C : SSet.{0}} [C.Quasicategory] (hC : IsSmallKappaContinuous.{0, 0, 0} (𝟙 C) κ)
    (v : C _⦋0⦌) (hv : ¬ IsKappaCompactObject.{0, 0, 0} κ v) :
    IsJoyalHomotopyCartesian (𝟙 C) (𝟙 C) (𝟙 C) (𝟙 C) ∧
      IsSmallKappaContinuous.{0, 0, 0} (𝟙 C) κ ∧
      ¬ IsKappaCompactObject.{0, 0, 0} κ v :=
  ⟨IsJoyalHomotopyCartesian.of_isPullback
    (IsPullback.of_horiz_isIso ⟨rfl⟩) (categoricalFibrations.of_isIso _), hC, hv⟩

end

end HigherToposTheory.Examples.HomotopyPullbackCompactObjects
