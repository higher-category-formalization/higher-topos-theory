module

import HigherToposTheory.Chapter5.UndercategoryHomotopyPullbacks
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
The original apex is the walking arrow and the original diagram is its
identity. Both maps to the base walking isomorphism are constant at its
source. The square is Joyal homotopy Cartesian even though it is neither
strictly Cartesian nor a pullback along a categorical fibration.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso
private abbrev p : I ⟶ J := SSet.const coherentIso.x₀
private abbrev q : J ⟶ J := SSet.const coherentIso.x₀

private theorem square : CommSq (𝟙 I) p p q := ⟨by simp [p, q]⟩

private theorem endpoints_ne :
    (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{0}) ⟶ J) ≠ SSet.const coherentIso.x₁ := by
  intro h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  exact Bool.false_ne_true (congrArg (fun x : J _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) h')

private theorem not_fibration : ¬ categoricalFibrations p := by
  intro hp
  let i := coherentIso.sourceInclusion.{0}
  let : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  have sq : CommSq (stdSimplex.δ (1 : Fin 2)) i p (𝟙 J) :=
    ⟨by simp only [i, p, Category.comp_id, coherentIso.sourceInclusion_eq_const, SSet.comp_const]⟩
  have hl := hp i ⟨inferInstance, coherentIso.categoricalEquivalence_sourceInclusion⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  have h := congrArg ((SSet.const coherentIso.x₁ : (Δ[0] : SSet.{0}) ⟶ J) ≫ ·) l.fac_right
  apply endpoints_ne
  simpa only [Category.assoc, p, SSet.comp_const, Category.comp_id] using h

private theorem not_strict : ¬ IsPullback (𝟙 I) p p q := by
  intro sq
  let v : (Δ[0] : SSet.{0}) ⟶ J := SSet.const coherentIso.x₁
  have hv : (stdSimplex.δ (1 : Fin 2)) ≫ p = v ≫ q := by simp [p, q]
  exact endpoints_ne (by simpa only [p, v, SSet.comp_const] using sq.lift_snd _ _ hv)

private theorem homotopyCartesian : IsJoyalHomotopyCartesian (𝟙 I) p p q := by
  let i : I ⟶ I ⨯ J := prod.lift (𝟙 I) p
  let p' : I ⨯ J ⟶ J := prod.snd
  have hi : i ≫ p' = p := prod.lift_snd _ _
  have hp' : categoricalFibrations p' :=
    categoricalFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' I J)
      ((quasicategory_iff_categoricalFibrations_terminal_from I).1 inferInstance)
  have efst : categoricalEquivalences (prod.fst : I ⨯ J ⟶ I) :=
    categoricalEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' I J).flip
        coherentIso.rlp_terminal_from)
  have ei : categoricalEquivalences i :=
    categoricalEquivalences.of_postcomp i _ efst
      (by rw [prod.lift_fst]; exact categoricalEquivalences.id_mem _)
  apply (isJoyalHomotopyCartesian_iff_of_fibrantCospan square i (𝟙 J) hi (Category.id_comp q)
    hp' ei (categoricalEquivalences.id_mem _)).2
  let gap : I ⟶ pullback p' q := joyalPullbackGap square i (𝟙 J) hi (Category.id_comp q)
  change categoricalEquivalences gap
  let e : pullback p' q ≅ I ⨯ J := pullbackProdSndIsoProd q I
  have e' : categoricalEquivalences (e.hom ≫ prod.fst) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom) efst
  have hg : gap ≫ pullback.fst p' q = i :=
    (joyalPullbackGap_fst square i (𝟙 J) hi (Category.id_comp q)).trans (Category.id_comp i)
  have he : e.hom ≫ prod.fst = pullback.fst p' q ≫ prod.fst :=
    pullbackProdSndIsoProd_hom_fst q I
  have hcomp : gap ≫ (e.hom ≫ prod.fst) = 𝟙 I := by
    rw [he, ← Category.assoc, hg]
    exact prod.lift_fst _ _
  refine categoricalEquivalences.of_postcomp gap _ e' ?_
  rw [hcomp]
  exact categoricalEquivalences.id_mem _

example :
    ¬ categoricalFibrations p ∧ ¬ IsPullback (𝟙 I) p p q ∧
      IsJoyalHomotopyCartesian (simplicialUndercategoryPostcomp (𝟙 I) (𝟙 I))
        (simplicialUndercategoryPostcomp (𝟙 I) p)
        (simplicialUndercategoryPostcompTo ((𝟙 I) ≫ 𝟙 I) p (by simp [p, q]))
        (simplicialUndercategoryPostcomp ((𝟙 I) ≫ p) q) :=
  ⟨not_fibration, not_strict, isJoyalHomotopyCartesian_simplicialUndercategory
    homotopyCartesian (𝟙 I)⟩
