module

public import HigherToposTheory.Chapter6.FilteredToposEvaluationAssembly
public import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AccessibleSectionCategories
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter6.GiraudFromDescent
import HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import HigherToposTheory.Chapter6.GiraudTopos
import HigherToposTheory.Chapter6.LiteralPresentability
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SmallColimitDescent
import all HigherToposTheory.Chapter6.ToposSectionLimits
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Unconditional HTT Proposition 6.3.3.5 (and HTT Lemma 6.3.3.2)

This module proves unconditionally on the current Book base:

1. **Accessibility of section categories of topos fibrations**
   (`isIndAccessible_sectionSpace_of_isToposFibration`): for any topos fibration `p : X ⟶ S`
   over a degreewise `u`-small simplicial set `S`, `sectionSpace p (𝟙 S)` is accessible
   (combining `AccessibleSectionCategories.accessibleSectionsStatement_of_inputs` with
   HTT Propositions 5.4.6.6, 5.4.4.3, Lemma 5.4.7.2, and the Joyal tower homotopy equalizer
   `ToposSectionLimits.exists_categoricalEquivalence_towerLimit_homotopyEqualizer`).
2. **Vertexwise colimit descent for section categories of topos fibrations**
   (`hasColimitDescent_sectionSpace`): since small colimits and finite limits in
   `sectionSpace p (𝟙 S)` are computed and detected vertexwise in the strict ∞-topos fibers
   (HTT Proposition 5.1.2.2 and its dual), `sectionSpace p (𝟙 S)` satisfies small colimit
   descent (`HasColimitDescent`, HTT Theorem 6.1.3.9(4)).
3. **Unconditional HTT Lemma 6.3.3.2**
   (`isInfinityTopos_sectionSpace_of_isToposFibration`,
   `isInfinityTopos_sectionSpace_diagram_of_isToposFibration`): combining presentability and
   colimit descent via HTT Proposition 6.1.3.19 (`htt61319_of_isPresentable`) and HTT
   Proposition 6.1.5.3 (`isInfinityTopos_of_giraud`), `sectionSpace p (𝟙 S)` (and more
   generally `sectionSpace p f` for any small diagram `f : K ⟶ S`) is an ∞-topos.
4. **Unconditional HTT Proposition 6.3.3.5**
   (`isInfinityTopos_cartesianSections`,
   `exists_geometricMorphism_cartesianSectionsEvaluation`): for any `u`-small directed
   partially ordered set `A`, `α : A`, and topos fibration `p : X ⟶ nerve A`, the ∞-category
   `cartesianSections p` of Cartesian sections of `p` is an ∞-topos and the literal evaluation
   `cartesianSectionsEvaluation p (nerveVertex α) : cartesianSections p ⟶ pullback p (const α)`
   is the pushforward of a geometric morphism of ∞-topoi.
5. **HTT Proposition 6.3.3.3 with the accessibility of Definition 5.4.2.5**
   (`exists_accessibleLeftExactLocalization_cartesianSections_isAccessibleFunctor`,
   [HTT, printed p. 605](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623)): HTT calls a
   localization functor accessible in the sense of Definition 5.4.2.5, which presupposes that its
   source `sectionSpace p (𝟙 (nerve A))` is accessible. Main's
   `FilteredToposCartesianSections.exists_accessibleLeftExactLocalization_cartesianSections` gives
   the left exact localization and the `κ`-continuity of `L ≫ ι`; item 1 supplies the
   accessibility of the ambient section category.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv arrowEndpoint pointSectionSpaceIso)
open HigherToposTheory.AccessibleFunctorsDefinition
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Accessibility of section spaces of topos fibrations -/

private theorem regular_max' {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) :
    (max κ τ).IsRegular := by
  rcases le_total κ τ with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem isAccessible_iff_isIndAccessibleQuasicategory' {C : SSet.{u + 1}}
    [C.Quasicategory] :
    AccessibleFunctorsDefinition.IsAccessible.{u} C ↔
      IsIndAccessibleQuasicategory.{u, 0} C :=
  (AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.trans isIndAccessible_iff).trans
    (isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory.{u, 0} C)

private theorem isAccessibleFunctor_iff_inAmbient' {C D : SSet.{u + 1}} [D.Quasicategory]
    (hC : AccessibleFunctorsDefinition.IsAccessible.{u} C) (f : C ⟶ D) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
      IsAccessibleFunctorInAmbient.{u, 0} f := by
  constructor
  · rintro ⟨-, κ, hκ⟩
    exact ⟨κ, hκ.domain.isRegular, fun hK c hc ↦ hκ.preserves_colimit hK c hc⟩
  · rintro ⟨κ, hκ, hpres⟩
    obtain ⟨μ, hμ⟩ := hC
    have hreg : (max μ κ).IsRegular := regular_max' hμ.hasSmallKappaFilteredColimits.isRegular hκ
    exact AccessibleFunctorsDefinition.IsAccessibleFunctor.of_preserves_colimits hμ hreg
      (le_max_left μ κ) fun hK c hc ↦ hpres (hK.of_le hκ (le_max_right μ κ)) c hc

private theorem joyalPullback_accessible : LiteralAccessibleJoyalPullbackStatement.{u} := by
  intro P X B Y _ _ _ _ a b p q sq hX hB hY hp hq
  obtain ⟨hP, hdet, _, _⟩ := sq.accessibility
    (isAccessible_iff_isIndAccessibleQuasicategory'.1 hX)
    (isAccessible_iff_isIndAccessibleQuasicategory'.1 hB)
    (isAccessible_iff_isIndAccessibleQuasicategory'.1 hY)
    ((isAccessibleFunctor_iff_inAmbient' hX p).1 hp)
    ((isAccessibleFunctor_iff_inAmbient' hB q).1 hq)
  refine ⟨isAccessible_iff_isIndAccessibleQuasicategory'.2 hP, fun {C} hC f ↦ ?_⟩
  let : C.Quasicategory := hC.quasicategory
  rw [isAccessibleFunctor_iff_inAmbient' hC f,
    isAccessibleFunctor_iff_inAmbient' hC (f ≫ a),
    isAccessibleFunctor_iff_inAmbient' hC (f ≫ b)]
  exact hdet (isAccessible_iff_isIndAccessibleQuasicategory'.1 hC) f

private theorem smallFunctor_accessible {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hC : AccessibleFunctorsDefinition.IsAccessible.{u} C) :
    AccessibleFunctorsDefinition.IsAccessible.{u} ((ihom K).obj C) := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  exact AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2
    ((AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.1 hC).functorQuasicategory)

private theorem arrow_accessible : LiteralAccessibleArrowStatement.{u} := by
  intro X hX
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) :=
    small_of_finite.{u, u + 1} Δ[1] inferInstance
  exact smallFunctor_accessible hX

private theorem evalAtVertex_accessible {J P : SSet.{u + 1}} [FunctorToTypes.Small.{u} J]
    (hP : AccessibleFunctorsDefinition.IsAccessible.{u} P) (j : J _⦋0⦌) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (evalAtVertex j P) := by
  let : P.Quasicategory := hP.quasicategory
  let : ((ihom J).obj P).Quasicategory := functorSimplicialSet_quasicategory J P
  have hJP : AccessibleFunctorsDefinition.IsAccessible.{u} ((ihom J).obj P) :=
    smallFunctor_accessible hP
  obtain ⟨κP, hκP⟩ := hP.exists_hasSmallKappaFilteredColimits
  obtain ⟨μ, hμ⟩ := hJP
  let τ := max μ κP
  have hτ : τ.IsRegular := regular_max' hμ.hasSmallKappaFilteredColimits.isRegular hκP.isRegular
  have hPτ := hκP.of_le hτ (le_max_right μ κP)
  refine AccessibleFunctorsDefinition.IsAccessibleFunctor.of_preserves_colimits hμ hτ
    (le_max_left μ κP) fun hK c hc ↦ ?_
  exact (isColimitDiagram_functorSimplicialSet_iff c (fun _ ↦ hPτ.exists_colimit hK _)).1 hc j

private theorem constDiagram_accessible {J P : SSet.{u + 1}}
    (hP : AccessibleFunctorsDefinition.IsAccessible.{u} P) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (curry (snd J P)) := by
  let : P.Quasicategory := hP.quasicategory
  let : ((ihom J).obj P).Quasicategory := functorSimplicialSet_quasicategory J P
  obtain ⟨μ, hμ⟩ := hP
  have hμCol := hμ.hasSmallKappaFilteredColimits
  refine AccessibleFunctorsDefinition.IsAccessibleFunctor.of_preserves_colimits hμ
    hμCol.isRegular le_rfl fun hK c hc ↦ ?_
  refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ curry (snd J P))
    (fun _ ↦ hμCol.exists_colimit hK _)).2 fun j ↦ ?_
  have hev : curry (snd J P) ≫ evalAtVertex j P = 𝟙 P := by
    rw [comp_evalAtVertex, uncurry_curry, lift_snd]
  rw [Category.assoc, hev, Category.comp_id]
  exact hc

private theorem binaryProduct_accessible {P Q : SSet.{u + 1}}
    (hP : AccessibleFunctorsDefinition.IsAccessible.{u} P)
    (hQ : AccessibleFunctorsDefinition.IsAccessible.{u} Q) :
    AccessibleFunctorsDefinition.IsAccessible.{u} (P ⊗ Q) ∧
      (∀ {Z : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} Z →
        ∀ f : Z ⟶ P ⊗ Q, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (f ≫ fst P Q) ∧
            AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (f ≫ snd P Q)) := by
  let D : ULift.{u + 1} Bool → SSet.{u + 1} := fun b ↦ if b.down then P else Q
  let c : Fan D := Fan.mk (P ⊗ Q) fun b ↦
    match b with
    | ⟨true⟩ => fst P Q
    | ⟨false⟩ => snd P Q
  have hc : IsLimit c :=
    Fan.IsLimit.mk c
      (fun s ↦ lift (s.proj ⟨true⟩) (s.proj ⟨false⟩))
      (fun s ⟨b⟩ ↦ by
        cases b
        · exact lift_snd _ _
        · exact lift_fst _ _)
      (fun s m hm ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simpa [c] using hm ⟨true⟩
        · simpa [c] using hm ⟨false⟩)
  have hD : ∀ b, AccessibleFunctorsDefinition.IsAccessible.{u} (D b) := by
    rintro ⟨b⟩; cases b <;> assumption
  obtain ⟨hProd, hdet⟩ := literalAccessibleProductsStatement hc hD
  refine ⟨hProd, fun hZ f ↦ (hdet hZ f).trans ?_⟩
  constructor
  · intro h
    exact ⟨by simpa [c] using h ⟨true⟩, by simpa [c] using h ⟨false⟩⟩
  · rintro ⟨h1, h2⟩ ⟨b⟩
    cases b
    · simpa [c] using h2
    · simpa [c] using h1

private theorem tower_accessible : LiteralAccessibleTowerStatement.{u} := by
  intro F c hc hF hfib hmor
  have hFq : ∀ n : ℕ, (F.obj (op n)).Quasicategory := fun n ↦ (hF n).quasicategory
  let P := towerProduct F
  have hPLim : IsLimit (Fan.mk P fun n : ULift.{u + 1} ℕ ↦
      Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n.down⟩) :=
    Fan.IsLimit.mk _
      (fun s ↦ Pi.lift fun m : ULift.{u} ℕ ↦ s.proj ⟨m.down⟩)
      (fun s ⟨n⟩ ↦ by simp)
      (fun s m hm ↦ by
        apply Limits.Pi.hom_ext (f := fun k : ULift.{u} ℕ ↦ F.obj (op k.down))
        intro ⟨n⟩
        simpa using hm ⟨n⟩)
  obtain ⟨hP₀, hPdet⟩ := literalAccessibleProductsStatement hPLim (fun n ↦ hF n.down)
  have hP : AccessibleFunctorsDefinition.IsAccessible.{u} P := hP₀
  let : P.Quasicategory := hP.quasicategory
  have hPπ : ∀ n : ℕ, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩) := fun n ↦ by
    have h1 := (hPdet hP (𝟙 P)).1 (AccessibleFunctorsDefinition.IsAccessibleFunctor.id hP) ⟨n⟩
    change AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (𝟙 P ≫ Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩) at h1
    rwa [Category.id_comp] at h1
  have hShift : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (towerShift F) := by
    refine (hPdet hP (towerShift F)).2 fun ⟨n⟩ ↦ ?_
    change AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (towerShift F ≫ Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩)
    rw [show towerShift F ≫ Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩ =
      Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n + 1⟩ ≫
        F.map (homOfLE (Nat.le_succ n)).op from Pi.lift_comp_π _ _]
    exact (hPπ (n + 1)).comp (hmor n)
  obtain ⟨hPP, hPPdet⟩ := binaryProduct_accessible hP hP
  let : (P ⊗ P).Quasicategory := hPP.quasicategory
  have hDiag : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (towerDiagShift F) :=
    (hPPdet hP (towerDiagShift F)).2
      ⟨by
        rw [show towerDiagShift F ≫ fst P P = 𝟙 P from lift_fst _ _]
        exact AccessibleFunctorsDefinition.IsAccessibleFunctor.id hP,
       by
        rw [show towerDiagShift F ≫ snd P P = towerShift F from lift_snd _ _]
        exact hShift⟩
  let J := SSet.coherentIso.{u + 1}
  let : FunctorToTypes.Small.{u} J := small_coherentIso
  have hJP : AccessibleFunctorsDefinition.IsAccessible.{u} ((ihom J).obj P) :=
    smallFunctor_accessible hP
  let : ((ihom J).obj P).Quasicategory := hJP.quasicategory
  have hEval : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (towerCoherentEval F) :=
    (hPPdet hJP (towerCoherentEval F)).2
      ⟨by
        rw [show towerCoherentEval F ≫ fst P P = evalAtVertex SSet.coherentIso.x₀ P from
          lift_fst _ _]
        exact evalAtVertex_accessible hP SSet.coherentIso.x₀,
       by
        rw [show towerCoherentEval F ≫ snd P P = evalAtVertex SSet.coherentIso.x₁ P from
          lift_snd _ _]
        exact evalAtVertex_accessible hP SSet.coherentIso.x₁⟩
  let E := towerHomotopyEqualizer F
  have hEvalFib : categoricalFibrations (towerCoherentEval F) :=
    categoricalFibrations_towerCoherentEval F
  have : E.Quasicategory := by
    have hpb_fib : categoricalFibrations (pullback.fst (towerDiagShift F) (towerCoherentEval F)) :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip hEvalFib
    have : InnerFibration (pullback.fst (towerDiagShift F) (towerCoherentEval F)) :=
      ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hpb_fib).1
    exact SSet.quasicategory_of_innerFibration (pullback.fst (towerDiagShift F) (towerCoherentEval F))
  have hSq : IsJoyalHomotopyCartesian
      (pullback.snd (towerDiagShift F) (towerCoherentEval F))
      (pullback.fst (towerDiagShift F) (towerCoherentEval F))
      (towerCoherentEval F) (towerDiagShift F) :=
    IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback _ _).flip hEvalFib
  obtain ⟨hE, hEdet⟩ := joyalPullback_accessible hSq hJP hP hPP hEval hDiag
  have huEq : categoricalEquivalences (towerToHomotopyEqualizer F) :=
    exists_categoricalEquivalence_towerLimit_homotopyEqualizer F hfib
  have hLimQ : (limit F).Quasicategory := by
    have hInner : ∀ n, InnerFibration (F.map (homOfLE (Nat.le_succ n)).op) := fun n ↦
      ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 (hfib n)).1
    refine ⟨fun n i σ hi0 hin ↦ ?_⟩
    obtain ⟨g₀, hg₀⟩ := (hFq 0).hornFilling hi0 hin (σ ≫ limit.π F (op 0))
    have hLift (k : ℕ) :
        HasLiftingProperty (horn (n + 2) i).ι (F.map (homOfLE (Nat.le_succ k)).op) :=
      let _ : InnerFibration (F.map (homOfLE (Nat.le_succ k)).op) := hInner k
      (mem_innerFibrations _) _ (horn_ι_mem_innerHornInclusions hi0 hin)
    let recLift : ∀ k : ℕ,
        { l : (Δ[n + 2] : SSet.{u + 1}) ⟶ F.obj (op k) //
          (horn (n + 2) i).ι ≫ l = σ ≫ limit.π F (op k) } :=
      Nat.rec ⟨g₀, hg₀.symm⟩ fun k prev ↦
        let _ := hLift k
        let hcomm : CommSq (σ ≫ limit.π F (op (k + 1))) (horn (n + 2) i).ι
            (F.map (homOfLE (Nat.le_succ k)).op) prev.val :=
          ⟨(Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (limit.w F _)).trans prev.property.symm)⟩
        let lift := (HasLiftingProperty.sq_hasLift hcomm).exists_lift.some
        ⟨lift.l, lift.fac_left⟩
    have hCompat (k : ℕ) : (recLift (k + 1)).val ≫ F.map (homOfLE (Nat.le_succ k)).op =
        (recLift k).val := by
      let _ := hLift k
      let hcomm : CommSq (σ ≫ limit.π F (op (k + 1))) (horn (n + 2) i).ι
          (F.map (homOfLE (Nat.le_succ k)).op) (recLift k).val :=
        ⟨(Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (limit.w F _)).trans (recLift k).property.symm)⟩
      exact (HasLiftingProperty.sq_hasLift hcomm).exists_lift.some.fac_right
    have hNat : ∀ {a b : ℕ} (hab : a ≤ b),
        (recLift b).val ≫ F.map (homOfLE hab).op = (recLift a).val := by
      intro a b hab
      induction hab with
      | refl =>
        rw [show (homOfLE (le_refl a)).op = 𝟙 (op a) from rfl, F.map_id, Category.comp_id]
      | @step m ham ih =>
        have hfac : homOfLE (Nat.le_succ_of_le ham) = homOfLE ham ≫ homOfLE (Nat.le_succ m) := rfl
        rw [hfac, op_comp, F.map_comp, ← Category.assoc, hCompat m, ih]
    let lLim : (Δ[n + 2] : SSet.{u + 1}) ⟶ limit F :=
      limit.lift F
        { pt := Δ[n + 2]
          π :=
            { app := fun ⟨k⟩ ↦ (recLift k).val
              naturality := fun ⟨b⟩ ⟨a⟩ φ ↦ by
                simp only [Functor.const_obj_map]
                exact (Category.id_comp _).trans (hNat (leOfHom φ.unop)).symm } }
    refine ⟨lLim, ?_⟩
    apply limit.hom_ext; intro ⟨k⟩
    rw [Category.assoc, limit.lift_π]
    exact (recLift k).property.symm
  obtain ⟨r, hr1, hr2⟩ :=
    (categoricalEquivalences_iff_exists_inverse (towerToHomotopyEqualizer F)).1 huEq
  have hrCat : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨towerToHomotopyEqualizer F, hr2, hr1⟩
  have hLimAcc : AccessibleFunctorsDefinition.IsAccessible.{u} (limit F) :=
    AccessibleFunctorsDefinition.IsAccessible.of_categoricalEquivalences hrCat hE
  let eC : c.pt ≅ limit F := hc.conePointUniqueUpToIso (limit.isLimit F)
  have hcQ : c.pt.Quasicategory := quasicategory_of_iso eC
  have hcAcc : AccessibleFunctorsDefinition.IsAccessible.{u} c.pt :=
    AccessibleFunctorsDefinition.IsAccessible.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso eC.inv) hLimAcc
  have huAcc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (towerToHomotopyEqualizer F) :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences huEq hLimAcc
  have hEProjFst : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (pullback.fst (towerDiagShift F) (towerCoherentEval F)) :=
    ((hEdet hE (𝟙 E)).1 (AccessibleFunctorsDefinition.IsAccessibleFunctor.id hE)).2
  have hLimπAcc : ∀ n : ℕ, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (limit.π F (op n)) := by
    intro n
    have hfac : towerToHomotopyEqualizer F ≫
        pullback.fst (towerDiagShift F) (towerCoherentEval F) ≫
        Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩ = limit.π F (op n) := by
      simp [towerToHomotopyEqualizer]
    rw [← hfac]
    exact huAcc.comp (hEProjFst.comp (hPπ n))
  refine ⟨hcAcc, fun {Z} hZ h ↦ ?_⟩
  let : Z.Quasicategory := hZ.quasicategory
  have heC_hom : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} eC.hom :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso eC.hom) hcAcc
  have heC_inv : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} eC.inv :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso eC.inv) hLimAcc
  have hπc : ∀ n : ℕ, eC.hom ≫ limit.π F (op n) = c.π.app (op n) := fun n ↦
    hc.conePointUniqueUpToIso_hom_comp (limit.isLimit F) (op n)
  constructor
  · intro hh n
    rw [← hπc n, ← Category.assoc]
    exact (hh.comp heC_hom).comp (hLimπAcc n)
  · intro hh
    have hLift : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (h ≫ eC.hom ≫ Pi.lift fun m : ULift.{u} ℕ ↦ limit.π F (op m.down)) := by
      refine (hPdet hZ _).2 fun ⟨n⟩ ↦ ?_
      change AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        ((h ≫ eC.hom ≫ Pi.lift fun m : ULift.{u} ℕ ↦ limit.π F (op m.down)) ≫
          Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩)
      rw [Category.assoc, Category.assoc, Pi.lift_comp_π]
      simpa only [hπc n] using hh n
    have hEqFst : (h ≫ eC.hom ≫ towerToHomotopyEqualizer F) ≫
        pullback.fst (towerDiagShift F) (towerCoherentEval F) =
        h ≫ eC.hom ≫ Pi.lift fun m : ULift.{u} ℕ ↦ limit.π F (op m.down) := by
      simp [towerToHomotopyEqualizer, Category.assoc]
    have hEqSnd : (h ≫ eC.hom ≫ towerToHomotopyEqualizer F) ≫
        pullback.snd (towerDiagShift F) (towerCoherentEval F) =
        (h ≫ eC.hom ≫ Pi.lift fun m : ULift.{u} ℕ ↦ limit.π F (op m.down)) ≫
          curry (snd J P) := by
      dsimp only [J, P]
      simp [towerToHomotopyEqualizer, Category.assoc]
    have hCompE : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (h ≫ eC.hom ≫ towerToHomotopyEqualizer F) :=
      (hEdet hZ _).2 ⟨hEqSnd.symm ▸ hLift.comp (constDiagram_accessible hP),
        hEqFst.symm ▸ hLift⟩
    have hrAcc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} r :=
      AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences hrCat hE
    have hHom : AreHomotopic ((h ≫ eC.hom ≫ towerToHomotopyEqualizer F) ≫ r ≫ eC.inv) h := by
      have h1 : AreHomotopic (towerToHomotopyEqualizer F ≫ r) (𝟙 (limit F)) :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr1
      have h2 := ((h1.comp_left (h ≫ eC.hom)).comp_right eC.inv)
      simpa only [Category.assoc, Category.comp_id, Iso.hom_inv_id] using h2
    exact (hCompE.comp (hrAcc.comp heC_inv)).of_areHomotopic hHom

/-- Every ∞-topos in `SSet.{u + 1}` is accessible in the sense of HTT Definition 5.4.2.1. -/
private theorem isAccessible_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    AccessibleFunctorsDefinition.IsAccessible.{u} X := by
  let : X.Quasicategory := hX.quasicategory
  exact AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2
    hX.isIndAccessible_and_universal_and_effective.1.1

/-- **Accessibility of section categories of topos fibrations.**
For any topos fibration `p : X ⟶ S` over a degreewise `u`-small simplicial set `S`, the
section quasicategory `sectionSpace p (𝟙 S)` is accessible (HTT Definition 5.4.2.1). -/
theorem isIndAccessible_sectionSpace_of_isToposFibration
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S] {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) :
    IsIndAccessible.{u} (sectionSpace p (𝟙 S)) := by
  have hAccAll := accessibleSectionsStatement_of_inputs
    joyalPullback_accessible tower_accessible arrow_accessible p
    (fun n ↦ inferInstance) hp.isCocartesian
    (fun s ↦ by
      have hFibTop := hp.fiberTopos s
      let e : vertexSections p s ≅ pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) :=
        (pointSectionSpaceIso p (SSet.yonedaEquiv.symm s)).trans
          (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback p g)
            (SSet.yonedaEquiv_symm_zero s)))
      exact isAccessible_of_isInfinityTopos (hFibTop.of_iso e))
    (fun e F hF ↦ by
      let pe := pullback.snd p e
      have hpe : IsToposFibration.{u, u + 1} pe := hp.pullback e
      have hTop0 : IsInfinityTopos.{u, u + 1} (correspondenceFiber pe 0) :=
        hpe.fiberTopos (stdSimplex.obj₀Equiv.symm 0)
      have hTop1 : IsInfinityTopos.{u, u + 1} (correspondenceFiber pe 1) :=
        hpe.fiberTopos (stdSimplex.obj₀Equiv.symm 1)
      let : (correspondenceFiber pe 0).Quasicategory := hTop0.quasicategory
      let : (correspondenceFiber pe 1).Quasicategory := hTop1.quasicategory
      obtain ⟨μ, hμ⟩ := isAccessible_of_isInfinityTopos hTop0
      exact AccessibleFunctorsDefinition.IsAccessibleFunctor.of_preserves_colimits hμ
        hμ.hasSmallKappaFilteredColimits.isRegular le_rfl
        fun _ c hc ↦ hF.isColimitDiagram_comp hpe.isCartesian c hc)
  let : (sectionSpace p (𝟙 S)).Quasicategory := hp.quasicategory_sectionSpace (𝟙 S)
  exact AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.1 hAccAll.1

/-! ### Section 2: Vertexwise colimit descent for section spaces of topos fibrations -/

set_option backward.isDefEq.respectTransparency true in
private theorem ihom_map_arrowEndpoint_eq {C D : SSet.{u + 1}} (F : C ⟶ D) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u + 1})).map F ≫ arrowEndpoint D i = arrowEndpoint C i ≫ F := by
  have h1 : arrowEndpoint C i =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint i _ ≫
        uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj C)) := by
    rw [← LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry, Category.id_comp]
  have h2 : (ihom (Δ[1] : SSet.{u + 1})).map F ≫ arrowEndpoint D i =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint i _ ≫
        uncurry ((ihom (Δ[1] : SSet.{u + 1})).map F) := by
    rw [← LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
  rw [h1, h2, Category.assoc, ← uncurry_natural_right, Category.id_comp]

/-- A transformation of diagrams in `sectionSpace p (𝟙 S)` for a topos fibration `p : X ⟶ S`
is Cartesian if and only if its vertex evaluation in every strict fiber is Cartesian. -/
theorem isCartesianTransformation_sectionSpace_iff
    {X S K : SSet.{u + 1}} {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p)
    (α : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (sectionSpace p (𝟙 S))) :
    IsCartesianTransformation α ↔
      ∀ s : S _⦋0⦌, IsCartesianTransformation
        (α ≫ (ihom (Δ[1] : SSet.{u + 1})).map (strictFiberSectionEvaluation p s)) := by
  have : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) :=
    small_of_finite.{u, u + 1} (Λ[2, 2] : SSet.{u + 1}) inferInstance
  constructor
  · intro hα s e
    rw [← Category.assoc, arrowCoherentSquare_ihom_map,
      ← sectionEvaluation_id_eq_strictFiberSectionEvaluation p s]
    exact (hp.isLimitDiagram_sectionSpace_iff (𝟙 S) (arrowCoherentSquare (e ≫ α))).1 (hα e) s
  · intro hα e
    refine (hp.isLimitDiagram_sectionSpace_iff (𝟙 S) (arrowCoherentSquare (e ≫ α))).2 fun s ↦ ?_
    rw [sectionEvaluation_id_eq_strictFiberSectionEvaluation p s, ← arrowCoherentSquare_ihom_map,
      Category.assoc]
    exact hα s e

/-- **Vertexwise colimit descent for section categories of topos fibrations.**
For any topos fibration `p : X ⟶ S`, `sectionSpace p (𝟙 S)` satisfies small colimit descent
(`HasColimitDescent`, HTT Theorem 6.1.3.9(4)). -/
theorem hasColimitDescent_sectionSpace
    {X S : SSet.{u + 1}} {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p) :
    HasColimitDescent.{u, u + 1} (sectionSpace p (𝟙 S)) := by
  intro K _ α hq hK
  let C := sectionSpace p (𝟙 S)
  let ev (s : S _⦋0⦌) : C ⟶ pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) :=
    strictFiberSectionEvaluation p s
  let αs (s : S _⦋0⦌) :
      simplicialRightCone K ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj
          (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)) :=
    α ≫ (ihom (Δ[1] : SSet.{u + 1})).map (ev s)
  have hEnd (s : S _⦋0⦌) (i : Fin 2) :
      αs s ≫ arrowEndpoint _ i = (α ≫ arrowEndpoint C i) ≫ ev s := by
    dsimp only [αs]
    rw [Category.assoc, ihom_map_arrowEndpoint_eq (ev s) i, Category.assoc]
  have hqS (s : S _⦋0⦌) : IsColimitDiagram (αs s ≫ arrowEndpoint _ 1) := by
    rw [hEnd s 1]
    dsimp only [ev]
    rw [← sectionEvaluation_id_eq_strictFiberSectionEvaluation p s]
    exact (hp.isColimitDiagram_sectionSpace_iff (𝟙 S) (α ≫ arrowEndpoint C 1)).1 hq s
  have hKS (s : S _⦋0⦌) : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ αs s) := by
    have h := (isCartesianTransformation_sectionSpace_iff hp
      (simplicialRightConeDiagram.app K ≫ α)).1 hK s
    simpa only [αs, Category.assoc] using h
  calc IsColimitDiagram (α ≫ arrowEndpoint C 0)
      ↔ ∀ s : S _⦋0⦌, IsColimitDiagram ((α ≫ arrowEndpoint C 0) ≫ ev s) := by
        simpa only [ev, sectionEvaluation_id_eq_strictFiberSectionEvaluation] using
          hp.isColimitDiagram_sectionSpace_iff (𝟙 S) (α ≫ arrowEndpoint C 0)
    _ ↔ ∀ s : S _⦋0⦌, IsColimitDiagram (αs s ≫ arrowEndpoint _ 0) :=
        forall_congr' fun s ↦ by rw [hEnd s 0]
    _ ↔ ∀ s : S _⦋0⦌, IsCartesianTransformation (αs s) :=
        forall_congr' fun s ↦
          (hp.fiberTopos s).isColimitDiagram_iff_isCartesianTransformation (hqS s) (hKS s)
    _ ↔ IsCartesianTransformation α :=
        (isCartesianTransformation_sectionSpace_iff hp α).symm

/-! ### Section 3: Unconditional HTT Lemma 6.3.3.2 and HTT Proposition 6.3.3.5 -/

/-- **Unconditional HTT Lemma 6.3.3.2.**
Let `p : X ⟶ S` be a topos fibration in `SSet.{u + 1}`, where `S` is a degreewise `u`-small
simplicial set. Then the ∞-category `sectionSpace p (𝟙 S)` of sections of `p` is an ∞-topos. -/
theorem isInfinityTopos_sectionSpace_of_isToposFibration
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S] {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) :
    IsInfinityTopos.{u, u + 1} (sectionSpace p (𝟙 S)) := by
  let C := sectionSpace p (𝟙 S)
  let : C.Quasicategory := hp.quasicategory_sectionSpace (𝟙 S)
  have hAcc : IsIndAccessible.{u} C := isIndAccessible_sectionSpace_of_isToposFibration hp
  have hCol : AdmitsSmallColimits.{u, u + 1} C := fun {K} _ q ↦ by
    obtain ⟨c, hc, hcol, _⟩ := hp.exists_smallColimitDiagram_sectionSpace (𝟙 S) q
    exact ⟨c, hc, hcol⟩
  have hPres : IsPresentableQuasicategory.{u, u + 1} C :=
    isPresentableQuasicategory_iff_isIndAccessible.2 ⟨hAcc, hCol⟩
  obtain ⟨_, hUniv, hDisj, hEff⟩ :=
    htt61319_of_isPresentable hPres (hasColimitDescent_sectionSpace hp)
  have hIndPres : IsIndPresentableQuasicategory.{u, u + 1} C :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} C).1 hPres
  exact isInfinityTopos_of_giraud hIndPres hUniv hDisj hEff

/-- **Unconditional HTT Lemma 6.3.3.2 (general diagram form).**
Let `p : X ⟶ S` be a topos fibration in `SSet.{u + 1}` and `f : K ⟶ S` any map from a
degreewise `u`-small simplicial set `K`. Then `sectionSpace p f` is an ∞-topos. -/
theorem isInfinityTopos_sectionSpace_diagram_of_isToposFibration
    {X S K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S) :
    IsInfinityTopos.{u, u + 1} (sectionSpace p f) :=
  (isInfinityTopos_sectionSpace_of_isToposFibration (hp.pullback f)).of_iso
    (sectionSpaceBaseChangeIso p f)

/-- **Unconditional ∞-topos structure on Cartesian sections over a filtered poset.**
Let `A` be a `u`-small filtered partially ordered set (nonempty and directed) and let
`p : X ⟶ nerve A` be a topos fibration. Then the full subcategory `cartesianSections p` of
Cartesian sections of `p` is an ∞-topos (combining HTT Lemma 6.3.3.2, Proposition 6.3.3.3,
and Lemma 6.3.3.4). -/
theorem isInfinityTopos_cartesianSections
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    IsInfinityTopos.{u, u + 1} (cartesianSections p : SSet.{u + 1}) :=
  isInfinityTopos_cartesianSections_filtered
    (fun hp' ↦ isInfinityTopos_sectionSpace_of_isToposFibration hp') hp

/-- **HTT Proposition 6.3.3.5 (unconditional).**
Let `A` be a `u`-small directed partially ordered set, let `α : A`, and let
`p : X ⟶ nerve A` be a topos fibration. Then the ∞-category `cartesianSections p` of
Cartesian sections of `p` is an ∞-topos, and the literal evaluation
`cartesianSectionsEvaluation p (nerveVertex α) : cartesianSections p ⟶ pullback p (const α)`
is the pushforward of a geometric morphism of ∞-topoi. -/
theorem exists_geometricMorphism_cartesianSectionsEvaluation
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [IsDirected A (· ≤ ·)] (α : A)
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    ∃ g : GeometricMorphism.{u, u + 1} (cartesianSections p : SSet.{u + 1})
        (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
      g.pushforward = cartesianSectionsEvaluation p (nerveVertex α) :=
  exists_geometricMorphism_cartesianSectionsEvaluation_filtered
    (fun hp' ↦ isInfinityTopos_sectionSpace_of_isToposFibration hp') α hp

/-- **HTT Proposition 6.3.3.3** (April 9, 2017, printed p. 605, PDF p. 623).
Let `A` be a `u`-small filtered partially ordered set (nonempty and directed) and let
`p : X ⟶ nerve A` be a topos fibration. Let `C = sectionSpace p (𝟙 (nerve A))` and let
`C₀ = cartesianSections p` be the full subcategory spanned by the Cartesian sections. Then `C₀`
is an accessible left exact localization of `C`: there is a left exact left adjoint
`L : C ⟶ C₀` of the inclusion (`IsAccessibleLeftExactLocalization`), and the localization functor
`L ≫ ι : C ⟶ C` is accessible in the literal sense of HTT Definition 5.4.2.5
(`AccessibleFunctorsDefinition.IsAccessibleFunctor`), which includes the accessibility of `C`
in the sense of HTT Definition 5.4.2.1. -/
theorem exists_accessibleLeftExactLocalization_cartesianSections_isAccessibleFunctor
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    ∃ L : sectionSpace p (𝟙 (nerve A)) ⟶ (cartesianSections p : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (cartesianSectionsProperty p) L ∧
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
          (L ≫ (cartesianSections p).ι) := by
  let : FunctorToTypes.Small.{u} (nerve A) := ContinuousOrdinalDiagrams.small_nerve A
  let : (sectionSpace p (𝟙 (nerve A))).Quasicategory := hp.quasicategory_sectionSpace _
  obtain ⟨L, hL⟩ :=
    FilteredToposCartesianSections.exists_accessibleLeftExactLocalization_cartesianSections hp
  obtain ⟨κ, hκ⟩ := hL.accessible
  exact ⟨L, hL, AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2
    (isIndAccessible_sectionSpace_of_isToposFibration hp),
    κ, (isSmallKappaContinuous_iff_isKappaContinuousOfSize _ κ).2 hκ⟩

end

end HigherToposTheory
