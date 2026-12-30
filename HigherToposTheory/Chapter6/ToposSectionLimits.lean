module

public import HigherToposTheory.Chapter6.ToposSectionProperties
public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter5.CartesianSectionColimits
public import HigherToposTheory.Chapter3.FlatJoyalCartesianModel
public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import LeanFormalizations.Quasicategories.CoherentCylinder

import all HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter4.OppositeSectionSpaces
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Limits, colimits, and homotopy tower equalizers for topos section spaces

This module establishes the section-space properties needed for
[HTT Lemma 6.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622):

1. Base-change identification `sectionSpace p f ≅ sectionSpace (pullback.snd p f) (𝟙 K)`
   and vertex evaluation `sectionEvaluation p f k`.
2. Pointwise small colimits and pointwise small limits in `sectionSpace p f`
   for any topos fibration `p : X ⟶ S` (via HTT Proposition 5.1.2.2 and
   opposition for coCartesian fibrations), together with `IsLTopMorphism` of
   vertex evaluations, restriction maps, and vertex-evaluation detection of
   `IsLTopMorphism` into `sectionSpace p f`.
3. Categorical-fibration and trivial-Kan-fibration properties of
   `sectionSpaceRestriction`.
4. The Joyal tower homotopy equalizer theorem: the strict limit of a tower of
   categorical fibrations between quasicategories is categorically equivalent
   to the homotopy equalizer formed with `SSet.coherentIso`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Base change and vertex evaluation for section spaces -/

/-- Sections of `p : X ⟶ S` along `f : K ⟶ S` are canonically isomorphic to
sections of the pulled-back fibration `pullback.snd p f : pullback p f ⟶ K`
over `𝟙 K`. -/
def sectionSpaceBaseChangeIso {X S K : SSet.{w}} (p : X ⟶ S) (f : K ⟶ S) :
    sectionSpace p f ≅ sectionSpace (pullback.snd p f) (𝟙 K) where
  hom := (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) (sectionSpace p f)).symm
    ⟨pullback.lift (sectionSpaceHomEquiv p f (sectionSpace p f) (𝟙 _)).val
        (fst K (sectionSpace p f)) (sectionSpaceHomEquiv p f (sectionSpace p f) (𝟙 _)).property,
      by rw [pullback.lift_snd, Category.comp_id]⟩
  inv := (sectionSpaceHomEquiv p f (sectionSpace (pullback.snd p f) (𝟙 K))).symm
    ⟨(sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) _ (𝟙 _)).val ≫ pullback.fst p f, by
      rw [Category.assoc, pullback.condition, ← Category.assoc,
        (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) _ (𝟙 _)).property, Category.comp_id]⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv p f (sectionSpace p f)).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc]
    let m := (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) (sectionSpace p f)).symm
      ⟨pullback.lift (sectionSpaceHomEquiv p f (sectionSpace p f) (𝟙 _)).val
        (fst K (sectionSpace p f)) (sectionSpaceHomEquiv p f (sectionSpace p f) (𝟙 _)).property,
        by rw [pullback.lift_snd, Category.comp_id]⟩
    have h1 : (K ◁ m) ≫ (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) _ m).val := by
      rw [← sectionSpaceHomEquiv_comp_parameter (pullback.snd p f) (𝟙 K) (𝟙 _) m, Category.comp_id m]
    change ((K ◁ m) ≫ (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) _ (𝟙 _)).val) ≫
        pullback.fst p f = _
    rw [h1]
    dsimp only [m]
    rw [Equiv.apply_symm_apply]
    exact pullback.lift_fst _ _ _
  inv_hom_id := by
    apply (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← sectionSpaceHomEquiv_comp_parameter,
        Category.comp_id, Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd, whiskerLeft_fst,
        (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) _ (𝟙 _)).property, Category.comp_id]

/-- Evaluating a section in `sectionSpace p f` at a vertex `k : K _⦋0⦌`, landing
in the strict fiber `pullback p (SSet.const (f.app (op ⦋0⦌) k))`. -/
def sectionEvaluation {X S K : SSet.{w}} (p : X ⟶ S) (f : K ⟶ S) (k : K _⦋0⦌) :
    sectionSpace p f ⟶ pullback p (SSet.const (f.app (op ⦋0⦌) k) : (Δ[0] : SSet.{w}) ⟶ S) :=
  pointSectionEvaluation p f (SSet.const k) ≫
    eqToHom (congrArg (fun i : (Δ[0] : SSet.{w}) ⟶ S ↦ pullback p i) (SSet.const_comp k f))

/-- The first pullback leg of `sectionEvaluation p f k` evaluates the family of
sections at `k`. -/
@[reassoc]
theorem comp_sectionEvaluation_fst {X S K Z : SSet.{w}} (p : X ⟶ S) (f : K ⟶ S) (k : K _⦋0⦌)
    (h : Z ⟶ sectionSpace p f) :
    h ≫ sectionEvaluation p f k ≫ pullback.fst p (SSet.const (f.app (op ⦋0⦌) k)) =
      lift (SSet.const k) (𝟙 Z) ≫ (sectionSpaceHomEquiv p f Z h).val := by
  rw [sectionEvaluation, Category.assoc,
    pullback_fst_after_point_cast p (SSet.const_comp k f),
    pointSectionEvaluation_fst_eq_family, ← Category.assoc]
  congr 1

/-- Under `sectionSpaceBaseChangeIso`, `strictFiberSectionEvaluation` matches
`sectionEvaluation` via `strictFiberPullbackIso`. -/
theorem sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation {X S K : SSet.{w}}
    (p : X ⟶ S) (f : K ⟶ S) (k : K _⦋0⦌) :
    (sectionSpaceBaseChangeIso p f).hom ≫
      strictFiberSectionEvaluation (pullback.snd p f) k ≫
      (strictFiberPullbackIso p f k).hom =
      sectionEvaluation p f k := by
  apply pullback.hom_ext
  · have hpbFst : (strictFiberPullbackIso p f k).hom ≫
        pullback.fst p (SSet.const (f.app (op ⦋0⦌) k)) =
        pullback.fst (pullback.snd p f) (SSet.const k) ≫ pullback.fst p f :=
      strictFiberPullbackIso_hom_fst p f k
    rw [Category.assoc, Category.assoc, hpbFst,
      ← Category.assoc (strictFiberSectionEvaluation _ _), ← Category.assoc,
      comp_strictFiberSectionEvaluation_fst,
      ← Category.id_comp (sectionEvaluation p f k), Category.assoc, Category.assoc,
      comp_sectionEvaluation_fst]
    have hfam : (sectionSpaceHomEquiv (pullback.snd p f) (𝟙 K) (sectionSpace p f)
          (sectionSpaceBaseChangeIso p f).hom).val =
        pullback.lift (sectionSpaceHomEquiv p f (sectionSpace p f) (𝟙 _)).val
          (fst K (sectionSpace p f))
          (sectionSpaceHomEquiv p f (sectionSpace p f) (𝟙 _)).property := by
      change (sectionSpaceHomEquiv _ _ _ ((sectionSpaceHomEquiv _ _ _).symm _)).val = _
      rw [Equiv.apply_symm_apply]
    rw [hfam, pullback.lift_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Restricting a section along `i : K' ⟶ K` and evaluating at `k'` equals
evaluating at `i.app (op ⦋0⦌) k'`. -/
theorem sectionSpaceRestriction_comp_sectionEvaluation {X S K K' : SSet.{w}}
    (p : X ⟶ S) (f : K ⟶ S) (i : K' ⟶ K) (k' : K' _⦋0⦌) :
    sectionSpaceRestriction i p f ≫ sectionEvaluation p (i ≫ f) k' =
      sectionEvaluation p f (i.app (op ⦋0⦌) k') := by
  apply pullback.hom_ext
  · rw [Category.assoc, comp_sectionEvaluation_fst]
    change lift (SSet.const k') (𝟙 (sectionSpace p f)) ≫ _ =
      (𝟙 (sectionSpace p f) ≫ sectionEvaluation p f (i.app (op ⦋0⦌) k') ≫
        pullback.fst p (SSet.const (f.app (op ⦋0⦌) (i.app (op ⦋0⦌) k'))))
    rw [comp_sectionEvaluation_fst, ← Category.id_comp (sectionSpaceRestriction i p f),
      sectionSpaceHomEquiv_comp_restriction, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- When `f = 𝟙 S`, `sectionEvaluation` coincides with `strictFiberSectionEvaluation`. -/
theorem sectionEvaluation_id_eq_strictFiberSectionEvaluation {X S : SSet.{w}}
    (p : X ⟶ S) (s : S _⦋0⦌) :
    sectionEvaluation p (𝟙 S) s = strictFiberSectionEvaluation p s := by
  apply pullback.hom_ext
  · rw [← Category.id_comp (sectionEvaluation p (𝟙 S) s), Category.assoc,
      comp_sectionEvaluation_fst]
    change _ = 𝟙 (sectionSpace p (𝟙 S)) ≫ strictFiberSectionEvaluation p s ≫
      pullback.fst p (SSet.const s)
    rw [comp_strictFiberSectionEvaluation_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Opposite of a section space and pointwise limits for coCartesian fibrations -/

/-- Opposite of the strict vertex fiber over `s` is the strict vertex fiber of
`opFunctor.map p` over `opObjEquiv.symm s`. -/
private theorem isPullback_strictFiberOp {X S : SSet.{w}} (p : X ⟶ S) (s : S _⦋0⦌) :
    IsPullback (opFunctor.map (pullback.fst p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)))
      (opFunctor.map (pullback.snd p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)) ≫
        stdSimplex.isTerminalObj₀.from _)
      (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op) := by
  have h1 := (IsPullback.of_hasPullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).map
    SSet.opEquivalence.functor
  let e0 : (Δ[0] : SSet.{w}).op ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv :=
        { app := fun d ↦ TypeCat.ofHom fun _ ↦
            stdSimplex.objEquiv.symm (SimplexCategory.const (SimplexCategory.rev.obj d.unop) ⦋0⦌ 0)
          naturality := fun _ _ _ ↦ by
            ext _; exact (stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _) }
      hom_inv_id := by
        ext d x; exact (stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _)
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  refine h1.of_iso (Iso.refl _) (Iso.refl _) e0 (Iso.refl _)
    (by simp; rfl) (by simp; exact stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp; rfl) ?_
  ext d x
  rfl

private def strictFiberOpIso {X S : SSet.{w}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).op ≅
      pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op) :=
  (isPullback_strictFiberOp p s).isoPullback

private theorem strictFiberOpIso_hom_fst {X S : SSet.{w}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (strictFiberOpIso p s).hom ≫
      pullback.fst (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op) =
      opFunctor.map (pullback.fst p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)) :=
  (isPullback_strictFiberOp p s).isoPullback_hom_fst

private theorem quasicategory_of_op_quasicategory {X : SSet.{w}} [X.op.Quasicategory] :
    X.Quasicategory := by
  have : (SSet.opEquivalence.inverse.obj X).Quasicategory := inferInstanceAs X.op.Quasicategory
  have : ((SSet.opEquivalence.inverse ⋙ SSet.opEquivalence.functor).obj X).Quasicategory :=
    quasicategory_op (X := SSet.opEquivalence.inverse.obj X)
  exact quasicategory_of_iso (SSet.opEquivalence.counitIso.app X).symm

private def sectionSpaceOpIdIso {X S : SSet.{w}} (p : X ⟶ S) :
    (sectionSpace p (𝟙 S)).op ≅ sectionSpace (opFunctor.map p) (𝟙 S.op) :=
  (sectionSpaceOpIso p (𝟙 S)).trans
    (eqToIso (congrArg (sectionSpace (opFunctor.map p)) (opFunctor.map_id S)))

private theorem sectionSpaceOpIdIso_hom_strictFiberSectionEvaluation {X S : SSet.{w}}
    (p : X ⟶ S) (s : S _⦋0⦌) :
    (sectionSpaceOpIdIso p).hom ≫
      strictFiberSectionEvaluation (opFunctor.map p) (opObjEquiv.symm s) =
      opFunctor.map (strictFiberSectionEvaluation p s) ≫ (strictFiberOpIso p s).hom := by
  apply pullback.hom_ext
  · have hfst := strictFiberOpIso_hom_fst p s
    rw [Category.assoc, Category.assoc, hfst, ← Functor.map_comp,
      comp_strictFiberSectionEvaluation_fst]
    have hR : opFunctor.map (strictFiberSectionEvaluation p s ≫ pullback.fst p (SSet.const s)) =
        opFunctor.map (lift (SSet.const s) (𝟙 _) ≫
          (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val) := by
      rw [← Category.id_comp (strictFiberSectionEvaluation p s), Category.assoc,
        comp_strictFiberSectionEvaluation_fst]
    rw [hR, Functor.map_comp]
    have hFam : (sectionSpaceHomEquiv (opFunctor.map p) (𝟙 S.op) _ (sectionSpaceOpIdIso p).hom).val =
        (Functor.Monoidal.μIso opFunctor S (sectionSpace p (𝟙 S))).hom ≫
          opFunctor.map (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val := by
      have h0 : (sectionSpaceHomEquiv (opFunctor.map p) (opFunctor.map (𝟙 S)) _
            (sectionSpaceOpIso p (𝟙 S)).hom).val =
          (Functor.Monoidal.μIso opFunctor S (sectionSpace p (𝟙 S))).hom ≫
            opFunctor.map (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val :=
        sectionOpTests_val p (𝟙 S) (𝟙 _)
      have hcast : ∀ (g₁ g₂ : S.op ⟶ S.op) (hg : g₁ = g₂) (a : (sectionSpace p (𝟙 S)).op ⟶ sectionSpace (opFunctor.map p) g₁),
          (sectionSpaceHomEquiv (opFunctor.map p) g₂ _ (a ≫ (eqToIso (congrArg (sectionSpace (opFunctor.map p)) hg)).hom)).val =
            (sectionSpaceHomEquiv (opFunctor.map p) g₁ _ a).val := by
        rintro _ _ rfl a; simp
      exact (hcast _ _ (opFunctor.map_id S) (sectionSpaceOpIso p (𝟙 S)).hom).trans h0
    rw [hFam, ← Category.assoc]
    congr 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem quasicategory_sectionSpace_of_innerFibration {X S K : SSet.{w}}
    (p : X ⟶ S) [InnerFibration p] (f : K ⟶ S) :
    (sectionSpace p f).Quasicategory := by
  have : InnerFibration (sectionSpaceRestriction (⊥ : K.Subcomplex).ι p f) := by
    have hq := Functor.PullbackObjObj.ofHasPullback internalHom (⊥ : K.Subcomplex).ι p
    obtain ⟨k, _, _, hpb⟩ := isPullback_sectionSpaceRestriction (⊥ : K.Subcomplex).ι p f hq
    exact (innerFibration_iff _).2 (innerFibrations.of_isPullback hpb
      ((innerFibration_iff _).1 (innerFibration_pullbackObjObjπ hq)))
  have hterm : IsTerminal (sectionSpace p ((⊥ : K.Subcomplex).ι ≫ f)) := by
    refine IsTerminal.ofUniqueHom (fun Z ↦ (sectionSpaceHomEquiv _ _ Z).symm
      ⟨{ app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.1.property
         naturality := fun _ _ _ ↦ by ext x; exact False.elim x.1.property },
       by ext _ x; exact False.elim x.1.property⟩) (fun Z m ↦ ?_)
    apply (sectionSpaceHomEquiv _ _ Z).injective
    apply Subtype.ext
    ext _ x
    exact False.elim x.1.property
  have : (sectionSpace p ((⊥ : K.Subcomplex).ι ≫ f)).Quasicategory :=
    quasicategory_of_iso (hterm.uniqueUpToIso stdSimplex.isTerminalObj₀)
  exact SSet.quasicategory_of_innerFibration (sectionSpaceRestriction (⊥ : K.Subcomplex).ι p f)

/-- **Dual of HTT Proposition 5.1.2.2(1).** For a coCartesian fibration `p : X ⟶ S`,
if every fiber evaluation of a diagram `q : K ⟶ sectionSpace p (𝟙 S)` admits a limit,
then `q` admits a limit cone whose vertex evaluations are all limit cones. -/
theorem IsCocartesianFibration.exists_limitDiagram_sectionSpace_id {X S K : SSet.{w}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (q : K ⟶ sectionSpace p (𝟙 S))
    (h : ∀ s : S _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ pullback p (SSet.const s),
      simplicialLeftConeDiagram.app K ≫ c = q ≫ strictFiberSectionEvaluation p s ∧
      IsLimitDiagram c) :
    ∃ c : simplicialLeftCone K ⟶ sectionSpace p (𝟙 S),
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c ∧
        ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ strictFiberSectionEvaluation p s) := by
  have hpCart : IsCartesianFibration (opFunctor.map p) := hp
  let eSec := sectionSpaceOpIdIso p
  let qOp : K.op ⟶ sectionSpace (opFunctor.map p) (𝟙 S.op) := opFunctor.map q ≫ eSec.hom
  have hOp : ∀ s' : S.op _⦋0⦌, ∃ v : (simplicialUndercategory
      (qOp ≫ strictFiberSectionEvaluation (opFunctor.map p) s')) _⦋0⦌,
      IsInfinityColimit _ v := by
    intro s'
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective s'
    obtain ⟨c, hc, hlim⟩ := h s
    have : InnerFibration (pullback.snd (opFunctor.map p)
        (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback (opFunctor.map p)
          (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
        ((innerFibration_iff _).1 hpCart.innerFibration))
    have : (pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s))).Quasicategory :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).op.Quasicategory :=
      quasicategory_of_iso (strictFiberOpIso p s)
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).Quasicategory :=
      quasicategory_of_op_quasicategory (X := pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S))
    let c' : simplicialRightCone K.op ⟶ pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s)) :=
      oppositeLimitConeDiagram c ≫ (strictFiberOpIso p s).hom
    have hc'_base : simplicialRightConeDiagram.app K.op ≫ c' =
        qOp ≫ strictFiberSectionEvaluation (opFunctor.map p) (opObjEquiv.symm s) := by
      have h1 : simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c =
          opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) := by
        simp [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]
      simp only [c', qOp, eSec, ← Category.assoc, h1, hc, Functor.map_comp]
      rw [Category.assoc, Category.assoc, sectionSpaceOpIdIso_hom_strictFiberSectionEvaluation]
    have hcol : IsColimitDiagram c' :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberOpIso p s).hom) _).2
        ((isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim)
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c', hc'_base⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hcol
  obtain ⟨cOp, hcOp, hcolOp, hcolEvalOp⟩ :=
    IsCartesianFibration.exists_colimitDiagram_sectionSpace (opFunctor.map p) hpCart qOp hOp
  let c : simplicialLeftCone K ⟶ sectionSpace p (𝟙 S) :=
    (SSet.opEquivalence.counitIso.app (simplicialLeftCone K)).inv ≫
      opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ cOp ≫ eSec.inv) ≫
      (SSet.opEquivalence.counitIso.app (sectionSpace p (𝟙 S))).hom
  have hOpp : oppositeLimitConeDiagram c = cOp ≫ eSec.inv := by
    have h1 : opFunctor.map c = (simplicialLeftConeOpIso K).hom ≫ cOp ≫ eSec.inv := by
      ext d x; rfl
    change (simplicialLeftConeOpIso K).inv ≫ opFunctor.map c = _
    rw [h1, Iso.inv_hom_id_assoc]
  have hc_base : simplicialLeftConeDiagram.app K ≫ c = q := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    have h1 : opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) =
        simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c := by
      simp [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]
    change opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) = opFunctor.map q
    rw [h1, hOpp, ← Category.assoc, hcOp]
    simp [qOp, eSec]
  have : InnerFibration (opFunctor.map p) := hpCart.innerFibration
  have hSecOpQ : (sectionSpace (opFunctor.map p) (𝟙 S.op)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration (opFunctor.map p) (𝟙 S.op)
  have : (sectionSpace p (𝟙 S)).op.Quasicategory := quasicategory_of_iso eSec
  have hSecQ : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_of_op_quasicategory
  have hc_lim : IsLimitDiagram c := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite, hOpp]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eSec.inv) cOp).2 hcolOp
  refine ⟨c, hc_base, hc_lim, fun s ↦ ?_⟩
  have : InnerFibration (pullback.snd (opFunctor.map p)
      (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback (opFunctor.map p)
        (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
      ((innerFibration_iff _).1 hpCart.innerFibration))
  have : (pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s))).Quasicategory :=
    SSet.quasicategory_of_innerFibration
      (pullback.snd (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
  have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).op.Quasicategory :=
    quasicategory_of_iso (strictFiberOpIso p s)
  have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).Quasicategory :=
    quasicategory_of_op_quasicategory (X := pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S))
  have hcomp : oppositeLimitConeDiagram (c ≫ strictFiberSectionEvaluation p s) =
      (cOp ≫ strictFiberSectionEvaluation (opFunctor.map p) (opObjEquiv.symm s)) ≫
        (strictFiberOpIso p s).inv := by
    have h1 : oppositeLimitConeDiagram (c ≫ strictFiberSectionEvaluation p s) =
        oppositeLimitConeDiagram c ≫ opFunctor.map (strictFiberSectionEvaluation p s) := by
      simp [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
    rw [h1, hOpp, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
    exact (sectionSpaceOpIdIso_hom_strictFiberSectionEvaluation p s).symm
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2 (hcomp.symm ▸
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberOpIso p s).inv) _).2
      (hcolEvalOp (opObjEquiv.symm s)))

/-- **Dual of HTT Proposition 5.1.2.2(2).** For a coCartesian fibration `p : X ⟶ S`,
a cone in `sectionSpace p (𝟙 S)` is limiting iff every vertex evaluation is limiting
(assuming each fiber diagram admits a limit). -/
theorem IsCocartesianFibration.isLimitDiagram_sectionSpace_id_iff {X S K : SSet.{w}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (c : simplicialLeftCone K ⟶ sectionSpace p (𝟙 S))
    (h : ∀ s : S _⦋0⦌, ∃ c' : simplicialLeftCone K ⟶ pullback p (SSet.const s),
      simplicialLeftConeDiagram.app K ≫ c' =
        (simplicialLeftConeDiagram.app K ≫ c) ≫ strictFiberSectionEvaluation p s ∧
      IsLimitDiagram c') :
    IsLimitDiagram c ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ strictFiberSectionEvaluation p s) := by
  have hpCart : IsCartesianFibration (opFunctor.map p) := hp
  let eSec := sectionSpaceOpIdIso p
  have : InnerFibration (opFunctor.map p) := hpCart.innerFibration
  have hSecOpQ : (sectionSpace (opFunctor.map p) (𝟙 S.op)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration (opFunctor.map p) (𝟙 S.op)
  have hSecOpQ' : (sectionSpace p (𝟙 S)).op.Quasicategory := quasicategory_of_iso eSec
  have hSecQ : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_of_op_quasicategory
  let cOp : simplicialRightCone K.op ⟶ sectionSpace (opFunctor.map p) (𝟙 S.op) :=
    oppositeLimitConeDiagram c ≫ eSec.hom
  have hOp : ∀ s' : S.op _⦋0⦌, ∃ v : (simplicialUndercategory
      ((simplicialRightConeDiagram.app K.op ≫ cOp) ≫
        strictFiberSectionEvaluation (opFunctor.map p) s')) _⦋0⦌,
      IsInfinityColimit _ v := by
    intro s'
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective s'
    obtain ⟨c', hc', hlim'⟩ := h s
    have : InnerFibration (pullback.snd (opFunctor.map p)
        (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback (opFunctor.map p)
          (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
        ((innerFibration_iff _).1 hpCart.innerFibration))
    have : (pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s))).Quasicategory :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).op.Quasicategory :=
      quasicategory_of_iso (strictFiberOpIso p s)
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).Quasicategory :=
      quasicategory_of_op_quasicategory (X := pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S))
    let d' : simplicialRightCone K.op ⟶ pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s)) :=
      oppositeLimitConeDiagram c' ≫ (strictFiberOpIso p s).hom
    have hd'_base : simplicialRightConeDiagram.app K.op ≫ d' =
        (simplicialRightConeDiagram.app K.op ≫ cOp) ≫
          strictFiberSectionEvaluation (opFunctor.map p) (opObjEquiv.symm s) := by
      have h1 : simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c' =
          opFunctor.map (simplicialLeftConeDiagram.app K ≫ c') := by
        simp [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]
      have h2 : simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c =
          opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) := by
        simp [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]
      simp only [d', cOp, eSec, ← Category.assoc, h1, hc', Functor.map_comp, h2]
      simp only [Category.assoc, sectionSpaceOpIdIso_hom_strictFiberSectionEvaluation]
    have hcol' : IsColimitDiagram d' :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberOpIso p s).hom) _).2
        ((isLimitDiagram_iff_isColimitDiagram_opposite c').1 hlim')
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨d', hd'_base⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hcol'
  have hIff := IsCartesianFibration.isColimitDiagram_sectionSpace_iff (opFunctor.map p) hpCart cOp hOp
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  have h1 : IsColimitDiagram (oppositeLimitConeDiagram c) ↔ IsColimitDiagram cOp :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eSec.hom) _).symm
  rw [h1, hIff]
  constructor
  · intro hAll s
    have : InnerFibration (pullback.snd (opFunctor.map p)
        (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback (opFunctor.map p)
          (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
        ((innerFibration_iff _).1 hpCart.innerFibration))
    have : (pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s))).Quasicategory :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).op.Quasicategory :=
      quasicategory_of_iso (strictFiberOpIso p s)
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).Quasicategory :=
      quasicategory_of_op_quasicategory (X := pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S))
    have hcomp : oppositeLimitConeDiagram (c ≫ strictFiberSectionEvaluation p s) ≫
          (strictFiberOpIso p s).hom =
        cOp ≫ strictFiberSectionEvaluation (opFunctor.map p) (opObjEquiv.symm s) := by
      simp only [cOp, eSec, oppositeLimitConeDiagram, Functor.map_comp, Category.assoc,
        sectionSpaceOpIdIso_hom_strictFiberSectionEvaluation]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberOpIso p s).hom) _).1
        (hcomp.symm ▸ hAll (opObjEquiv.symm s)))
  · intro hAll s'
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective s'
    have : InnerFibration (pullback.snd (opFunctor.map p)
        (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback (opFunctor.map p)
          (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
        ((innerFibration_iff _).1 hpCart.innerFibration))
    have : (pullback (opFunctor.map p) (SSet.const (opObjEquiv.symm s))).Quasicategory :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (opFunctor.map p) (SSet.const (opObjEquiv.symm s) : (Δ[0] : SSet.{w}) ⟶ S.op))
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).op.Quasicategory :=
      quasicategory_of_iso (strictFiberOpIso p s)
    have : (pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S)).Quasicategory :=
      quasicategory_of_op_quasicategory (X := pullback p (SSet.const s : (Δ[0] : SSet.{w}) ⟶ S))
    have hcomp : cOp ≫ strictFiberSectionEvaluation (opFunctor.map p) (opObjEquiv.symm s) =
        oppositeLimitConeDiagram (c ≫ strictFiberSectionEvaluation p s) ≫
          (strictFiberOpIso p s).hom := by
      simp only [cOp, eSec, oppositeLimitConeDiagram, Functor.map_comp, Category.assoc,
        sectionSpaceOpIdIso_hom_strictFiberSectionEvaluation]
    exact hcomp.symm ▸ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberOpIso p s).hom) _).2
      ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 (hAll s))

/-! ### Pointwise limits, colimits, and `IsLTopMorphism` for topos fibrations -/

/-- The section space of a topos fibration along any diagram is a quasicategory. -/
theorem IsToposFibration.quasicategory_sectionSpace {X S K : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S) :
    (sectionSpace p f).Quasicategory := by
  have : InnerFibration p := hp.isCartesian.innerFibration
  have : InnerFibration (sectionSpaceRestriction (⊥ : K.Subcomplex).ι p f) := by
    have hq := Functor.PullbackObjObj.ofHasPullback internalHom (⊥ : K.Subcomplex).ι p
    obtain ⟨k, _, _, hpb⟩ := isPullback_sectionSpaceRestriction (⊥ : K.Subcomplex).ι p f hq
    exact (innerFibration_iff _).2 (innerFibrations.of_isPullback hpb
      ((innerFibration_iff _).1 (innerFibration_pullbackObjObjπ hq)))
  have hterm : IsTerminal (sectionSpace p ((⊥ : K.Subcomplex).ι ≫ f)) := by
    refine IsTerminal.ofUniqueHom (fun Z ↦ (sectionSpaceHomEquiv _ _ Z).symm
      ⟨{ app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.1.property
         naturality := fun _ _ _ ↦ by ext x; exact False.elim x.1.property },
       by ext _ x; exact False.elim x.1.property⟩) (fun Z m ↦ ?_)
    apply (sectionSpaceHomEquiv _ _ Z).injective
    apply Subtype.ext
    ext _ x
    exact False.elim x.1.property
  have : (sectionSpace p ((⊥ : K.Subcomplex).ι ≫ f)).Quasicategory :=
    quasicategory_of_iso (hterm.uniqueUpToIso stdSimplex.isTerminalObj₀)
  exact SSet.quasicategory_of_innerFibration (sectionSpaceRestriction (⊥ : K.Subcomplex).ι p f)

/-- For a topos fibration `p : X ⟶ S`, every `u`-small diagram in `sectionSpace p f`
admits a colimit cone whose vertex evaluations are all colimit cones. -/
theorem IsToposFibration.exists_smallColimitDiagram_sectionSpace {X S K J : SSet.{u + 1}}
    {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S)
    [FunctorToTypes.Small.{u} J] (q : J ⟶ sectionSpace p f) :
    ∃ c : simplicialRightCone J ⟶ sectionSpace p f,
      simplicialRightConeDiagram.app J ≫ c = q ∧ IsColimitDiagram c ∧
        ∀ k : K _⦋0⦌, IsColimitDiagram (c ≫ sectionEvaluation p f k) := by
  let hp' := hp.pullback f
  let e := sectionSpaceBaseChangeIso p f
  have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
  have : (sectionSpace (pullback.snd p f) (𝟙 K)).Quasicategory :=
    hp'.quasicategory_sectionSpace (𝟙 K)
  have hfib : ∀ k : K _⦋0⦌, ∃ v : (simplicialUndercategory
      ((q ≫ e.hom) ≫ strictFiberSectionEvaluation (pullback.snd p f) k)) _⦋0⦌,
      IsInfinityColimit _ v := by
    intro k
    have : (Limits.pullback (pullback.snd p f) (SSet.const k)).Quasicategory :=
      (hp'.fiberTopos k).quasicategory
    obtain ⟨c, hc, hcol⟩ := (hp'.fiberTopos k).exists_smallColimitDiagram
      ((q ≫ e.hom) ≫ strictFiberSectionEvaluation (pullback.snd p f) k)
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hcol
  obtain ⟨c', hc', hcol', heval'⟩ :=
    IsCartesianFibration.exists_colimitDiagram_sectionSpace (pullback.snd p f) hp'.isCartesian
      (q ≫ e.hom) hfib
  refine ⟨c' ≫ e.inv, ?_,
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c').2 hcol',
    fun k ↦ ?_⟩
  · rw [← Category.assoc, hc', Category.assoc, e.hom_inv_id, Category.comp_id]
  · have : (Limits.pullback (pullback.snd p f) (SSet.const k)).Quasicategory :=
      (hp'.fiberTopos k).quasicategory
    have : (Limits.pullback p (SSet.const (f.app (op ⦋0⦌) k))).Quasicategory :=
      (hp.fiberTopos _).quasicategory
    have hcomp : (c' ≫ e.inv) ≫ sectionEvaluation p f k =
        (c' ≫ strictFiberSectionEvaluation (pullback.snd p f) k) ≫
          (strictFiberPullbackIso p f k).hom := by
      rw [← sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation p f k]
      simp only [e, Category.assoc, Iso.inv_hom_id_assoc]
    exact hcomp.symm ▸ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberPullbackIso p f k).hom) _).2
      (heval' k)

/-- For a topos fibration `p : X ⟶ S`, a `u`-small cocone in `sectionSpace p f` is
colimiting iff every vertex evaluation is colimiting. -/
theorem IsToposFibration.isColimitDiagram_sectionSpace_iff {X S K J : SSet.{u + 1}}
    {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S)
    [FunctorToTypes.Small.{u} J] (c : simplicialRightCone J ⟶ sectionSpace p f) :
    IsColimitDiagram c ↔ ∀ k : K _⦋0⦌, IsColimitDiagram (c ≫ sectionEvaluation p f k) := by
  let hp' := hp.pullback f
  let e := sectionSpaceBaseChangeIso p f
  have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
  have : (sectionSpace (pullback.snd p f) (𝟙 K)).Quasicategory :=
    hp'.quasicategory_sectionSpace (𝟙 K)
  have hfib : ∀ k : K _⦋0⦌, ∃ v : (simplicialUndercategory
      ((simplicialRightConeDiagram.app J ≫ (c ≫ e.hom)) ≫
        strictFiberSectionEvaluation (pullback.snd p f) k)) _⦋0⦌,
      IsInfinityColimit _ v := by
    intro k
    have : (Limits.pullback (pullback.snd p f) (SSet.const k)).Quasicategory :=
      (hp'.fiberTopos k).quasicategory
    obtain ⟨c', hc', hcol'⟩ := (hp'.fiberTopos k).exists_smallColimitDiagram (K := J)
      ((simplicialRightConeDiagram.app J ≫ (c ≫ e.hom)) ≫
        strictFiberSectionEvaluation (pullback.snd p f) k)
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c', hc'⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hcol'
  calc IsColimitDiagram c
      ↔ IsColimitDiagram (c ≫ e.hom) :=
        (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) c).symm
    _ ↔ ∀ k : K _⦋0⦌,
        IsColimitDiagram ((c ≫ e.hom) ≫ strictFiberSectionEvaluation (pullback.snd p f) k) :=
        IsCartesianFibration.isColimitDiagram_sectionSpace_iff (pullback.snd p f) hp'.isCartesian
          (c ≫ e.hom) hfib
    _ ↔ ∀ k : K _⦋0⦌, IsColimitDiagram (c ≫ sectionEvaluation p f k) := by
        refine forall_congr' fun k ↦ ?_
        have : (Limits.pullback (pullback.snd p f) (SSet.const k)).Quasicategory :=
          (hp'.fiberTopos k).quasicategory
        have : (Limits.pullback p (SSet.const (f.app (op ⦋0⦌) k))).Quasicategory :=
          (hp.fiberTopos _).quasicategory
        have hcomp : ((c ≫ e.hom) ≫ strictFiberSectionEvaluation (pullback.snd p f) k) ≫
              (strictFiberPullbackIso p f k).hom = c ≫ sectionEvaluation p f k := by
          rw [← sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation p f k]
          simp only [e, Category.assoc]
        exact hcomp ▸ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberPullbackIso p f k).hom) _).symm

/-- For a topos fibration `p : X ⟶ S`, every `u`-small diagram in `sectionSpace p f`
admits a limit cone whose vertex evaluations are all limit cones. -/
theorem IsToposFibration.exists_smallLimitDiagram_sectionSpace {X S K J : SSet.{u + 1}}
    {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S)
    [FunctorToTypes.Small.{u} J] (q : J ⟶ sectionSpace p f) :
    ∃ c : simplicialLeftCone J ⟶ sectionSpace p f,
      simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c ∧
        ∀ k : K _⦋0⦌, IsLimitDiagram (c ≫ sectionEvaluation p f k) := by
  let hp' := hp.pullback f
  let e := sectionSpaceBaseChangeIso p f
  have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
  have : (sectionSpace (pullback.snd p f) (𝟙 K)).Quasicategory :=
    hp'.quasicategory_sectionSpace (𝟙 K)
  obtain ⟨c', hc', hlim', heval'⟩ := hp'.isCocartesian.exists_limitDiagram_sectionSpace_id
    (q ≫ e.hom) (fun k ↦ (hp'.fiberTopos k).exists_smallLimitDiagram _)
  refine ⟨c' ≫ e.inv, ?_,
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c').2 hlim',
    fun k ↦ ?_⟩
  · rw [← Category.assoc, hc', Category.assoc, e.hom_inv_id, Category.comp_id]
  · have : (Limits.pullback (pullback.snd p f) (SSet.const k)).Quasicategory :=
      (hp'.fiberTopos k).quasicategory
    have : (Limits.pullback p (SSet.const (f.app (op ⦋0⦌) k))).Quasicategory :=
      (hp.fiberTopos _).quasicategory
    have hcomp : (c' ≫ e.inv) ≫ sectionEvaluation p f k =
        (c' ≫ strictFiberSectionEvaluation (pullback.snd p f) k) ≫
          (strictFiberPullbackIso p f k).hom := by
      rw [← sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation p f k]
      simp only [e, Category.assoc, Iso.inv_hom_id_assoc]
    exact hcomp.symm ▸ (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberPullbackIso p f k).hom) _).2
      (heval' k)

/-- For a topos fibration `p : X ⟶ S`, a `u`-small cone in `sectionSpace p f` is
limiting iff every vertex evaluation is limiting. -/
theorem IsToposFibration.isLimitDiagram_sectionSpace_iff {X S K J : SSet.{u + 1}}
    {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S)
    [FunctorToTypes.Small.{u} J] (c : simplicialLeftCone J ⟶ sectionSpace p f) :
    IsLimitDiagram c ↔ ∀ k : K _⦋0⦌, IsLimitDiagram (c ≫ sectionEvaluation p f k) := by
  let hp' := hp.pullback f
  let e := sectionSpaceBaseChangeIso p f
  have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
  have : (sectionSpace (pullback.snd p f) (𝟙 K)).Quasicategory :=
    hp'.quasicategory_sectionSpace (𝟙 K)
  calc IsLimitDiagram c
      ↔ IsLimitDiagram (c ≫ e.hom) :=
        (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) c).symm
    _ ↔ ∀ k : K _⦋0⦌,
        IsLimitDiagram ((c ≫ e.hom) ≫ strictFiberSectionEvaluation (pullback.snd p f) k) :=
        hp'.isCocartesian.isLimitDiagram_sectionSpace_id_iff (c ≫ e.hom)
          (fun k ↦ (hp'.fiberTopos k).exists_smallLimitDiagram (K := J) _)
    _ ↔ ∀ k : K _⦋0⦌, IsLimitDiagram (c ≫ sectionEvaluation p f k) := by
        refine forall_congr' fun k ↦ ?_
        have : (Limits.pullback (pullback.snd p f) (SSet.const k)).Quasicategory :=
          (hp'.fiberTopos k).quasicategory
        have : (Limits.pullback p (SSet.const (f.app (op ⦋0⦌) k))).Quasicategory :=
          (hp.fiberTopos _).quasicategory
        have hcomp : ((c ≫ e.hom) ≫ strictFiberSectionEvaluation (pullback.snd p f) k) ≫
              (strictFiberPullbackIso p f k).hom = c ≫ sectionEvaluation p f k := by
          rw [← sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation p f k]
          simp only [e, Category.assoc]
        exact hcomp ▸ (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberPullbackIso p f k).hom) _).symm

/-- Every section space of a topos fibration admits all finite limits. -/
theorem IsToposFibration.exists_finiteLimitDiagram_sectionSpace {X S K : SSet.{u + 1}}
    {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S) :
    ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ sectionSpace p f,
      ∃ c : simplicialLeftCone J ⟶ sectionSpace p f,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c := by
  intro J hJ q
  have : FunctorToTypes.Small.{u} J := small_of_finite.{u, u + 1} J hJ
  obtain ⟨c, hc, hlim, _⟩ := hp.exists_smallLimitDiagram_sectionSpace f q
  exact ⟨c, hc, hlim⟩

/-- Evaluation at a vertex of `K` on `sectionSpace p f` is an `LTop`-morphism. -/
theorem isLTopMorphism_sectionEvaluation {X S K : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S) (k : K _⦋0⦌) :
    IsLTopMorphism.{u} (sectionEvaluation p f k) := by
  have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
  have : (Limits.pullback p (SSet.const (f.app (op ⦋0⦌) k))).Quasicategory :=
    (hp.fiberTopos _).quasicategory
  refine ⟨fun {J} hSmall c hc ↦ ?_, fun J hJ c hc ↦ ?_⟩
  · have : FunctorToTypes.Small.{u} J := hSmall
    exact (hp.isColimitDiagram_sectionSpace_iff f c).1 hc k
  · have : FunctorToTypes.Small.{u} J := small_of_finite.{u, u + 1} J hJ
    exact (hp.isLimitDiagram_sectionSpace_iff f c).1 hc k

/-- A functor `G : Z ⟶ sectionSpace p f` from a finitely complete quasicategory
is an `LTop`-morphism iff every vertex evaluation `G ≫ sectionEvaluation p f k`
is an `LTop`-morphism. -/
theorem isLTopMorphism_into_sectionSpace_iff {Z X S K : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S) (G : Z ⟶ sectionSpace p f) :
    IsLTopMorphism.{u} G ↔
      ∀ k : K _⦋0⦌, IsLTopMorphism.{u} (G ≫ sectionEvaluation p f k) := by
  have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
  constructor
  · intro hG k
    exact hG.comp (isLTopMorphism_sectionEvaluation hp f k)
  · intro h
    refine ⟨fun {J} hSmall c hc ↦ ?_, fun J hJ c hc ↦ ?_⟩
    · have : FunctorToTypes.Small.{u} J := hSmall
      exact (hp.isColimitDiagram_sectionSpace_iff f (c ≫ G)).2 (fun k ↦ by
        have h1 : (c ≫ G) ≫ sectionEvaluation p f k = c ≫ (G ≫ sectionEvaluation p f k) :=
          Category.assoc c G _
        exact h1.symm ▸ (h k).1 c hc)
    · have : FunctorToTypes.Small.{u} J := small_of_finite.{u, u + 1} J hJ
      change IsLimitDiagram (c ≫ G : simplicialLeftCone J ⟶ sectionSpace p f)
      rw [hp.isLimitDiagram_sectionSpace_iff f]
      intro k
      have h1 : (c ≫ G) ≫ sectionEvaluation p f k = c ≫ (G ≫ sectionEvaluation p f k) :=
        Category.assoc c G _
      exact h1.symm ▸ (h k).2 J c hc

/-- Restriction of sections of a topos fibration along any simplicial map
`i : K' ⟶ K` is an `LTop`-morphism. -/
theorem isLTopMorphism_sectionSpaceRestriction {X S K K' : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S) (i : K' ⟶ K) :
    IsLTopMorphism.{u} (sectionSpaceRestriction i p f) := by
  have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
  rw [isLTopMorphism_into_sectionSpace_iff hp (i ≫ f)]
  intro k'
  rw [sectionSpaceRestriction_comp_sectionEvaluation]
  exact isLTopMorphism_sectionEvaluation hp f (i.app (op ⦋0⦌) k')

/-! ### Fibration properties of `sectionSpaceRestriction` -/

/-- If `p : X ⟶ S` is a categorical fibration and `i : A ⟶ B` is a monomorphism,
then `sectionSpaceRestriction i p g` is a categorical fibration. -/
theorem categoricalFibrations_sectionSpaceRestriction {A B X S : SSet.{w}}
    {i : A ⟶ B} [Mono i] {p : X ⟶ S} (hp : categoricalFibrations p) (g : B ⟶ S) :
    categoricalFibrations (sectionSpaceRestriction i p g) := by
  let := joyalModelCategory.{w}
  rw [← joyalModelCategory_classes.{w}.2.2, ← HomotopicalAlgebra.trivialCofibrations_rlp]
  intro K L j hj
  have hj_mono : Mono j := by
    have hc : HomotopicalAlgebra.Cofibration j :=
      ((HomotopicalAlgebra.mem_trivialCofibrations_iff j).1 hj).1
    rw [HomotopicalAlgebra.cofibration_iff, joyalModelCategory_classes.{w}.1] at hc
    exact hc
  have hj_we : HomotopicalAlgebra.WeakEquivalence j :=
    ((HomotopicalAlgebra.mem_trivialCofibrations_iff j).1 hj).2
  constructor
  intro a c sq
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{w}) i j
  have hP_tc : HomotopicalAlgebra.trivialCofibrations SSet.{w} P.ι :=
    (MarkedSSet.joyal_cartesian_pushoutProduct P
      ((HomotopicalAlgebra.cofibration_iff i).2 (by rw [joyalModelCategory_classes.{w}.1]; exact inferInstance))
      ((HomotopicalAlgebra.cofibration_iff j).2 (by rw [joyalModelCategory_classes.{w}.1]; exact hj_mono))).2
      (Or.inr hj_we)
  let a' := (sectionSpaceHomEquiv p g K a).val
  let c' := (sectionSpaceHomEquiv p (i ≫ g) L c).val
  have hComm : (i ▷ K) ≫ a' = (A ◁ j) ≫ c' := by
    rw [← sectionSpaceHomEquiv_comp_restriction p g i a,
      ← sectionSpaceHomEquiv_comp_parameter p (i ≫ g) c j, sq.w]
  let top : P.pt ⟶ X := P.isPushout.desc a' c' hComm
  have hSq : CommSq top P.ι p (fst B L ≫ g) := ⟨by
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc]
      calc a' ≫ p = fst B K ≫ g := (sectionSpaceHomEquiv p g K a).property
        _ = (B ◁ j) ≫ fst B L ≫ g := by rw [whiskerLeft_fst_assoc]
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc]
      calc c' ≫ p = fst A L ≫ i ≫ g := (sectionSpaceHomEquiv p (i ≫ g) L c).property
        _ = (i ▷ L) ≫ fst B L ≫ g := by rw [whiskerRight_fst_assoc]⟩
  have hp_fib : (HomotopicalAlgebra.trivialCofibrations SSet.{w}).rlp p := by
    rw [HomotopicalAlgebra.trivialCofibrations_rlp, joyalModelCategory_classes.{w}.2.2]; exact hp
  obtain ⟨l⟩ := ((hp_fib P.ι hP_tc).sq_hasLift hSq).exists_lift
  let liftMap : L ⟶ sectionSpace p g :=
    (sectionSpaceHomEquiv p g L).symm ⟨l.l, l.fac_right⟩
  refine CommSq.HasLift.mk' ⟨liftMap, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv p g K).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    calc (B ◁ j) ≫ l.l = P.inl ≫ P.ι ≫ l.l := by rw [P.inl_ι_assoc]; rfl
      _ = P.inl ≫ top := by rw [l.fac_left]
      _ = a' := P.isPushout.inl_desc _ _ _
  · apply (sectionSpaceHomEquiv p (i ≫ g) L).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, Equiv.apply_symm_apply]
    calc (i ▷ L) ≫ l.l = P.inr ≫ P.ι ≫ l.l := by rw [P.inr_ι_assoc]; rfl
      _ = P.inr ≫ top := by rw [l.fac_left]
      _ = c' := P.isPushout.inr_desc _ _ _

/-- If `p : X ⟶ S` is an inner fibration and `i : A ⟶ B` is inner anodyne,
then `sectionSpaceRestriction i p g` is a trivial Kan fibration. -/
theorem trivialKanFibrations_sectionSpaceRestriction_of_innerAnodyne {A B X S : SSet.{w}}
    {i : A ⟶ B} (hi : innerAnodyneExtensions i) {p : X ⟶ S} [InnerFibration p] (g : B ⟶ S) :
    trivialKanFibrations (sectionSpaceRestriction i p g) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨k, _, _, hpb⟩ := isPullback_sectionSpaceRestriction i p g q
  have htriv : trivialKanFibrations q.π := trivialKanFibrations_pullbackHom_of_innerAnodyne hi p
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv ⊢
  exact (monomorphisms SSet.{w}).rlp.of_isPullback hpb htriv

/-- Restricting sections of an inner fibration along an inner horn inclusion
`Λ[n + 2, i] ↪ Δ[n + 2]` is a trivial Kan fibration. -/
theorem trivialKanFibrations_sectionSpaceRestriction_innerHorn {X S : SSet.{w}}
    {p : X ⟶ S} [InnerFibration p] {n : ℕ} {i : Fin (n + 3)}
    (hi0 : 0 < i) (hin : i < Fin.last (n + 2)) (g : (Δ[n + 2] : SSet.{w}) ⟶ S) :
    trivialKanFibrations (sectionSpaceRestriction (horn (n + 2) i).ι p g) :=
  trivialKanFibrations_sectionSpaceRestriction_of_innerAnodyne
    (SSet.innerAnodyneExtensions.horn_ι hi0 hin) g

/-! ### Joyal tower homotopy equalizer -/

/-- `SSet.coherentIso.{u + 1}` is degreewise `u`-small (finite in every degree). -/
theorem small_coherentIso : FunctorToTypes.Small.{u} SSet.coherentIso.{u + 1} := by
  intro ⟨n⟩
  refine small_of_injective (f := fun x : SSet.coherentIso.{u + 1}.obj (op n) ↦
    fun i : Fin (n.len + 1) ↦ WalkingIso.equivBool
      (SSet.coherentIso.homEquivVertices (stdSimplex.obj n) (SSet.yonedaEquiv.symm x)
        (stdSimplex.obj₀Equiv.symm i))) ?_
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply (SSet.coherentIso.homEquivVertices _).injective
  funext v
  have hv := congrFun h (stdSimplex.obj₀Equiv v)
  dsimp only at hv
  have hsymm : stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v) = v := Equiv.symm_apply_apply _ _
  rw [hsymm] at hv
  exact WalkingIso.equivBool.injective hv

/-- The product `∏_{n : ℕ} Y_n` associated to a tower `Y : ℕᵒᵖ ⥤ SSet.{u + 1}`. -/
abbrev towerProduct (Y : ℕᵒᵖ ⥤ SSet.{u + 1}) : SSet.{u + 1} :=
  ∏ᶜ (fun n : ULift.{u} ℕ ↦ Y.obj (op n.down))

/-- The shift endomorphism on `towerProduct Y` sending coordinate `n` to the
transition map `Y_{n + 1} ⟶ Y_n`. -/
def towerShift (Y : ℕᵒᵖ ⥤ SSet.{u + 1}) : towerProduct Y ⟶ towerProduct Y :=
  Pi.lift fun n : ULift.{u} ℕ ↦
    Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n.down + 1⟩ ≫
      Y.map (homOfLE (Nat.le_succ n.down)).op

/-- The diagonal-shift map `⟨𝟙, shift⟩ : P ⟶ P ⊗ P`. -/
def towerDiagShift (Y : ℕᵒᵖ ⥤ SSet.{u + 1}) :
    towerProduct Y ⟶ towerProduct Y ⊗ towerProduct Y :=
  lift (𝟙 (towerProduct Y)) (towerShift Y)

/-- The endpoint evaluation map `(ev_{x₀}, ev_{x₁}) : Fun(J, P) ⟶ P ⊗ P`,
where `J = SSet.coherentIso.{u + 1}`. -/
def towerCoherentEval (Y : ℕᵒᵖ ⥤ SSet.{u + 1}) :
    (ihom SSet.coherentIso.{u + 1}).obj (towerProduct Y) ⟶
      towerProduct Y ⊗ towerProduct Y :=
  lift (evalAtVertex SSet.coherentIso.x₀ (towerProduct Y))
    (evalAtVertex SSet.coherentIso.x₁ (towerProduct Y))

/-- The Joyal homotopy equalizer of `𝟙` and `towerShift Y`. -/
abbrev towerHomotopyEqualizer (Y : ℕᵒᵖ ⥤ SSet.{u + 1}) : SSet.{u + 1} :=
  pullback (towerDiagShift Y) (towerCoherentEval Y)

/-- The canonical comparison map from the strict tower limit `limit Y` into
`towerHomotopyEqualizer Y`. -/
def towerToHomotopyEqualizer (Y : ℕᵒᵖ ⥤ SSet.{u + 1}) :
    limit Y ⟶ towerHomotopyEqualizer Y :=
  pullback.lift
    (Pi.lift fun n : ULift.{u} ℕ ↦ limit.π Y (op n.down))
    ((Pi.lift fun n : ULift.{u} ℕ ↦ limit.π Y (op n.down)) ≫
      curry (snd SSet.coherentIso.{u + 1} (towerProduct Y)))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
          lift_fst, lift_fst, Category.comp_id, comp_evalAtVertex,
          uncurry_natural_left, uncurry_curry, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
      · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
          lift_snd, lift_snd, comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
          whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
        apply Limits.Pi.hom_ext; intro ⟨n⟩
        rw [Category.assoc, towerShift, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
        exact limit.w Y (homOfLE (Nat.le_succ n)).op)

/-- The endpoint evaluation `(ev_{x₀}, ev_{x₁}) : Fun(J, X) ⟶ X ⊗ X` is a
categorical fibration for every quasicategory `X`. -/
theorem categoricalFibrations_coherentEval {X : SSet.{w}} [X.Quasicategory] :
    categoricalFibrations
      (lift (evalAtVertex SSet.coherentIso.x₀ X) (evalAtVertex SSet.coherentIso.x₁ X) :
        (ihom SSet.coherentIso.{w}).obj X ⟶ X ⊗ X) := by
  let J := SSet.coherentIso.{w}
  -- Identify `{x₀, x₁}` as a subcomplex of `J`.
  let S01 : J.Subcomplex :=
    Subcomplex.range (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J) ⊔
      Subcomplex.range (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J)
  have hneq : SSet.coherentIso.x₀.{w} ≠ SSet.coherentIso.x₁.{w} := by
    intro h
    exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦
      WalkingIso.equivBool (v.obj 0)) h)
  -- `((ihom S01).obj X)` is isomorphic to `X ⊗ X`, and `lift ev₀ ev₁` is `(pre S01.ι).app X`
  -- up to that isomorphism.
  let in0 : (Δ[0] : SSet.{w}) ⟶ (S01 : SSet.{w}) :=
    Subcomplex.lift (SSet.const SSet.coherentIso.x₀) le_sup_left
  let in1 : (Δ[0] : SSet.{w}) ⟶ (S01 : SSet.{w}) :=
    Subcomplex.lift (SSet.const SSet.coherentIso.x₁) le_sup_right
  have hin0_ι : in0 ≫ S01.ι = SSet.const SSet.coherentIso.x₀ := Subcomplex.lift_ι _ _
  have hin1_ι : in1 ≫ S01.ι = SSet.const SSet.coherentIso.x₁ := Subcomplex.lift_ι _ _
  let e01 : (ihom (S01 : SSet.{w})).obj X ≅ X ⊗ X := by
    let hom01 : (ihom (S01 : SSet.{w})).obj X ⟶ X ⊗ X :=
      lift (evalAtVertex (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) X)
        (evalAtVertex (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) X)
    let pt0 (d : SimplexCategoryᵒᵖ) : J.obj d :=
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    let pt1 (d : SimplexCategoryᵒᵖ) : J.obj d :=
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    have hpt0_map {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂) : J.map φ (pt0 d₁) = pt0 d₂ := by
      have hnat := ConcreteCategory.congr_hom
        ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).naturality φ)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
      have h1 : J.map φ (pt0 d₁) =
          (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app d₂
            ((Δ[0] : SSet.{w}).map φ (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))) := by
        simpa only [ConcreteCategory.comp_apply, pt0] using hnat.symm
      rw [h1]
      congr 1
    have hpt1_map {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂) : J.map φ (pt1 d₁) = pt1 d₂ := by
      have hnat := ConcreteCategory.congr_hom
        ((SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J).naturality φ)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
      have h1 : J.map φ (pt1 d₁) =
          (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J).app d₂
            ((Δ[0] : SSet.{w}).map φ (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))) := by
        simpa only [ConcreteCategory.comp_apply, pt1] using hnat.symm
      rw [h1]
      congr 1
    have hmem (d : SimplexCategoryᵒᵖ) (s : (S01 : SSet.{w}).obj d) :
        s.val = pt0 d ∨ s.val = pt1 d := by
      rcases s.property with ⟨u, hu⟩ | ⟨u, hu⟩
      · left; rw [← hu]; congr 1
        exact (stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _)
      · right; rw [← hu]; congr 1
        exact (stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _)
    have hdisj (d : SimplexCategoryᵒᵖ) : pt0 d ≠ pt1 d := by
      intro heq
      have h0 := congrArg (fun z ↦ J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op z) heq
      have hL : J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (pt0 d) = SSet.coherentIso.x₀ :=
        hpt0_map _
      have hR : J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (pt1 d) = SSet.coherentIso.x₁ :=
        hpt1_map _
      exact hneq (hL.symm.trans (h0.trans hR))
    classical
    let inv01 : X ⊗ X ⟶ (ihom (S01 : SSet.{w})).obj X :=
      curry
        { app := fun d ↦ TypeCat.ofHom fun p ↦
            if p.1.val = pt0 d then p.2.1 else p.2.2
          naturality := fun d₁ d₂ φ ↦ by
            apply ConcreteCategory.hom_ext; intro p
            obtain ⟨s, ⟨x₀, x₁⟩⟩ := p
            change (if (S01.toSSet.map φ s).val = pt0 d₂ then X.map φ x₀ else X.map φ x₁) =
              X.map φ (if s.val = pt0 d₁ then x₀ else x₁)
            rcases hmem d₁ s with hs | hs
            · have hs' : (S01.toSSet.map φ s).val = pt0 d₂ := by
                change J.map φ s.val = pt0 d₂; rw [hs, hpt0_map]
              simp only [hs, hs', ↓reduceIte]
            · have hs' : (S01.toSSet.map φ s).val = pt1 d₂ := by
                change J.map φ s.val = pt1 d₂; rw [hs, hpt1_map]
              have hne1 : s.val ≠ pt0 d₁ := hs.symm ▸ (hdisj d₁).symm
              have hne2 : (S01.toSSet.map φ s).val ≠ pt0 d₂ := hs'.symm ▸ (hdisj d₂).symm
              simp only [hne1, hne2, ↓reduceIte] }
    refine
      { hom := hom01
        inv := inv01
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_eq, whiskerLeft_id, Category.id_comp]
      ext d p
      obtain ⟨s, f⟩ := p
      change (if s.val = pt0 d then ((hom01.app d f).1) else ((hom01.app d f).2)) =
        ((ihom.ev (S01 : SSet.{w})).app X).app d (s, f)
      rcases hmem d s with hs | hs
      · simp only [hs, ↓reduceIte]
        have hs_eq : s = (SSet.const (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            (ihom (S01 : SSet.{w})).obj X ⟶ (S01 : SSet.{w})).app d f := by
          apply Subtype.ext
          rw [hs]
          have h1 := ConcreteCategory.congr_hom (congr_app hin0_ι (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0)
          have h2 : (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = SSet.coherentIso.x₀ := h1
          change pt0 d = J.map _ (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val
          rw [h2]; rfl
        have hcomp := ConcreteCategory.congr_hom (congr_app
          (comp_evalAtVertex (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((ihom (S01 : SSet.{w})).obj X))) d) f
        rw [Category.id_comp, uncurry_id_eq_ev] at hcomp
        change (evalAtVertex (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) X).app d f = _
        rw [hcomp, hs_eq]; rfl
      · have hne : s.val ≠ pt0 d := hs.symm ▸ (hdisj d).symm
        simp only [hne, ↓reduceIte]
        have hs_eq : s = (SSet.const (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            (ihom (S01 : SSet.{w})).obj X ⟶ (S01 : SSet.{w})).app d f := by
          apply Subtype.ext
          rw [hs]
          have h1 := ConcreteCategory.congr_hom (congr_app hin1_ι (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0)
          have h2 : (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = SSet.coherentIso.x₁ := h1
          change pt1 d = J.map _ (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val
          rw [h2]; rfl
        have hcomp := ConcreteCategory.congr_hom (congr_app
          (comp_evalAtVertex (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((ihom (S01 : SSet.{w})).obj X))) d) f
        rw [Category.id_comp, uncurry_id_eq_ev] at hcomp
        change (evalAtVertex (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) X).app d f = _
        rw [hcomp, hs_eq]; rfl
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, comp_evalAtVertex, uncurry_curry, Category.id_comp]
        ext d ⟨x₀, x₁⟩
        change (if ((SSet.const (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            X ⊗ X ⟶ (S01 : SSet.{w})).app d (x₀, x₁)).val = pt0 d then x₀ else x₁) = x₀
        have hval : ((SSet.const (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            X ⊗ X ⟶ (S01 : SSet.{w})).app d (x₀, x₁)).val = pt0 d := by
          have h1 : (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = SSet.coherentIso.x₀ :=
            ConcreteCategory.congr_hom (congr_app hin0_ι (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
          change J.map _ (in0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = pt0 d
          rw [h1]; rfl
        simp only [hval, ↓reduceIte]
      · rw [Category.assoc, lift_snd, comp_evalAtVertex, uncurry_curry, Category.id_comp]
        ext d ⟨x₀, x₁⟩
        change (if ((SSet.const (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            X ⊗ X ⟶ (S01 : SSet.{w})).app d (x₀, x₁)).val = pt0 d then x₀ else x₁) = x₁
        have hval : ((SSet.const (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            X ⊗ X ⟶ (S01 : SSet.{w})).app d (x₀, x₁)).val = pt1 d := by
          have h1 : (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = SSet.coherentIso.x₁ :=
            ConcreteCategory.congr_hom (congr_app hin1_ι (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
          change J.map _ (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = pt1 d
          rw [h1]; rfl
        have hne : ((SSet.const (in1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            X ⊗ X ⟶ (S01 : SSet.{w})).app d (x₀, x₁)).val ≠ pt0 d := hval.symm ▸ (hdisj d).symm
        simp only [hne, ↓reduceIte]
  have hfac : (pre S01.ι).app X ≫ e01.hom =
      lift (evalAtVertex SSet.coherentIso.x₀ X) (evalAtVertex SSet.coherentIso.x₁ X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, comp_evalAtVertex,
        ← Category.id_comp ((pre S01.ι).app X), uncurry_pre_app, uncurry_id_eq_ev,
        ← Category.id_comp (evalAtVertex SSet.coherentIso.x₀ X), comp_evalAtVertex,
        uncurry_id_eq_ev, ← Category.assoc]
      congr 1
    · rw [Category.assoc, lift_snd, lift_snd, comp_evalAtVertex,
        ← Category.id_comp ((pre S01.ι).app X), uncurry_pre_app, uncurry_id_eq_ev,
        ← Category.id_comp (evalAtVertex SSet.coherentIso.x₁ X), comp_evalAtVertex,
        uncurry_id_eq_ev, ← Category.assoc]
      congr 1
  have : IsIso e01.hom := Iso.isIso_hom e01
  rw [← hfac]
  exact categoricalFibrations.comp_mem _ _
    (categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_pre_of_mono S01.ι X))
    (categoricalFibrations.of_isIso e01.hom)

/-- For a tower of quasicategories `Y`, `towerCoherentEval Y` is a categorical fibration. -/
theorem categoricalFibrations_towerCoherentEval (Y : ℕᵒᵖ ⥤ SSet.{u + 1})
    [∀ n, (Y.obj (op n)).Quasicategory] :
    categoricalFibrations (towerCoherentEval Y) := by
  have : (towerProduct Y).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  exact categoricalFibrations_coherentEval

/-- When `Y` is a tower of ∞-topoi and `LTop`-morphisms, `towerDiagShift Y` is an `LTop`-morphism. -/
theorem isLTopMorphism_towerDiagShift (Y : ℕᵒᵖ ⥤ SSet.{u + 1})
    (hY : ∀ n, IsInfinityTopos.{u, u + 1} (Y.obj (op n)))
    (hf : ∀ n, IsLTopMorphism.{u} (Y.map (homOfLE (Nat.le_succ n)).op)) :
    IsLTopMorphism.{u} (towerDiagShift Y) := by
  have hP : IsInfinityTopos.{u, u + 1} (towerProduct Y) :=
    isInfinityTopos_pi_small (fun n ↦ hY n.down)
  let e : (towerProduct Y ⊗ towerProduct Y) ≅ ∏ᶜ (fun _ : ULift.{u} Bool ↦ towerProduct Y) :=
    { hom := Pi.lift fun b ↦ if b.down then fst _ _ else snd _ _
      inv := lift (Pi.π _ ⟨true⟩) (Pi.π _ ⟨false⟩)
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
      inv_hom_id := by
        apply Limits.Pi.hom_ext; intro ⟨b⟩
        cases b <;> simp }
  have hPP : IsInfinityTopos.{u, u + 1} (towerProduct Y ⊗ towerProduct Y) :=
    (isInfinityTopos_pi_small (fun _ : ULift.{u} Bool ↦ hP)).of_iso e
  have : (towerProduct Y).Quasicategory := hP.quasicategory
  have : (towerProduct Y ⊗ towerProduct Y).Quasicategory := hPP.quasicategory
  have : (∏ᶜ fun _ : ULift.{u} Bool ↦ towerProduct Y).Quasicategory :=
    quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  have hShift : IsLTopMorphism.{u} (towerShift Y) := by
    rw [isLTopMorphism_into_pi_iff_small (fun n : ULift.{u} ℕ ↦ hY n.down) (towerShift Y)]
    intro ⟨n⟩
    rw [towerShift, Pi.lift_comp_π]
    exact (isLTopMorphism_pi_proj_small (fun m : ULift.{u} ℕ ↦ hY m.down) ⟨n + 1⟩).comp (hf n)
  have hComp : IsLTopMorphism.{u} (towerDiagShift Y ≫ e.hom) := by
    rw [isLTopMorphism_into_pi_iff_small (fun _ : ULift.{u} Bool ↦ hP)]
    intro ⟨b⟩
    cases b
    · have hπ : (towerDiagShift Y ≫ e.hom) ≫ Pi.π _ ⟨false⟩ = towerShift Y := by
        simp [e, towerDiagShift]
      rw [hπ]; exact hShift
    · have hπ : (towerDiagShift Y ≫ e.hom) ≫ Pi.π _ ⟨true⟩ = 𝟙 (towerProduct Y) := by
        simp [e, towerDiagShift]
      rw [hπ]; exact isLTopMorphism_id _
  have : IsIso e.inv := Iso.isIso_inv e
  have hEq : towerDiagShift Y = (towerDiagShift Y ≫ e.hom) ≫ e.inv := by simp
  rw [hEq]
  exact hComp.comp (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.of_isIso e.inv))

/-- When `Y` is a tower of ∞-topoi, `towerCoherentEval Y` is an `LTop`-morphism. -/
theorem isLTopMorphism_towerCoherentEval (Y : ℕᵒᵖ ⥤ SSet.{u + 1})
    (hY : ∀ n, IsInfinityTopos.{u, u + 1} (Y.obj (op n))) :
    IsLTopMorphism.{u} (towerCoherentEval Y) := by
  have hP : IsInfinityTopos.{u, u + 1} (towerProduct Y) :=
    isInfinityTopos_pi_small (fun n ↦ hY n.down)
  have : FunctorToTypes.Small.{u} SSet.coherentIso.{u + 1} := small_coherentIso
  have hJP : IsInfinityTopos.{u, u + 1} ((ihom SSet.coherentIso.{u + 1}).obj (towerProduct Y)) :=
    isInfinityTopos_functorSimplicialSet_of_small hP
  have : (towerProduct Y).Quasicategory := hP.quasicategory
  have : ((ihom SSet.coherentIso.{u + 1}).obj (towerProduct Y)).Quasicategory := hJP.quasicategory
  have : (∏ᶜ fun _ : ULift.{u} Bool ↦ towerProduct Y).Quasicategory :=
    quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let e : (towerProduct Y ⊗ towerProduct Y) ≅ ∏ᶜ (fun _ : ULift.{u} Bool ↦ towerProduct Y) :=
    { hom := Pi.lift fun b ↦ if b.down then fst _ _ else snd _ _
      inv := lift (Pi.π _ ⟨true⟩) (Pi.π _ ⟨false⟩)
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
      inv_hom_id := by
        apply Limits.Pi.hom_ext; intro ⟨b⟩
        cases b <;> simp }
  have : (towerProduct Y ⊗ towerProduct Y).Quasicategory := quasicategory_of_iso e
  have hComp : IsLTopMorphism.{u} (towerCoherentEval Y ≫ e.hom) := by
    rw [isLTopMorphism_into_pi_iff_small (fun _ : ULift.{u} Bool ↦ hP)]
    intro ⟨b⟩
    cases b
    · have hπ : (towerCoherentEval Y ≫ e.hom) ≫ Pi.π _ ⟨false⟩ =
          evalAtVertex SSet.coherentIso.x₁ (towerProduct Y) := by
        simp [e, towerCoherentEval]
      rw [hπ]; exact isLTopMorphism_evalAtVertex hP SSet.coherentIso.x₁
    · have hπ : (towerCoherentEval Y ≫ e.hom) ≫ Pi.π _ ⟨true⟩ =
          evalAtVertex SSet.coherentIso.x₀ (towerProduct Y) := by
        simp [e, towerCoherentEval]
      rw [hπ]; exact isLTopMorphism_evalAtVertex hP SSet.coherentIso.x₀
  have : IsIso e.inv := Iso.isIso_inv e
  have hEq : towerCoherentEval Y = (towerCoherentEval Y ≫ e.hom) ≫ e.inv := by simp
  rw [hEq]
  exact hComp.comp (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.of_isIso e.inv))

/-- The subcomplex `A = ({x₀} × J) ∪ (J × {x₀}) ∪ ({x₁} × J) ⊆ J × J` includes
into `J × J` by a Joyal trivial cofibration. -/
private theorem categoricalEquivalences_coherentSquareCup :
    let J := SSet.coherentIso.{w}
    let A : (J ⊗ J).Subcomplex :=
      Subcomplex.range (lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ⊔
      Subcomplex.range (lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ⊔
      Subcomplex.range (lift (SSet.const SSet.coherentIso.x₁) (𝟙 J))
    categoricalEquivalences A.ι := by
  intro J A
  let s0 : J ⟶ J ⊗ J := lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)
  let t0 : J ⟶ J ⊗ J := lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)
  let s1 : J ⟶ J ⊗ J := lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)
  let R_s0 := Subcomplex.range s0
  let R_t0 := Subcomplex.range t0
  let R_s1 := Subcomplex.range s1
  let B := R_s0 ⊔ R_t0
  have hneq : SSet.coherentIso.x₀.{w} ≠ SSet.coherentIso.x₁.{w} := by
    intro h
    exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)
  have hpt_eq (v : J _⦋0⦌) : categoricalEquivalences (SSet.const v : (Δ[0] : SSet.{w}) ⟶ J) := by
    apply categoricalEquivalences.of_postcomp _ (terminal.from J)
      (categoricalEquivalence_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from)
    have : IsIso ((SSet.const v : (Δ[0] : SSet.{w}) ⟶ J) ≫ terminal.from J) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact categoricalEquivalences.of_isIso _
  have hs0_eq : categoricalEquivalences s0 := by
    have h2 : lift (𝟙 J) (SSet.const SSet.coherentIso.x₀) ≫ (β_ J J).hom = s0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s0, J]
    rw [← h2]
    exact categoricalEquivalences.comp_mem _ _
      (SSet.coherentIso.categoricalEquivalence_cylinder_endpoint J SSet.coherentIso.x₀)
      (categoricalEquivalences.of_isIso _)
  have hMono_s0 : Mono s0 := mono_of_mono_fac (show s0 ≫ snd J J = 𝟙 J by simp [s0, J])
  have hMono_t0 : Mono t0 := mono_of_mono_fac (show t0 ≫ fst J J = 𝟙 J by simp [t0, J])
  have hMono_s1 : Mono s1 := mono_of_mono_fac (show s1 ≫ snd J J = 𝟙 J by simp [s1, J])
  have hMono_pt (v : J _⦋0⦌) : Mono (SSet.const v : (Δ[0] : SSet.{w}) ⟶ J) :=
    mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext _ _ : _ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _)
  -- Pushout 1: `R_s0 ⊔ R_t0 = B` with `R_s0 ⊓ R_t0 = range ((const x₀) ≫ s0)`.
  let f1 : (Δ[0] : SSet.{w}) ⟶ J := SSet.const SSet.coherentIso.x₀
  have hComm1 : CommSq f1 f1 s0 t0 := ⟨by
    apply CartesianMonoidalCategory.hom_ext <;> simp [f1, s0, t0, SSet.comp_const]⟩
  have hI1 : R_s0 ⊓ R_t0 = Subcomplex.range (f1 ≫ s0) := by
    ext d p
    obtain ⟨a, b⟩ := p
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0), ?_⟩
      have ha : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) = a :=
        (congrArg Prod.fst hu)
      have hb : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) = b :=
        (congrArg Prod.snd hv)
      exact Prod.ext ha hb
    · rintro ⟨u, hu⟩
      have ha : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app d u = a :=
        congrArg Prod.fst hu
      have hb : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app d u = b :=
        congrArg Prod.snd hu
      refine ⟨⟨b, Prod.ext ?_ rfl⟩, ⟨a, Prod.ext rfl ?_⟩⟩
      · exact ha
      · exact hb
  have hMono_f1s0 : Mono (f1 ≫ s0) := mono_comp _ _
  have hPO1 : IsPushout f1 f1 (B.lift s0 le_sup_left) (B.lift t0 le_sup_right) :=
    SSet.Subcomplex.isPushout_of_range_sup_inf hComm1 rfl hI1
  have hEq1 : categoricalEquivalences (B.lift s0 le_sup_left) :=
    categoricalEquivalences_of_isPushout_of_mono hPO1.flip (hpt_eq SSet.coherentIso.x₀)
  -- Pushout 2: `B ⊔ R_s1 = A` with `B ⊓ R_s1 = range (const (x₁, x₀))`.
  let f2_raw : (Δ[0] : SSet.{w}) ⟶ J ⊗ J :=
    (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J) ≫ t0
  have hf2_le : Subcomplex.range f2_raw ≤ B := by
    intro d x ⟨u, hu⟩
    exact Or.inr ⟨(SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J).app d u, hu⟩
  let f2 : (Δ[0] : SSet.{w}) ⟶ (B : SSet.{w}) := Subcomplex.lift f2_raw hf2_le
  have hComm2 : CommSq f2 f1 B.ι s1 := ⟨by
    rw [Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext <;> simp [f2_raw, f1, t0, s1, SSet.comp_const]⟩
  have hBι : Subcomplex.range B.ι = B := by
    ext d x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hI2 : Subcomplex.range B.ι ⊓ R_s1 = Subcomplex.range (f2 ≫ B.ι) := by
    rw [hBι, Subcomplex.lift_ι]
    ext ⟨d⟩ p
    obtain ⟨a, b⟩ := p
    constructor
    · rintro ⟨⟨u, hu⟩ | ⟨u, hu⟩, ⟨v, hv⟩⟩
      · exfalso
        have h1 : (SSet.const SSet.coherentIso.x₀ : J ⟶ J).app (op d) u =
            (SSet.const SSet.coherentIso.x₁ : J ⟶ J).app (op d) v :=
          (congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm
        have h0 := congrArg (fun z ↦ J.map (SimplexCategory.const ⦋0⦌ d 0).op z) h1
        have hL : J.map (SimplexCategory.const ⦋0⦌ d 0).op
            ((SSet.const SSet.coherentIso.x₀ : J ⟶ J).app (op d) u) = SSet.coherentIso.x₀ :=
          (ConcreteCategory.congr_hom ((SSet.const SSet.coherentIso.x₀ : J ⟶ J).naturality
            (SimplexCategory.const ⦋0⦌ d 0).op) u).symm
        have hR : J.map (SimplexCategory.const ⦋0⦌ d 0).op
            ((SSet.const SSet.coherentIso.x₁ : J ⟶ J).app (op d) v) = SSet.coherentIso.x₁ :=
          (ConcreteCategory.congr_hom ((SSet.const SSet.coherentIso.x₁ : J ⟶ J).naturality
            (SimplexCategory.const ⦋0⦌ d 0).op) v).symm
        exact hneq (hL.symm.trans (h0.trans hR))
      · refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0), ?_⟩
        have ha : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J).app (op d)
            (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0)) = a :=
          congrArg Prod.fst hv
        have hb : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app (op d)
            (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0)) = b :=
          congrArg Prod.snd hu
        exact Prod.ext ha hb
    · rintro ⟨u, hu⟩
      have ha : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{w}) ⟶ J).app (op d) u = a :=
        congrArg Prod.fst hu
      have hb : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{w}) ⟶ J).app (op d) u = b :=
        congrArg Prod.snd hu
      refine ⟨Or.inr ⟨a, Prod.ext rfl ?_⟩, ⟨b, Prod.ext ?_ rfl⟩⟩
      · exact hb
      · exact ha
  have hMono_f2B : Mono (f2 ≫ B.ι) := by
    rw [Subcomplex.lift_ι]
    exact mono_comp _ _
  have hMono_f2 : Mono f2 := mono_of_mono_fac (rfl : f2 ≫ B.ι = f2 ≫ B.ι)
  have hSup2 : Subcomplex.range B.ι ⊔ R_s1 = A := by rw [hBι]
  have hPO2 : IsPushout f2 f1 (A.lift B.ι (hSup2 ▸ le_sup_left)) (A.lift s1 (hSup2 ▸ le_sup_right)) :=
    SSet.Subcomplex.isPushout_of_range_sup_inf hComm2 hSup2 hI2
  have hEq2 : categoricalEquivalences (A.lift B.ι (hSup2 ▸ le_sup_left)) :=
    categoricalEquivalences_of_isPushout_of_mono hPO2.flip (hpt_eq SSet.coherentIso.x₀)
  -- Conclude by 2-out-of-3 on `(B.lift s0 _) ≫ (A.lift B.ι _) ≫ A.ι = s0`.
  have hComp : (B.lift s0 le_sup_left ≫ A.lift B.ι (hSup2 ▸ le_sup_left)) ≫ A.ι = s0 := by
    rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  exact categoricalEquivalences.of_precomp _ A.ι
    (categoricalEquivalences.comp_mem _ _ hEq1 hEq2) (hComp.symm ▸ hs0_eq)

/-- Helper for extending a compatible pair of maps on `(L ⊗ B) ∪ (E ⊗ A)` along a
Joyal trivial cofibration `j : A ⟶ B` and a monomorphism `u : L ⟶ E` into a
categorical fibration `f : X ⟶ Y`. -/
private theorem exists_relative_lift_of_trivialCofibration {L E A B X Y : SSet.{w}}
    {u : L ⟶ E} [Mono u] {j : A ⟶ B} [Mono j] (hj : categoricalEquivalences j)
    {f : X ⟶ Y} (hf : categoricalFibrations f)
    (gL : L ⊗ B ⟶ X) (gA : E ⊗ A ⟶ X) (hAgree : (L ◁ j) ≫ gL = (u ▷ A) ≫ gA)
    (base : E ⊗ B ⟶ Y) (hBaseL : (u ▷ B) ≫ base = gL ≫ f) (hBaseA : (E ◁ j) ≫ base = gA ≫ f) :
    ∃ h : E ⊗ B ⟶ X, h ≫ f = base ∧ (u ▷ B) ≫ h = gL ∧ (E ◁ j) ≫ h = gA := by
  let := joyalModelCategory.{w}
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{w}) u j
  have hP_tc : HomotopicalAlgebra.trivialCofibrations SSet.{w} P.ι :=
    (MarkedSSet.joyal_cartesian_pushoutProduct P
      ((HomotopicalAlgebra.cofibration_iff u).2 (by rw [joyalModelCategory_classes.{w}.1]; exact inferInstance))
      ((HomotopicalAlgebra.cofibration_iff j).2 (by rw [joyalModelCategory_classes.{w}.1]; exact inferInstance))).2
      (Or.inr ((HomotopicalAlgebra.weakEquivalence_iff j).2 (by rw [joyalModelCategory_classes.{w}.2.1]; exact hj)))
  let top : P.pt ⟶ X := P.isPushout.desc gA gL hAgree.symm
  have hSq : CommSq top P.ι f base := ⟨by
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc]; exact hBaseA.symm
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc]; exact hBaseL.symm⟩
  have hf_fib : (HomotopicalAlgebra.trivialCofibrations SSet.{w}).rlp f := by
    rw [HomotopicalAlgebra.trivialCofibrations_rlp, joyalModelCategory_classes.{w}.2.2]; exact hf
  obtain ⟨l⟩ := ((hf_fib P.ι hP_tc).sq_hasLift hSq).exists_lift
  refine ⟨l.l, l.fac_right, ?_, ?_⟩
  · calc (u ▷ B) ≫ l.l = P.inr ≫ P.ι ≫ l.l := by rw [P.inr_ι_assoc]; rfl
      _ = P.inr ≫ top := by rw [l.fac_left]
      _ = gL := P.isPushout.inr_desc _ _ _
  · calc (E ◁ j) ≫ l.l = P.inl ≫ P.ι ≫ l.l := by rw [P.inl_ι_assoc]; rfl
      _ = P.inl ≫ top := by rw [l.fac_left]
      _ = gA := P.isPushout.inl_desc _ _ _

/-- **Joyal tower homotopy equalizer theorem.** For a tower `Y : ℕᵒᵖ ⥤ SSet.{u + 1}`
of quasicategories whose transition maps `Y_{n + 1} ⟶ Y_n` are categorical fibrations,
the canonical map `limit Y ⟶ towerHomotopyEqualizer Y` is a categorical equivalence. -/
theorem exists_categoricalEquivalence_towerLimit_homotopyEqualizer
    (Y : ℕᵒᵖ ⥤ SSet.{u + 1}) [∀ n, (Y.obj (op n)).Quasicategory]
    (hf : ∀ n, categoricalFibrations (Y.map (homOfLE (Nat.le_succ n)).op)) :
    categoricalEquivalences (towerToHomotopyEqualizer Y) := by
  let J := SSet.coherentIso.{u + 1}
  let L := limit Y
  let P := towerProduct Y
  let E := towerHomotopyEqualizer Y
  let u : L ⟶ E := towerToHomotopyEqualizer Y
  let f (n : ℕ) : Y.obj (op (n + 1)) ⟶ Y.obj (op n) := Y.map (homOfLE (Nat.le_succ n)).op
  let x (n : ℕ) : E ⟶ Y.obj (op n) :=
    pullback.fst (towerDiagShift Y) (towerCoherentEval Y) ≫
      Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩
  let e (n : ℕ) : E ⊗ J ⟶ Y.obj (op n) :=
    (β_ E J).hom ≫ uncurry (pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
      (ihom J).map (Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩))
  have hMono_u : Mono u := by
    have hfst : u ≫ pullback.fst (towerDiagShift Y) (towerCoherentEval Y) =
        Pi.lift fun n : ULift.{u} ℕ ↦ limit.π Y (op n.down) := pullback.lift_fst _ _ _
    have : Mono (Pi.lift fun n : ULift.{u} ℕ ↦ limit.π Y (op n.down)) := by
      constructor
      intro Z a b hab
      apply limit.hom_ext; intro ⟨n⟩
      have hπ := congrArg (· ≫ Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩) hab
      simpa only [Category.assoc, Pi.lift_comp_π] using hπ
    exact mono_of_mono_fac hfst
  have hu_x (n : ℕ) : u ≫ x n = limit.π Y (op n) := by
    simp [u, x, towerToHomotopyEqualizer]
  have he_0 (n : ℕ) : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ e n = x n := by
    have h1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ (β_ E J).hom =
        lift (SSet.const SSet.coherentIso.x₀) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [J]
    rw [show e n = (β_ E J).hom ≫ _ from rfl, ← Category.assoc, h1, ← comp_evalAtVertex,
      Category.assoc, ihom_map_comp_evalAtVertex]
    calc pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            evalAtVertex SSet.coherentIso.x₀ (towerProduct Y) ≫
              Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩
        = pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerCoherentEval Y ≫ fst (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [towerCoherentEval, lift_fst_assoc]
      _ = pullback.fst (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerDiagShift Y ≫ fst (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [← pullback.condition_assoc]
      _ = x n := by
            dsimp only [x]
            rw [show towerDiagShift Y ≫ fst (towerProduct Y) (towerProduct Y) ≫
                Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ =
              Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ from
              (lift_fst_assoc (𝟙 (towerProduct Y)) (towerShift Y) _).trans (Category.id_comp _)]
  have he_1 (n : ℕ) : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ e n = x (n + 1) ≫ f n := by
    have h1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ (β_ E J).hom =
        lift (SSet.const SSet.coherentIso.x₁) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [J]
    rw [show e n = (β_ E J).hom ≫ _ from rfl, ← Category.assoc, h1, ← comp_evalAtVertex,
      Category.assoc, ihom_map_comp_evalAtVertex]
    calc pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            evalAtVertex SSet.coherentIso.x₁ (towerProduct Y) ≫
              Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩
        = pullback.snd (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerCoherentEval Y ≫ snd (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [towerCoherentEval, lift_snd_assoc]
      _ = pullback.fst (towerDiagShift Y) (towerCoherentEval Y) ≫
            towerDiagShift Y ≫ snd (towerProduct Y) (towerProduct Y) ≫
              Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩ := by
            rw [← pullback.condition_assoc]
      _ = x (n + 1) ≫ f n := by
            dsimp only [x, f]; rw [Category.assoc]; congr 1
            simp only [towerDiagShift, lift_snd_assoc, towerShift, Pi.lift_comp_π]
  have hu_e (n : ℕ) : (u ▷ J) ≫ e n = fst L J ≫ limit.π Y (op n) := by
    have hswap : (u ▷ J) ≫ (β_ E J).hom = (β_ L J).hom ≫ (J ◁ u) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [show e n = (β_ E J).hom ≫ _ from rfl, ← Category.assoc, hswap, Category.assoc,
      ← uncurry_natural_left, ← Category.assoc]
    have hsnd : u ≫ pullback.snd (towerDiagShift Y) (towerCoherentEval Y) =
        (Pi.lift fun m : ULift.{u} ℕ ↦ limit.π Y (op m.down)) ≫ curry (snd J P) :=
      pullback.lift_snd _ _ _
    rw [hsnd, Category.assoc, uncurry_natural_left, uncurry_natural_right, uncurry_curry]
    dsimp only [J, P]
    rw [whiskerLeft_snd_assoc, braiding_hom_snd_assoc, Pi.lift_comp_π]
  -- Define the inductive step structure cleanly:
  let StepData (n : ℕ) :=
    { k : E ⊗ J ⟶ Y.obj (op n) //
      lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ k = x n ∧
      (u ▷ J) ≫ k = fst L J ≫ limit.π Y (op n) }
  let A : (J ⊗ J).Subcomplex :=
    Subcomplex.range (lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ⊔
    Subcomplex.range (lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ⊔
    Subcomplex.range (lift (SSet.const SSet.coherentIso.x₁) (𝟙 J))
  have hA_eq : categoricalEquivalences A.ι := categoricalEquivalences_coherentSquareCup
  have hneq : SSet.coherentIso.x₀.{u + 1} ≠ SSet.coherentIso.x₁.{u + 1} := by
    intro h
    exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)
  -- For any `StepData n`, construct `G : E ⊗ (J ⊗ J) ⟶ Y.obj (op n)` and `StepData (n + 1)`.
  have hBuild : ∀ n (d : StepData n),
      ∃ G : E ⊗ (J ⊗ J) ⟶ Y.obj (op n),
        (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ≫ G =
          fst E J ≫ (lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ d.val) ∧
        (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ≫ G = d.val ∧
        (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) ≫ G = e n ∧
        (u ▷ (J ⊗ J)) ≫ G = fst L (J ⊗ J) ≫ limit.π Y (op n) ∧
        ∃ d' : StepData (n + 1),
          d'.val ≫ f n = (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) ≫ G := by
    intro n ⟨kn, hkn1, hknL⟩
    let rn : E ⟶ Y.obj (op n) := lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ kn
    have hurn : u ≫ rn = limit.π Y (op n) := by
      have h1 : u ≫ lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) =
          lift (𝟙 L) (SSet.const SSet.coherentIso.x₀) ≫ (u ▷ J) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
      rw [show rn = _ from rfl, ← Category.assoc, h1, Category.assoc, hknL, lift_fst_assoc,
        Category.id_comp]
    -- Build the map `gA : E ⊗ A ⟶ Y.obj (op n)` by gluing the three faces on `A`.
    let in_s0 : J ⟶ (A : SSet.{u + 1}) :=
      Subcomplex.lift (lift (SSet.const SSet.coherentIso.x₀) (𝟙 J))
        (le_sup_left.trans le_sup_left)
    let in_t0 : J ⟶ (A : SSet.{u + 1}) :=
      Subcomplex.lift (lift (𝟙 J) (SSet.const SSet.coherentIso.x₀))
        (le_sup_right.trans le_sup_left)
    let in_s1 : J ⟶ (A : SSet.{u + 1}) :=
      Subcomplex.lift (lift (SSet.const SSet.coherentIso.x₁) (𝟙 J))
        le_sup_right
    classical
    let c0 (d : SimplexCategoryᵒᵖ) : J.obj d :=
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ J).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    let c1 (d : SimplexCategoryᵒᵖ) : J.obj d :=
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ J).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    have hc0_map {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂) : J.map φ (c0 d₁) = c0 d₂ := by
      have hnat := ConcreteCategory.congr_hom
        ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ J).naturality φ)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
      have h1 : J.map φ (c0 d₁) =
          (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ J).app d₂
            ((Δ[0] : SSet.{u + 1}).map φ (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))) := by
        simpa only [ConcreteCategory.comp_apply, c0] using hnat.symm
      rw [h1]; congr 1
    have hc1_map {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂) : J.map φ (c1 d₁) = c1 d₂ := by
      have hnat := ConcreteCategory.congr_hom
        ((SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ J).naturality φ)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
      have h1 : J.map φ (c1 d₁) =
          (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ J).app d₂
            ((Δ[0] : SSet.{u + 1}).map φ (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))) := by
        simpa only [ConcreteCategory.comp_apply, c1] using hnat.symm
      rw [h1]; congr 1
    have hmemA (d : SimplexCategoryᵒᵖ) (q : (A : SSet.{u + 1}).obj d) :
        q.val.1 = c0 d ∨ q.val.2 = c0 d ∨ q.val.1 = c1 d := by
      rcases q.property with (⟨t, ht⟩ | ⟨s, hs⟩) | ⟨t, ht⟩
      · left; exact (congrArg Prod.fst ht).symm
      · right; left; exact (congrArg Prod.snd hs).symm
      · right; right; exact (congrArg Prod.fst ht).symm
    have hdisjJ (d : SimplexCategoryᵒᵖ) : c0 d ≠ c1 d := by
      intro heq
      have h0 := congrArg (fun z ↦ J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op z) heq
      have hL : J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (c0 d) = SSet.coherentIso.x₀ :=
        hc0_map _
      have hR : J.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (c1 d) = SSet.coherentIso.x₁ :=
        hc1_map _
      exact hneq (hL.symm.trans (h0.trans hR))
    have hkn_c0 (d : SimplexCategoryᵒᵖ) (z : E.obj d) :
        kn.app d ((z, c0 d) : (E ⊗ J).obj d) = rn.app d z := by
      have := ConcreteCategory.congr_hom (congr_app (rfl : rn = _) d) z
      exact this.symm
    have hkn_c1 (d : SimplexCategoryᵒᵖ) (z : E.obj d) :
        kn.app d ((z, c1 d) : (E ⊗ J).obj d) = (x n).app d z :=
      ConcreteCategory.congr_hom (congr_app hkn1 d) z
    have he_c0 (d : SimplexCategoryᵒᵖ) (z : E.obj d) :
        (e n).app d ((z, c0 d) : (E ⊗ J).obj d) = (x n).app d z :=
      ConcreteCategory.congr_hom (congr_app (he_0 n) d) z
    let gA : E ⊗ (A : SSet.{u + 1}) ⟶ Y.obj (op n) :=
      { app := fun d ↦ TypeCat.ofHom fun p ↦
          if p.2.val.1 = c0 d then rn.app d p.1
          else if p.2.val.2 = c0 d then kn.app d ((p.1, p.2.val.1) : (E ⊗ J).obj d)
          else (e n).app d ((p.1, p.2.val.2) : (E ⊗ J).obj d)
        naturality := fun d₁ d₂ φ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          obtain ⟨z, q⟩ := p
          have hval (z' : E.obj d₁) (q' : (A : SSet.{u + 1}).obj d₁) :
              (if (A.toSSet.map φ q').val.1 = c0 d₂ then rn.app d₂ (E.map φ z')
               else if (A.toSSet.map φ q').val.2 = c0 d₂ then
                 kn.app d₂ ((E.map φ z', (A.toSSet.map φ q').val.1) : (E ⊗ J).obj d₂)
               else (e n).app d₂ ((E.map φ z', (A.toSSet.map φ q').val.2) : (E ⊗ J).obj d₂)) =
              (Y.obj (op n)).map φ
                (if q'.val.1 = c0 d₁ then rn.app d₁ z'
                 else if q'.val.2 = c0 d₁ then kn.app d₁ ((z', q'.val.1) : (E ⊗ J).obj d₁)
                 else (e n).app d₁ ((z', q'.val.2) : (E ⊗ J).obj d₁)) := by
            rcases hmemA d₁ q' with h1 | h2 | h3
            · have h1' : (A.toSSet.map φ q').val.1 = c0 d₂ := by
                change J.map φ q'.val.1 = c0 d₂; rw [h1, hc0_map]
              simp only [h1, h1', ↓reduceIte]
              simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (rn.naturality φ) z'
            · have h2' : (A.toSSet.map φ q').val.2 = c0 d₂ := by
                change J.map φ q'.val.2 = c0 d₂; rw [h2, hc0_map]
              by_cases h1 : q'.val.1 = c0 d₁
              · have h1' : (A.toSSet.map φ q').val.1 = c0 d₂ := by
                  change J.map φ q'.val.1 = c0 d₂; rw [h1, hc0_map]
                simp only [h1, h1', ↓reduceIte]
                simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (rn.naturality φ) z'
              · by_cases h1' : (A.toSSet.map φ q').val.1 = c0 d₂
                · simp only [h1, h2, h1', ↓reduceIte]
                  rw [← hkn_c0 d₂ (E.map φ z'), ← h1']
                  exact ConcreteCategory.congr_hom (kn.naturality φ) ((z', q'.val.1) : (E ⊗ J).obj d₁)
                · simp only [h1, h2, h1', h2', ↓reduceIte]
                  exact ConcreteCategory.congr_hom (kn.naturality φ) ((z', q'.val.1) : (E ⊗ J).obj d₁)
            · have h3' : (A.toSSet.map φ q').val.1 = c1 d₂ := by
                change J.map φ q'.val.1 = c1 d₂; rw [h3, hc1_map]
              have hn1 : q'.val.1 ≠ c0 d₁ := h3.symm ▸ (hdisjJ d₁).symm
              have hn1' : (A.toSSet.map φ q').val.1 ≠ c0 d₂ := h3'.symm ▸ (hdisjJ d₂).symm
              by_cases h2 : q'.val.2 = c0 d₁
              · have h2' : (A.toSSet.map φ q').val.2 = c0 d₂ := by
                  change J.map φ q'.val.2 = c0 d₂; rw [h2, hc0_map]
                simp only [hn1, hn1', h2, h2', ↓reduceIte]
                exact ConcreteCategory.congr_hom (kn.naturality φ) ((z', q'.val.1) : (E ⊗ J).obj d₁)
              · by_cases h2' : (A.toSSet.map φ q').val.2 = c0 d₂
                · simp only [hn1, hn1', h2, h2', ↓reduceIte]
                  rw [h3', hkn_c1, ← he_c0, ← h2']
                  exact ConcreteCategory.congr_hom ((e n).naturality φ) ((z', q'.val.2) : (E ⊗ J).obj d₁)
                · simp only [hn1, hn1', h2, h2', ↓reduceIte]
                  exact ConcreteCategory.congr_hom ((e n).naturality φ) ((z', q'.val.2) : (E ⊗ J).obj d₁)
          exact hval z q }
    have hgA_s0 : (E ◁ in_s0) ≫ gA = fst E J ≫ rn := by
      ext d ⟨z, t⟩
      change (if c0 d = c0 d then rn.app d z else _) = rn.app d z
      simp only [↓reduceIte]
    have hgA_t0 : (E ◁ in_t0) ≫ gA = kn := by
      ext d ⟨z, s⟩
      change (if s = c0 d then rn.app d z else if c0 d = c0 d then kn.app d ((z, s) : (E ⊗ J).obj d) else _) =
        kn.app d ((z, s) : (E ⊗ J).obj d)
      by_cases hs : s = c0 d
      · simp only [hs, ↓reduceIte, hkn_c0]
      · simp only [hs, ↓reduceIte]
    have hgA_s1 : (E ◁ in_s1) ≫ gA = e n := by
      ext d ⟨z, t⟩
      change (if c1 d = c0 d then rn.app d z
        else if t = c0 d then kn.app d ((z, c1 d) : (E ⊗ J).obj d)
        else (e n).app d ((z, t) : (E ⊗ J).obj d)) = (e n).app d ((z, t) : (E ⊗ J).obj d)
      have hne : c1 d ≠ c0 d := (hdisjJ d).symm
      by_cases ht : t = c0 d
      · simp only [hne, ht, ↓reduceIte]
        rw [hkn_c1, he_c0]
      · simp only [hne, ht, ↓reduceIte]
    have hAgree1 : (L ◁ A.ι) ≫ (fst L (J ⊗ J) ≫ limit.π Y (op n)) = (u ▷ (A : SSet.{u + 1})) ≫ gA := by
      ext d ⟨l, q⟩
      change (limit.π Y (op n)).app d l =
        if q.val.1 = c0 d then rn.app d (u.app d l)
        else if q.val.2 = c0 d then kn.app d ((u.app d l, q.val.1) : (E ⊗ J).obj d)
        else (e n).app d ((u.app d l, q.val.2) : (E ⊗ J).obj d)
      have h1 : rn.app d (u.app d l) = (limit.π Y (op n)).app d l :=
        ConcreteCategory.congr_hom (congr_app hurn d) l
      have h2 (s : J.obj d) : kn.app d ((u.app d l, s) : (E ⊗ J).obj d) = (limit.π Y (op n)).app d l :=
        ConcreteCategory.congr_hom (congr_app hknL d) ((l, s) : (L ⊗ J).obj d)
      have h3 (t : J.obj d) : (e n).app d ((u.app d l, t) : (E ⊗ J).obj d) = (limit.π Y (op n)).app d l :=
        ConcreteCategory.congr_hom (congr_app (hu_e n) d) ((l, t) : (L ⊗ J).obj d)
      split_ifs
      · exact h1.symm
      · exact (h2 _).symm
      · exact (h3 _).symm
    have hTermFib : categoricalFibrations (terminal.from (Y.obj (op n))) := by
      let := joyalModelCategory.{u + 1}
      rw [← joyalModelCategory_classes.{u + 1}.2.2]
      exact (joyalModelCategory_isFibrant_iff (Y.obj (op n))).2 inferInstance |>.mem
    obtain ⟨Gn, _, hGnL, hGnA⟩ := exists_relative_lift_of_trivialCofibration (u := u) (j := A.ι) hA_eq
      hTermFib (fst L (J ⊗ J) ≫ limit.π Y (op n)) gA hAgree1 (terminal.from (E ⊗ (J ⊗ J)))
      (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    have hGn_s0 : (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ≫ Gn = fst E J ≫ rn := by
      have hfac : lift (SSet.const SSet.coherentIso.x₀) (𝟙 J) = in_s0 ≫ A.ι := (Subcomplex.lift_ι _ _).symm
      rw [hfac, whiskerLeft_comp, Category.assoc, hGnA, hgA_s0]
    have hGn_t0 : (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ≫ Gn = kn := by
      have hfac : lift (𝟙 J) (SSet.const SSet.coherentIso.x₀) = in_t0 ≫ A.ι := (Subcomplex.lift_ι _ _).symm
      rw [hfac, whiskerLeft_comp, Category.assoc, hGnA, hgA_t0]
    have hGn_s1 : (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) ≫ Gn = e n := by
      have hfac : lift (SSet.const SSet.coherentIso.x₁) (𝟙 J) = in_s1 ≫ A.ι := (Subcomplex.lift_ι _ _).symm
      rw [hfac, whiskerLeft_comp, Category.assoc, hGnA, hgA_s1]
    -- Step 2: Lift `Gn|_{t = x₁}` along `f n : Y_{n + 1} ⟶ Y_n` relative to `u □ ({x₁} ↪ J)`.
    let j1 : (Δ[0] : SSet.{u + 1}) ⟶ J := SSet.const SSet.coherentIso.x₁
    have hj1_mono : Mono j1 :=
      mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext _ _ : _ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _)
    have hj1_eq : categoricalEquivalences j1 := by
      apply categoricalEquivalences.of_postcomp _ (terminal.from J)
        (categoricalEquivalence_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from)
      have : IsIso (j1 ≫ terminal.from J) :=
        isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
      exact categoricalEquivalences.of_isIso _
    let base2 : E ⊗ J ⟶ Y.obj (op n) := (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) ≫ Gn
    have hAgree2 : (L ◁ j1) ≫ (fst L J ≫ limit.π Y (op (n + 1))) =
        (u ▷ (Δ[0] : SSet.{u + 1})) ≫ (fst E (Δ[0] : SSet.{u + 1}) ≫ x (n + 1)) := by
      rw [whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hu_x (n + 1)]
    have hBaseL2 : (u ▷ J) ≫ base2 = (fst L J ≫ limit.π Y (op (n + 1))) ≫ f n := by
      dsimp only [base2]
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, hGnL, whiskerLeft_fst_assoc,
        Category.assoc]
      exact congrArg (fst L J ≫ ·) (limit.w Y (homOfLE (Nat.le_succ n)).op).symm
    have hBaseA2 : (E ◁ j1) ≫ base2 = (fst E (Δ[0] : SSet.{u + 1}) ≫ x (n + 1)) ≫ f n := by
      dsimp only [base2]
      have hcomm : j1 ≫ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁) =
          (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ J) ≫
            lift (SSet.const SSet.coherentIso.x₁) (𝟙 J) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [j1, J, SSet.comp_const]
      rw [← Category.assoc, ← whiskerLeft_comp, hcomm, whiskerLeft_comp, Category.assoc, hGn_s1]
      have hpt : (E ◁ (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ J)) =
          fst E (Δ[0] : SSet.{u + 1}) ≫ lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
      rw [hpt, Category.assoc, he_1 n]
      simp only [x, Category.assoc]
    obtain ⟨kn1, hkn1_f, hkn1_L, hkn1_A⟩ := exists_relative_lift_of_trivialCofibration (u := u)
      (j := j1) hj1_eq (hf n) (fst L J ≫ limit.π Y (op (n + 1)))
      (fst E (Δ[0] : SSet.{u + 1}) ≫ x (n + 1)) hAgree2 base2 hBaseL2 hBaseA2
    have hkn1_1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ kn1 = x (n + 1) := by
      have hfac : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) =
          lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E) ≫ (E ◁ j1) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [j1, J, SSet.comp_const]
      rw [hfac, Category.assoc, hkn1_A, lift_fst_assoc, Category.id_comp]
    exact ⟨Gn, hGn_s0, hGn_t0, hGn_s1, hGnL, ⟨⟨kn1, hkn1_1, hkn1_L⟩, hkn1_f⟩⟩
  -- Run the recursion over `n : ℕ`.
  let base0 : StepData 0 :=
    ⟨fst E J ≫ x 0, by rw [lift_fst_assoc, Category.id_comp],
      by rw [whiskerRight_fst_assoc, hu_x 0]⟩
  let recStep (n : ℕ) (d : StepData n) : StepData (n + 1) :=
    (Classical.choose_spec (hBuild n d)).2.2.2.2.choose
  let kData : ∀ n, StepData n := fun n ↦ Nat.rec base0 recStep n
  let k (n : ℕ) : E ⊗ J ⟶ Y.obj (op n) := (kData n).val
  let G (n : ℕ) : E ⊗ (J ⊗ J) ⟶ Y.obj (op n) := Classical.choose (hBuild n (kData n))
  have hG_s0 (n : ℕ) : (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) ≫ G n =
      fst E J ≫ (lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ k n) :=
    (Classical.choose_spec (hBuild n (kData n))).1
  have hG_t0 (n : ℕ) : (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀)) ≫ G n = k n :=
    (Classical.choose_spec (hBuild n (kData n))).2.1
  have hG_s1 (n : ℕ) : (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) ≫ G n = e n :=
    (Classical.choose_spec (hBuild n (kData n))).2.2.1
  have hk_1 (n : ℕ) : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ k n = x n :=
    (kData n).property.1
  have hk_L (n : ℕ) : (u ▷ J) ≫ k n = fst L J ≫ limit.π Y (op n) :=
    (kData n).property.2
  have hk_succ (n : ℕ) : k (n + 1) ≫ f n =
      (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) ≫ G n :=
    (Classical.choose_spec (hBuild n (kData n))).2.2.2.2.choose_spec
  -- Retraction `r : E ⟶ L` with `u ≫ r = 𝟙 L`.
  let rCoord (n : ℕ) : E ⟶ Y.obj (op n) := lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ k n
  have hr_step (n : ℕ) : rCoord (n + 1) ≫ f n = rCoord n := by
    dsimp only [rCoord]
    rw [Category.assoc, hk_succ n]
    have hcomm : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫
        (E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁)) =
        lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫
          (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [J]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
    rw [← Category.assoc, hcomm, Category.assoc, hG_s0 n, lift_fst_assoc, Category.id_comp]
  have hr_nat : ∀ {m n : ℕ} (h : m ≤ n), rCoord n ≫ Y.map (homOfLE h).op = rCoord m := by
    intro m n h
    induction h with
    | refl => rw [show (homOfLE (le_refl m)).op = 𝟙 (op m) from rfl, Y.map_id, Category.comp_id]
    | @step k hmk ih =>
      have hfac : homOfLE (Nat.le_succ_of_le hmk) = homOfLE hmk ≫ homOfLE (Nat.le_succ k) := rfl
      rw [hfac, op_comp, Y.map_comp, ← Category.assoc, hr_step k, ih]
  let r : E ⟶ L := limit.lift Y
    { pt := E
      π :=
        { app := fun ⟨n⟩ ↦ rCoord n
          naturality := fun ⟨n⟩ ⟨m⟩ φ ↦ by
            simp only [Functor.const_obj_map]
            exact (Category.id_comp (rCoord m)).trans (hr_nat (leOfHom φ.unop)).symm } }
  have hr_π (n : ℕ) : r ≫ limit.π Y (op n) = rCoord n := limit.lift_π _ (op n)
  have hur : u ≫ r = 𝟙 L := by
    apply limit.hom_ext; intro ⟨n⟩
    rw [Category.assoc, hr_π n, Category.id_comp]
    have h1 : u ≫ lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) =
        lift (𝟙 L) (SSet.const SSet.coherentIso.x₀) ≫ (u ▷ J) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [J, SSet.comp_const]
    rw [show rCoord n = _ from rfl, ← Category.assoc, h1, Category.assoc, hk_L n,
      lift_fst_assoc, Category.id_comp]
  -- Coherent homotopy `H : E ⊗ J ⟶ E` from `r ≫ u` to `𝟙 E`.
  let H1 : E ⊗ J ⟶ P := Pi.lift fun n : ULift.{u} ℕ ↦ k n.down
  let twist : J ⊗ (E ⊗ J) ⟶ E ⊗ (J ⊗ J) :=
    lift (snd J (E ⊗ J) ≫ fst E J) (lift (snd J (E ⊗ J) ≫ snd E J) (fst J (E ⊗ J)))
  let H2 : E ⊗ J ⟶ (ihom J).obj P :=
    curry (Pi.lift fun n : ULift.{u} ℕ ↦ twist ≫ G n.down)
  let H : E ⊗ J ⟶ E := pullback.lift H1 H2 (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
        lift_fst, lift_fst, Category.comp_id, comp_evalAtVertex, uncurry_curry]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, ← Category.assoc]
      have htw : lift (SSet.const SSet.coherentIso.x₀) (𝟙 (E ⊗ J)) ≫ twist =
          E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, hG_t0 n]
    · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
        lift_snd, lift_snd, comp_evalAtVertex, uncurry_curry]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, towerShift, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
        Category.assoc, Pi.lift_comp_π, ← Category.assoc]
      have htw : lift (SSet.const SSet.coherentIso.x₁) (𝟙 (E ⊗ J)) ≫ twist =
          E ◁ lift (𝟙 J) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, hk_succ n])
  have hH_0 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₀) ≫ H = r ≫ u := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, Pi.lift_comp_π]
      change rCoord n = r ≫ (u ≫ x n)
      rw [hu_x n, hr_π n]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      apply uncurry_injective
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [uncurry_natural_left, uncurry_curry, Category.assoc, Pi.lift_comp_π,
        uncurry_natural_left,
        show u ≫ pullback.snd (towerDiagShift Y) (towerCoherentEval Y) =
          (Pi.lift fun m : ULift.{u} ℕ ↦ limit.π Y (op m.down)) ≫
            curry (snd J P) from pullback.lift_snd _ _ _,
        uncurry_natural_left, uncurry_curry, Category.assoc, Category.assoc,
        whiskerLeft_snd_assoc, Pi.lift_comp_π, ← Category.assoc, ← Category.assoc]
      have htw : (J ◁ lift (𝟙 E) (SSet.const SSet.coherentIso.x₀)) ≫ twist =
          (β_ J E).hom ≫ (E ◁ lift (SSet.const SSet.coherentIso.x₀) (𝟙 J)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, Category.assoc, hG_s0 n, braiding_hom_fst_assoc, ← Category.assoc]
      simp only [Category.assoc, hr_π n, whiskerLeft_snd_assoc]
      rfl
  have hH_1 : lift (𝟙 E) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 E := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [Category.assoc, Pi.lift_comp_π, hk_1 n]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply uncurry_injective
      apply Limits.Pi.hom_ext; intro ⟨n⟩
      rw [uncurry_natural_left, uncurry_curry, Category.assoc, Pi.lift_comp_π, ← Category.assoc]
      have htw : (J ◁ lift (𝟙 E) (SSet.const SSet.coherentIso.x₁)) ≫ twist =
          (β_ J E).hom ≫ (E ◁ lift (SSet.const SSet.coherentIso.x₁) (𝟙 J)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [twist, J]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [twist, J, SSet.comp_const]
      rw [htw, Category.assoc, hG_s1 n]
      dsimp only [e]
      rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, uncurry_natural_right]
  -- Conclude `categoricalEquivalences u` from `u ≫ r = 𝟙 L` and the coherent homotopy `H`.
  have hP_Q : P.Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  have hJP_Q : ((ihom J).obj P).Quasicategory := functorSimplicialSet_quasicategory J P
  have hPP_Q : (P ⊗ P).Quasicategory := SSet.quasicategory_of_innerFibration (snd P P)
  have hE_Q : E.Quasicategory := by
    have hpb_fib : categoricalFibrations (pullback.fst (towerDiagShift Y) (towerCoherentEval Y)) :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
        (categoricalFibrations_towerCoherentEval Y)
    have : InnerFibration (pullback.fst (towerDiagShift Y) (towerCoherentEval Y)) :=
      ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hpb_fib).1
    exact SSet.quasicategory_of_innerFibration (pullback.fst (towerDiagShift Y) (towerCoherentEval Y))
  have hL_Q : L.Quasicategory := by
    refine ⟨fun n i σ hi0 hin ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hE_Q.hornFilling hi0 hin (σ ≫ u)
    exact ⟨τ ≫ r, by rw [← Category.assoc, ← hτ, Category.assoc, hur, Category.comp_id]⟩
  have : (SSet.coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
  have hru_hom : AreHomotopic (r ≫ u) (𝟙 E) :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁ (r ≫ u) (𝟙 E)).2 ⟨H, hH_0, hH_1⟩
  exact (categoricalEquivalences_iff_exists_inverse u).2 ⟨r,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hur.symm ▸ AreHomotopic.refl _),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hru_hom⟩

end

end HigherToposTheory
