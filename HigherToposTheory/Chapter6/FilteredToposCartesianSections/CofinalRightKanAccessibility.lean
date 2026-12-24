module

public import HigherToposTheory.Chapter6.CotopologicalLocalizations
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.CofinalRightKan
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness

import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherToposTheory.Chapter4.RelativeColimitOverCone
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CartesianSectionColimits
import HigherToposTheory.Chapter6.FilteredToposEvaluation
import HigherToposTheory.Chapter6.SliceTopoi
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import all HigherToposTheory.Chapter4.RelativeColimitOverCone
import all HigherToposTheory.Chapter6.FilteredToposCartesianSections.CofinalRightKan
import all HigherToposTheory.Chapter6.FilteredToposEvaluation

/-!
# Accessibility of cofinal right Kan localizations (HTT Proposition 6.3.3.3, Step (a))

This submodule completes Step (a) of
[HTT Proposition 6.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623)
(April 9, 2017, printed p. 605):

Given a `u`-small partially ordered set `A`, any subset `B ⊆ A`, and a topos fibration
`p : X ⟶ nerve A`, the left exact localization
`L_B : sectionSpace p (𝟙 (nerve A)) ⟶ fullSubcategory _ (pointwiseRightKanObjects p B)`
from `CofinalRightKan` is **accessible** (`exists_accessibleLeftExactLocalization_cofinalRightKan`).

The proof works directly from `ToposExactness` without invoking Lemma 6.3.3.2:
1. Choose a single regular cardinal `τ : Cardinal.{u}` larger than `#(nerve A).N`, every fiber
   presentation cardinal `κ_α`, and the accessibility cardinal `τ_{α ≤ β}` of every Cartesian
   pullback functor `X_β ⟶ X_α` (which is a right adjoint between ∞-topoi).
2. For any `u`-small `τ`-filtered colimit diagram `c : K▷ ⟶ sectionSpace p (ι_B ≫ 𝟙 (nerve A))`
   and any `α : A`, colimits in `sectionSpace p (𝟙 (nerve A))` are detected fiberwise by
   HTT Proposition 5.1.2.2 (`IsCartesianFibration.isColimitDiagram_sectionSpace_iff`).
3. Using the `apexCylinder` coCartesian lift for `opFunctor.map p`, transport the induced family
   of right comma cones `(Δ[0] ⋆ M) ⊗ K▷ ⟶ X` into the single fiber `X_α`, turning each `k`-slice
   into a limit diagram in `X_α` (HTT Prop. 4.3.1.9) and each `m`-slice into a `τ`-filtered colimit
   diagram in `X_α` (via `τ`-continuity of `X_β ⟶ X_α`), while leaving the apex diagram unchanged
   up to homotopy.
4. Conclude by `ToposExactness.isColimitDiagram_vertex_of_isLimitDiagram_of_presentation` in `X_α`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
    sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction
    leftCylinderEndpoint)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FilteredToposCartesianSections

noncomputable section

/-! ### Helper lemmas for coCartesian cylinders and fiber colimits -/

private theorem isLocallyCocartesianFibration_of_isCocartesian {X S : SSet.{u + 1}}
    {q : X ⟶ S} (hq : IsCocartesianFibration q) :
    IsLocallyCocartesianFibration q := by
  have hshared := (isCocartesianFibration_iff_shared q).1 hq
  exact ⟨(innerFibration_iff q).2 hshared.1, fun e ↦
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback q e) hshared)⟩

private theorem pullback_congrHom_hom_fst {X Y Z : SSet.{u + 1}}
    {f₁ f₂ : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).hom ≫ pullback.fst f₂ g₂ = pullback.fst f₁ g₁ := by
  subst hf hg
  simp

private theorem pullback_congrHom_inv_fst {X Y Z : SSet.{u + 1}}
    {f₁ f₂ : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).inv ≫ pullback.fst f₁ g₁ = pullback.fst f₂ g₂ := by
  subst hf hg
  simp

private theorem opFunctor_map_lift_const_right {X Y : SSet.{u + 1}} (y : Y _⦋0⦌) :
    SSet.opFunctor.map (lift (𝟙 X) (SSet.const y)) =
      lift (𝟙 X.op) (SSet.const (opObjEquiv.symm y)) ≫
        (Functor.Monoidal.μIso SSet.opFunctor X Y).hom := by
  ext d z
  apply Prod.ext
  · rfl
  · rfl

private theorem opFunctor_map_lift_const_left {X Y : SSet.{u + 1}} (x : X _⦋0⦌) :
    SSet.opFunctor.map (lift (SSet.const x) (𝟙 Y)) =
      lift (SSet.const (opObjEquiv.symm x)) (𝟙 Y.op) ≫
        (Functor.Monoidal.μIso SSet.opFunctor X Y).hom := by
  ext d z
  apply Prod.ext
  · rfl
  · rfl

private theorem edgeEndpointFiberIso_hom_fst {X S : SSet.{u + 1}} (q : X ⟶ S)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (i : Fin 2) :
    (RelativeColimitEdgeTransport.edgeEndpointFiberIso q e i).hom ≫
      pullback.fst q (stdSimplex.δ i ≫ e) =
      pullback.fst (pullback.snd q e) (stdSimplex.δ i ≫ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
        pullback.fst q e := by
  dsimp only [RelativeColimitEdgeTransport.edgeEndpointFiberIso]
  rw [Iso.trans_hom, Category.assoc, pullback_congrHom_hom_fst, pullbackLeftPullbackSndIso_hom_fst]

private theorem range_le_edgeSections_of_cocartesian {T X S : SSet.{u + 1}}
    {q : X ⟶ S} (hq : IsCocartesianFibration q) (e : (Δ[1] : SSet.{u + 1}) ⟶ S)
    (sec : T ⟶ sectionSpace (pullback.snd q e) (𝟙 (Δ[1] : SSet.{u + 1})))
    (hCoc : ∀ x : T _⦋0⦌,
      IsCocartesianEdge q
        (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const x) ≫
          (sectionSpaceHomEquiv (pullback.snd q e) (𝟙 (Δ[1] : SSet.{u + 1})) T sec).val ≫
          pullback.fst q e)) :
    Subcomplex.range sec ≤ RelativeColimitEdgeTransport.edgeSections q e := by
  rintro d _ ⟨x, rfl⟩ v
  have hnat : (sectionSpace (pullback.snd q e) (𝟙 (Δ[1] : SSet.{u + 1}))).map v.op (sec.app d x) =
      sec.app (op ⦋0⦌) (T.map v.op x) :=
    (ConcreteCategory.congr_hom (sec.naturality v.op) x).symm
  rw [hnat, ← isCocartesianEdge_iff_shared (pullback.snd q e),
    isCocartesianEdge_of_isPullback_iff' (IsPullback.of_hasPullback q e) hq,
    LeanFormalizations.Quasicategories.sectionEdge_vertex (pullback.snd q e) (𝟙 _) sec (T.map v.op x),
    Category.assoc]
  exact hCoc (T.map v.op x)

private theorem opEdgeMap_posetEdge_δ_one {A : Type (u + 1)} [PartialOrder A]
    {α β : A} (hαβ : α ≤ β) :
    stdSimplex.δ (1 : Fin 2) ≫ LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hαβ) =
      SSet.const (opObjEquiv.symm (nerveVertex β)) := by
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).inv =
      (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv).1
    rw [Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    ext k; fin_cases k; rfl
  dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
  rw [← Category.assoc, h1, Category.assoc, ← SSet.opFunctor.map_comp, posetEdge_vertex_one]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
  rfl

private theorem opEdgeMap_posetEdge_δ_zero {A : Type (u + 1)} [PartialOrder A]
    {α β : A} (hαβ : α ≤ β) :
    stdSimplex.δ (0 : Fin 2) ≫ LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hαβ) =
      SSet.const (opObjEquiv.symm (nerveVertex α)) := by
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).inv =
      (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv).1
    rw [Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    ext k; fin_cases k; rfl
  dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
  rw [← Category.assoc, h0, Category.assoc, ← SSet.opFunctor.map_comp, posetEdge_vertex_zero]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
  rfl

private theorem const_comp_lift {W X Y Z : SSet.{u + 1}} (x : X _⦋0⦌) (f : X ⟶ Y) (g : X ⟶ Z) :
    SSet.const (X := W) x ≫ lift f g =
      SSet.const (X := W) (f.app (op ⦋0⦌) x, g.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, SSet.const_comp]; rfl
  · rw [Category.assoc, lift_snd, SSet.const_comp]; rfl

private theorem op_const_map {X S : SSet.{u + 1}} (f : X ⟶ (Δ[0] : SSet.{u + 1})) (s : S _⦋0⦌) :
    SSet.opFunctor.map (f ≫ SSet.const s) =
      stdSimplex.isTerminalObj₀.from X.op ≫ SSet.const (opObjEquiv.symm s) := by
  ext d z
  change opObjEquiv.symm ((S.map _ s)) = _
  rfl

private def opFiberIsoDirect {X S : SSet.{u + 1}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)).op ≅
      pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{u + 1})) (opObjEquiv.symm s)) := by
  let F := pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)
  let G := pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{u + 1})) (opObjEquiv.symm s))
  let hom : F.op ⟶ G :=
    pullback.lift (SSet.opFunctor.map (pullback.fst p (SSet.const s)))
      (stdSimplex.isTerminalObj₀.from F.op)
      (by
        rw [← SSet.opFunctor.map_comp, pullback.condition]
        exact op_const_map _ s)
  let gX : G.op ⟶ X :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage
      ((SSet.opFunctorCompOpFunctorIso.app G).hom ≫ pullback.fst (SSet.opFunctor.map p) _)
  have hgX : SSet.opFunctor.map gX =
      (SSet.opFunctorCompOpFunctorIso.app G).hom ≫ pullback.fst (SSet.opFunctor.map p) _ :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
  let g : G.op ⟶ F :=
    pullback.lift gX (stdSimplex.isTerminalObj₀.from G.op) (by
      apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
      change SSet.opFunctor.map (gX ≫ p) = SSet.opFunctor.map (_ ≫ SSet.const s)
      rw [SSet.opFunctor.map_comp, hgX, Category.assoc, pullback.condition, op_const_map]
      rw [← Category.assoc]
      exact congrArg (· ≫ SSet.const (opObjEquiv.symm s)) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let inv : G ⟶ F.op := (SSet.opFunctorCompOpFunctorIso.app G).inv ≫ SSet.opFunctor.map g
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · let u : F ⟶ F := SSet.opEquivalence.fullyFaithfulFunctor.preimage (hom ≫ inv)
    have hu : SSet.opFunctor.map u = hom ≫ inv :=
      SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
    have hu_eq : u = 𝟙 F := by
      apply pullback.hom_ext
      · apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
        change SSet.opFunctor.map (u ≫ pullback.fst p _) = SSet.opFunctor.map (𝟙 F ≫ pullback.fst p _)
        rw [SSet.opFunctor.map_comp, hu, Category.id_comp, Category.assoc]
        dsimp only [inv]
        rw [Category.assoc, ← SSet.opFunctor.map_comp, pullback.lift_fst, hgX,
          Iso.inv_hom_id_assoc]
        exact pullback.lift_fst _ _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hu, hu_eq, SSet.opFunctor.map_id]
  · apply pullback.hom_ext
    · dsimp only [inv, hom]
      rw [Category.assoc, pullback.lift_fst, Category.assoc, ← SSet.opFunctor.map_comp,
        pullback.lift_fst, hgX, Iso.inv_hom_id_assoc, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem opFiberIsoDirect_hom_fst {X S : SSet.{u + 1}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (opFiberIsoDirect p s).hom ≫
      pullback.fst (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{u + 1})) (opObjEquiv.symm s)) =
      SSet.opFunctor.map (pullback.fst p (SSet.const s)) :=
  pullback.lift_fst _ _ _

private def opEdgeSrcIso {A : Type (u + 1)} [PartialOrder A] {X : SSet.{u + 1}}
    (p : X ⟶ nerve A) {α β : A} (hαβ : α ≤ β) :
    (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex β))).op ≅
      RelativeColimitEdgeTransport.endpointFiber (SSet.opFunctor.map p)
        (LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hαβ)) 1 :=
  opFiberIsoDirect p (nerveVertex β) ≪≫
    eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦
      pullback (SSet.opFunctor.map p) g) (opEdgeMap_posetEdge_δ_one hαβ).symm)

private def opEdgeTgtIso {A : Type (u + 1)} [PartialOrder A] {X : SSet.{u + 1}}
    (p : X ⟶ nerve A) {α β : A} (hαβ : α ≤ β) :
    (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))).op ≅
      RelativeColimitEdgeTransport.endpointFiber (SSet.opFunctor.map p)
        (LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hαβ)) 0 :=
  opFiberIsoDirect p (nerveVertex α) ≪≫
    eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦
      pullback (SSet.opFunctor.map p) g) (opEdgeMap_posetEdge_δ_zero hαβ).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Given a `q`-coCartesian cylinder `H : Δ[1] ⊗ T ⟶ X` over `fst Δ[1] T ≫ e` connecting `a` in
the source fiber of `e` to `b` in the target fiber of `e`, `b` is homotopic to `a ≫ t.diagram`
for any chosen transport `t` of the identity on the source fiber of `e`. -/
private theorem areHomotopic_target_of_cocartesianCylinder
    {T X S : SSet.{u + 1}} [S.Quasicategory] {q : X ⟶ S} (hq : IsCocartesianFibration q)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ S)
    (H : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ X)
    (hBase : H ≫ q = fst (Δ[1] : SSet.{u + 1}) T ≫ e)
    (hCoc : ∀ x : T _⦋0⦌, IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const x) ≫ H))
    (a : T ⟶ RelativeColimitEdgeTransport.endpointFiber q e 1)
    (ha : a ≫ pullback.fst q (stdSimplex.δ (1 : Fin 2) ≫ e) = leftCylinderEndpoint 0 T ≫ H)
    (b : T ⟶ RelativeColimitEdgeTransport.endpointFiber q e 0)
    (hb : b ≫ pullback.fst q (stdSimplex.δ (0 : Fin 2) ≫ e) = leftCylinderEndpoint 1 T ≫ H)
    (t : RelativeColimitEdgeTransport.Transport q e
      (𝟙 (RelativeColimitEdgeTransport.endpointFiber q e 1))) :
    AreHomotopic b (a ≫ t.diagram) := by
  have hqLoc := isLocallyCocartesianFibration_of_isCocartesian hq
  let pe := pullback.snd q e
  let : InnerFibration q := hqLoc.innerFibration
  let : (RelativeColimitEdgeTransport.endpointFiber q e 0).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd q (stdSimplex.δ (0 : Fin 2) ≫ e))
  let H' : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ pullback q e :=
    pullback.lift H (fst (Δ[1] : SSet.{u + 1}) T) hBase
  let sec : T ⟶ sectionSpace pe (𝟙 (Δ[1] : SSet.{u + 1})) :=
    (sectionSpaceHomEquiv pe (𝟙 (Δ[1] : SSet.{u + 1})) T).symm
      ⟨H', by rw [pullback.lift_snd, Category.comp_id]⟩
  have hSecRange : Subcomplex.range sec ≤ RelativeColimitEdgeTransport.edgeSections q e :=
    range_le_edgeSections_of_cocartesian hq e sec fun x ↦ by
      dsimp only [sec]
      rw [Equiv.apply_symm_apply, pullback.lift_fst]
      exact hCoc x
  let liftSec : T ⟶ (RelativeColimitEdgeTransport.edgeSections q e : SSet.{u + 1}) :=
    Subcomplex.lift sec hSecRange
  have hSrc : liftSec ≫ RelativeColimitEdgeTransport.source q e = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, ha]
      change (liftSec ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι ≫
          LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 1) ≫
        (RelativeColimitEdgeTransport.edgeEndpointFiberIso q e 1).hom ≫
        pullback.fst q (stdSimplex.δ (1 : Fin 2) ≫ e) = _
      rw [← Category.assoc liftSec, Subcomplex.lift_ι, edgeEndpointFiberIso_hom_fst,
        ← Category.assoc, Category.assoc sec,
        LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 1 sec,
        Equiv.apply_symm_apply, Category.assoc, Category.assoc, pullback.lift_fst,
        ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
      · simp [leftCylinderEndpoint]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let tH : RelativeColimitEdgeTransport.Transport q e a := ⟨liftSec, hSrc⟩
  have hTgt : tH.diagram = b := by
    apply pullback.hom_ext
    · rw [hb]
      change (liftSec ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι ≫
          LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 0) ≫
        (RelativeColimitEdgeTransport.edgeEndpointFiberIso q e 0).hom ≫
        pullback.fst q (stdSimplex.δ (0 : Fin 2) ≫ e) = _
      rw [← Category.assoc liftSec, Subcomplex.lift_ι, edgeEndpointFiberIso_hom_fst,
        ← Category.assoc, Category.assoc sec,
        LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 0 sec,
        Equiv.apply_symm_apply, Category.assoc, Category.assoc, pullback.lift_fst,
        ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      · simp [leftCylinderEndpoint]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPre : (Category.comp_id a ▸ t.precomp a : RelativeColimitEdgeTransport.Transport q e a).diagram =
      a ≫ t.diagram := by
    simp [RelativeColimitEdgeTransport.Transport.diagram,
      RelativeColimitEdgeTransport.Transport.precomp, Category.assoc]
  have hIsoClass := RelativeColimitEdgeTransport.Transport.functionSpaceIsoClass_eq hqLoc tH
    (Category.comp_id a ▸ t.precomp a)
  rw [hTgt, hPre] at hIsoClass
  exact (areHomotopic_iff_functionSpaceIsoClass_eq b (a ≫ t.diagram)).2 hIsoClass

set_option backward.isDefEq.respectTransparency false in
/-- The identity transport along a degenerate edge `σ 0 ≫ s` has diagram `𝟙` (modulo the
canonical identification of endpoint fibers). -/
private theorem exists_id_transport_degenerate {X S : SSet.{u + 1}} [S.Quasicategory]
    {q : X ⟶ S} (hq : IsCocartesianFibration q) (s : (Δ[0] : SSet.{u + 1}) ⟶ S) :
    let e : (Δ[1] : SSet.{u + 1}) ⟶ S := stdSimplex.σ (0 : Fin 1) ≫ s
    ∃ t : RelativeColimitEdgeTransport.Transport q e
        (𝟙 (RelativeColimitEdgeTransport.endpointFiber q e 1)),
      t.diagram ≫
        (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback q g)
          ((Category.assoc (stdSimplex.δ (0 : Fin 2)) (stdSimplex.σ (0 : Fin 1)) s).symm.trans
            ((congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
              (Category.id_comp s))))).hom =
      (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback q g)
        ((Category.assoc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 1)) s).symm.trans
          ((congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
            (Category.id_comp s))))).hom := by
  intro e
  let pe := pullback.snd q e
  let F1 := RelativeColimitEdgeTransport.endpointFiber q e 1
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ e = s :=
    (Category.assoc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 1)) s).symm.trans
      ((congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.id_comp s))
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ e = s :=
    (Category.assoc (stdSimplex.δ (0 : Fin 2)) (stdSimplex.σ (0 : Fin 1)) s).symm.trans
      ((congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.id_comp s))
  let : InnerFibration q := (isLocallyCocartesianFibration_of_isCocartesian hq).innerFibration
  let H : (Δ[1] : SSet.{u + 1}) ⊗ F1 ⟶ X := snd (Δ[1] : SSet.{u + 1}) F1 ≫ pullback.fst q _
  have hHBase : H ≫ q = fst (Δ[1] : SSet.{u + 1}) F1 ≫ e :=
    calc H ≫ q
      _ = snd (Δ[1] : SSet.{u + 1}) F1 ≫ pullback.fst q (stdSimplex.δ (1 : Fin 2) ≫ e) ≫ q :=
        Category.assoc _ _ _
      _ = snd (Δ[1] : SSet.{u + 1}) F1 ≫ pullback.snd q (stdSimplex.δ (1 : Fin 2) ≫ e) ≫
          (stdSimplex.δ (1 : Fin 2) ≫ e) := by rw [pullback.condition]
      _ = (snd (Δ[1] : SSet.{u + 1}) F1 ≫ pullback.snd q (stdSimplex.δ (1 : Fin 2) ≫ e)) ≫
          (stdSimplex.δ (1 : Fin 2) ≫ e) := (Category.assoc _ _ _).symm
      _ = (snd (Δ[1] : SSet.{u + 1}) F1 ≫ pullback.snd q (stdSimplex.δ (1 : Fin 2) ≫ e)) ≫ s :=
        congrArg (_ ≫ ·) hδ1
      _ = (fst (Δ[1] : SSet.{u + 1}) F1 ≫ stdSimplex.σ (0 : Fin 1)) ≫ s :=
        congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      _ = fst (Δ[1] : SSet.{u + 1}) F1 ≫ e := Category.assoc _ _ _
  let H' : (Δ[1] : SSet.{u + 1}) ⊗ F1 ⟶ pullback q e :=
    pullback.lift H (fst (Δ[1] : SSet.{u + 1}) F1) hHBase
  let sec : F1 ⟶ sectionSpace pe (𝟙 (Δ[1] : SSet.{u + 1})) :=
    (sectionSpaceHomEquiv pe (𝟙 _) F1).symm ⟨H', by rw [pullback.lift_snd, Category.comp_id]⟩
  have hSecRange : Subcomplex.range sec ≤ RelativeColimitEdgeTransport.edgeSections q e :=
    range_le_edgeSections_of_cocartesian hq e sec fun x ↦ by
      dsimp only [sec]
      rw [Equiv.apply_symm_apply, pullback.lift_fst]
      dsimp only [H]
      rw [← Category.assoc, lift_snd, SSet.const_comp]
      exact isCocartesianEdge_const_of_fibration _
  let liftSec : F1 ⟶ (RelativeColimitEdgeTransport.edgeSections q e : SSet.{u + 1}) :=
    Subcomplex.lift sec hSecRange
  have hSrc : liftSec ≫ RelativeColimitEdgeTransport.source q e = 𝟙 F1 := by
    apply pullback.hom_ext
    · rw [Category.id_comp]
      change (liftSec ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι ≫
          LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 1) ≫
        (RelativeColimitEdgeTransport.edgeEndpointFiberIso q e 1).hom ≫
        pullback.fst q (stdSimplex.δ (1 : Fin 2) ≫ e) = _
      rw [← Category.assoc liftSec, Subcomplex.lift_ι, edgeEndpointFiberIso_hom_fst,
        ← Category.assoc, Category.assoc sec,
        LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 1 sec,
        Equiv.apply_symm_apply, Category.assoc, Category.assoc, pullback.lift_fst]
      dsimp only [H]
      rw [← Category.assoc, ← Category.assoc]
      have hSnd : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 F1) ≫ stdSimplex.δ (1 : Fin 2) ▷ F1) ≫
          snd (Δ[1] : SSet.{u + 1}) F1 = 𝟙 F1 := by
        simp
      rw [hSnd, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨liftSec, hSrc⟩, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback_fst_eqToIso q hδ0, pullback_fst_eqToIso q hδ1]
    change (liftSec ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι ≫
        LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 0) ≫
      (RelativeColimitEdgeTransport.edgeEndpointFiberIso q e 0).hom ≫
      pullback.fst q (stdSimplex.δ (0 : Fin 2) ≫ e) = _
    rw [← Category.assoc liftSec, Subcomplex.lift_ι, edgeEndpointFiberIso_hom_fst,
      ← Category.assoc, Category.assoc sec,
      LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 0 sec,
      Equiv.apply_symm_apply, Category.assoc, Category.assoc, pullback.lift_fst]
    dsimp only [H]
    rw [← Category.assoc, ← Category.assoc]
    have hSnd : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 F1) ≫ stdSimplex.δ (0 : Fin 2) ▷ F1) ≫
        snd (Δ[1] : SSet.{u + 1}) F1 = 𝟙 F1 := by
      simp
    rw [hSnd, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- A `q`-relative colimit diagram lying inside a strict fiber of a coCartesian fibration `q` is
an absolute colimit diagram in that strict fiber. -/
private theorem isColimitDiagram_of_isRelativeColimitDiagram_fiber
    {K X S : SSet.{u + 1}} [S.Quasicategory] {q : X ⟶ S} (hq : IsCocartesianFibration q)
    {s : (Δ[0] : SSet.{u + 1}) ⟶ S} (c : simplicialRightCone K ⟶ pullback q s)
    (hc : HigherToposTheory.IsRelativeColimitDiagram q (c ≫ pullback.fst q s)) :
    IsColimitDiagram c := by
  have hqLoc := isLocallyCocartesianFibration_of_isCocartesian hq
  let : InnerFibration q := hqLoc.innerFibration
  let : (pullback q s).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd q s)
  let e : (Δ[1] : SSet.{u + 1}) ⟶ S := stdSimplex.σ (0 : Fin 1) ≫ s
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ e = s :=
    (Category.assoc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 1)) s).symm.trans
      ((congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.id_comp s))
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ e = s :=
    (Category.assoc (stdSimplex.δ (0 : Fin 2)) (stdSimplex.σ (0 : Fin 1)) s).symm.trans
      ((congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.id_comp s))
  obtain ⟨t, ht⟩ := exists_id_transport_degenerate hq s
  let a := RelativeColimitEdgeTransport.sourceDiagramOfEdge q c hδ1
  let r : RelativeColimitEdgeTransport.Transport q e a := Category.comp_id a ▸ t.precomp a
  have hCol : IsColimitDiagram r.diagram :=
    RelativeColimitEdgeTransport.isColimitDiagram_transport_of_isRelativeColimitDiagram
      hqLoc c hc hδ1 r
  let e0 : RelativeColimitEdgeTransport.endpointFiber q e 0 ≅ pullback q s :=
    eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback q g) hδ0)
  have hrEq : r.diagram ≫ e0.hom = c := by
    have h1 : r.diagram = a ≫ t.diagram := by
      have hgen : ∀ {f : simplicialRightCone K ⟶ RelativeColimitEdgeTransport.endpointFiber q e 1}
          (hf : a ≫ 𝟙 _ = f), (hf ▸ t.precomp a : RelativeColimitEdgeTransport.Transport q e f).diagram =
            a ≫ t.diagram := by
        intro _ hf; subst hf; rfl
      exact hgen (Category.comp_id a)
    rw [h1, Category.assoc]
    have ht' : t.diagram ≫ e0.hom =
        (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback q g) hδ1)).hom := ht
    rw [ht']
    apply pullback.hom_ext
    · rw [Category.assoc, pullback_fst_eqToIso q hδ1]
      dsimp only [a, RelativeColimitEdgeTransport.sourceDiagramOfEdge]
      rw [Category.assoc, pullback_congrHom_inv_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hrEq]
  let : (RelativeColimitEdgeTransport.endpointFiber q e 0).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd q (stdSimplex.δ (0 : Fin 2) ≫ e))
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e0.hom) r.diagram).2 hCol

/-! ### Small colimits in section spaces of topos fibrations -/

set_option backward.isDefEq.respectTransparency false in
/-- The section quasicategory `sectionSpace p (𝟙 S)` of any topos fibration `p : X ⟶ S` admits all
`u`-small colimits (by HTT Proposition 5.1.2.2). -/
theorem admitsSmallColimits_sectionSpace {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) :
    AdmitsSmallColimits.{u, u + 1} (sectionSpace p (𝟙 S)) := by
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 S)
  intro K _ d
  obtain ⟨c, hcBase, hcCol, _⟩ :=
    IsCartesianFibration.exists_colimitDiagram_sectionSpace p hp.isCartesian d fun s ↦ by
      let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)).Quasicategory :=
        (hp.fiberTopos s).quasicategory
      obtain ⟨c, hcBase, hcCol⟩ :=
        HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} (hp.fiberTopos s)
          (d ≫ strictFiberSectionEvaluation p s)
      exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hcBase⟩,
        (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hcCol)⟩
  exact ⟨c, hcBase, hcCol⟩

private theorem leftCylinderEndpoint_natural' (i : Fin 2) {T U : SSet.{u}} (f : T ⟶ U) :
    leftCylinderEndpoint i T ≫ (Δ[1] : SSet.{u}) ◁ f = f ≫ leftCylinderEndpoint i U := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [leftCylinderEndpoint]
    rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, lift_fst, SSet.comp_const]
  · dsimp only [leftCylinderEndpoint]
    rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, Category.assoc, lift_snd,
      Category.comp_id]

private theorem functionSpaceVertexEquiv_symm_curry_braiding {A B C : SSet.{u}}
    (f : A ⊗ B ⟶ C) (a : A _⦋0⦌) :
    (functionSpaceVertexEquiv B C).symm ((curry ((β_ B A).hom ≫ f)).app (op ⦋0⦌) a) =
      lift (SSet.const a) (𝟙 B) ≫ f := by
  apply (functionSpaceVertexEquiv B C).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [show SSet.yonedaEquiv.symm ((curry ((β_ B A).hom ≫ f)).app (op ⦋0⦌) a) =
      SSet.yonedaEquiv.symm a ≫ curry ((β_ B A).hom ≫ f) from by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  dsimp only [functionSpaceVertexEquiv]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  change _ = uncurry (_ ≫ curry' _ ≫ 𝟙 _)
  rw [Category.comp_id, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ f) ?_
  have hY : SSet.yonedaEquiv.symm a = SSet.const (X := (Δ[0] : SSet.{u})) a :=
    SSet.yonedaEquiv.injective (by simp)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, Category.assoc,
      lift_fst, hY, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  · ext d ⟨x, y⟩; rfl

/-! ### Uniform accessibility of cofinal right Kan extension localizations -/

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Step (a) of HTT Proposition 6.3.3.3 (complete).** Let `A` be a `u`-small partially ordered
set, `B ⊆ A` any subset, and `p : X ⟶ nerve A` a topos fibration. Then
`pointwiseRightKanObjects p B` is a replete accessible left exact localization of
`sectionSpace p (𝟙 (nerve A))`. -/
theorem exists_accessibleLeftExactLocalization_cofinalRightKan
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p)
    (B : Set A) :
    (pointwiseRightKanObjects p B).IsClosedUnderIsomorphisms ∧
    ∃ L : sectionSpace p (𝟙 (nerve A)) ⟶
        (fullSubcategory (sectionSpace p (𝟙 (nerve A))) (pointwiseRightKanObjects p B) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (pointwiseRightKanObjects p B) L := by
  obtain ⟨hReplete, R, L, _, hRSec, hLι, hLAdj, hLLeft⟩ :=
    exists_leftExactLocalization_cofinalRightKan hp B
  refine ⟨hReplete, L, hLAdj, hLLeft, ?_⟩
  let P := subsetObjectProperty B
  let ιB := (fullSubcategory (nerve A) P).ι
  let φB := sectionSpaceRestriction ιB p (𝟙 (nerve A))
  let C := sectionSpace p (𝟙 (nerve A))
  let Csub := sectionSpace p (ιB ≫ 𝟙 (nerve A))
  let CB := fullSubcategory C (pointwiseRightKanObjects p B)
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  let : C.Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 (nerve A))
  let : Csub.Quasicategory := quasicategory_sectionSpace_of_innerFibration p (ιB ≫ 𝟙 (nerve A))
  let : (CB : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let q := SSet.opFunctor.map p
  have hqCoc : IsCocartesianFibration q :=
    isCocartesianFibration_op_of_isCartesianFibration hp.isCartesian
  have hqCart : IsCartesianFibration q :=
    isCartesianFibration_op_of_isCocartesianFibration hp.isCocartesian
  have hqLoc := isLocallyCocartesianFibration_of_isCocartesian hqCoc
  let : (nerve A).op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : InnerFibration q := hqLoc.innerFibration
  -- Choose presentations for all fibers `X_α` and accessibility cardinals for all Cartesian
  -- pullback functors `X_β ⟶ X_α` (`α ≤ β`).
  have hPresFib (α : A) :=
    exists_printedPresheaf_presentation (hp.fiberTopos (nerveVertex α))
  choose Cfib hCFib Lfib Rfib hAdjFib hRFFFib _ κfib hRκFib using hPresFib
  let EdgeIdx := { ab : A × A // ab.1 ≤ ab.2 }
  let : Small.{u} EdgeIdx := small_of_injective Subtype.val_injective
  -- For each `α ≤ β`, choose a coCartesian transport `t_e` of `q = op p` along `opEdgeMap (posetEdge h)`
  -- and dualize it to a right adjoint `g_e : X_β ⟶ X_α`, which is `τ_e`-continuous.
  have hEdgeAcc (e : EdgeIdx) :
      let eOp : (Δ[1] : SSet.{u + 1}) ⟶ (nerve A).op :=
        LeanFormalizations.Quasicategories.opEdgeMap (posetEdge e.property)
      ∃ (t : RelativeColimitEdgeTransport.Transport q eOp
          (𝟙 (RelativeColimitEdgeTransport.endpointFiber q eOp 1)))
        (τe : Cardinal.{u}),
        τe.IsRegular ∧
        ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (_ : IsKappaFiltered K τe)
          (c : simplicialRightCone K ⟶
            pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex e.val.2))),
          IsColimitDiagram c →
          IsLimitDiagram
            (oppositeCoconeDiagram c ≫ (opEdgeSrcIso p e.property).hom ≫ t.diagram ≫
              (opEdgeTgtIso p e.property).inv) := by
    intro eOp
    obtain ⟨t⟩ := RelativeColimitEdgeTransport.nonempty_transport hqLoc eOp
      (𝟙 (RelativeColimitEdgeTransport.endpointFiber q eOp 1))
    let Fβ := pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex e.val.2))
    let Fα := pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex e.val.1))
    let : Fβ.Quasicategory := (hp.fiberTopos (nerveVertex e.val.2)).quasicategory
    let : Fα.Quasicategory := (hp.fiberTopos (nerveVertex e.val.1)).quasicategory
    let : Fβ.op.Quasicategory := quasicategory_op
    let : Fα.op.Quasicategory := quasicategory_op
    let eSrc := opEdgeSrcIso p e.property
    let eTgt := opEdgeTgtIso p e.property
    -- `t.diagram` has a right adjoint (since `pullback.snd q eOp` is both Cartesian and coCartesian).
    let pe := pullback.snd q eOp
    have hpeCart : IsCartesianFibration pe :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q eOp) hqCart
    have hpeCoc : IsCocartesianFibration pe :=
      (isCocartesianFibration_iff_shared _).2
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
          (IsPullback.of_hasPullback q eOp) ((isCocartesianFibration_iff_shared q).1 hqCoc))
    let GOp : Fβ.op ⟶ Fα.op := eSrc.hom ≫ t.diagram ≫ eTgt.inv
    let G : Fβ ⟶ Fα := SSet.opEquivalence.fullyFaithfulFunctor.preimage GOp
    have hGOp : SSet.opFunctor.map G = GOp := SSet.opEquivalence.fullyFaithfulFunctor.map_preimage GOp
    have hGHasLeft : ∃ F : Fα ⟶ Fβ, IsQuasicategoryLeftAdjoint F G := by
      -- Build the interval correspondence for `pe` with source `Fβ.op` and target `Fα.op`.
      let i0 : correspondenceFiber pe 0 ≅ Fβ.op :=
        (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦ pullback pe g) (by
          change SSet.const (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1]
          rw [Category.comp_id, stdSimplex.δ_one_eq_const]))).trans
          (RelativeColimitEdgeTransport.edgeEndpointFiberIso q eOp 1) ≪≫ eSrc.symm
      let i1 : correspondenceFiber pe 1 ≅ Fα.op :=
        (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦ pullback pe g) (by
          change SSet.const (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1]
          rw [Category.comp_id, stdSimplex.δ_zero_eq_const]))).trans
          (RelativeColimitEdgeTransport.edgeEndpointFiberIso q eOp 0) ≪≫ eTgt.symm
      let M : IntervalCorrespondence Fβ.op Fα.op :=
        { total := pullback q eOp
          projection := pe
          source := i0.inv
          target := i1.inv
          sourceEquivalence := SSet.categoricalEquivalence_of_rlp_monomorphisms
            (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso i0.inv)
          targetEquivalence := SSet.categoricalEquivalence_of_rlp_monomorphisms
            (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso i1.inv) }
      have hLeft : M.IsAssociatedLeft GOp := by
        let sec : Fβ.op ⟶ sectionSpace pe (𝟙 (Δ[1] : SSet.{u + 1})) :=
          eSrc.hom ≫ t.val ≫ (RelativeColimitEdgeTransport.edgeSections q eOp).ι
        let cyl : Fβ.op ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback q eOp :=
          (β_ Fβ.op (Δ[1] : SSet.{u + 1})).hom ≫ (sectionSpaceHomEquiv pe (𝟙 _) Fβ.op sec).val
        refine ⟨{
          hom := cyl
          over := by
            dsimp only [cyl]
            rw [Category.assoc, (sectionSpaceHomEquiv pe (𝟙 _) Fβ.op sec).property,
              Category.comp_id, braiding_hom_fst]
          atSource := by
            change IntervalCorrespondence.intervalFace Fβ.op 0 ≫ cyl =
              i0.inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 0))
            have h0 := LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 1 sec
            have ht0 : sec ≫ LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 1 ≫
                (RelativeColimitEdgeTransport.edgeEndpointFiberIso q eOp 1).hom = eSrc.hom := by
              have hsrc := t.property
              dsimp only [RelativeColimitEdgeTransport.source,
                LeanFormalizations.Quasicategories.cocartesianEdgeSectionSource] at hsrc
              dsimp only [sec]
              rw [Category.assoc, Category.assoc, ← Category.assoc t.val,
                show (t.val ≫ (RelativeColimitEdgeTransport.edgeSections q eOp).ι) ≫
                    LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 1 ≫
                    (RelativeColimitEdgeTransport.edgeEndpointFiberIso q eOp 1).hom = 𝟙 _ by
                  simpa only [Category.assoc] using hsrc,
                Category.comp_id]
            dsimp only [cyl, i0]
            rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc, Category.assoc,
              show (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦ pullback pe g) (by
                  change SSet.const (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1]
                  rw [Category.comp_id, stdSimplex.δ_one_eq_const]))).inv ≫
                  pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
                  pullback.fst pe (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1]) from
                pullback_fst_eqToIso pe (by
                  change stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1}) = SSet.const (stdSimplex.obj₀Equiv.symm 0)
                  rw [Category.comp_id, stdSimplex.δ_one_eq_const]),
              ← ht0, Category.assoc sec, Category.assoc (LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 1),
              Iso.hom_inv_id_assoc, h0,
              ← Category.assoc (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Fβ.op)),
              ← Category.assoc]
            refine congrArg (· ≫ (sectionSpaceHomEquiv pe (𝟙 _) Fβ.op sec).val) ?_
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
          atTarget := by
            change IntervalCorrespondence.intervalFace Fβ.op 1 ≫ cyl =
              GOp ≫ i1.inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1))
            have h1 := LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 0 sec
            dsimp only [cyl, GOp, RelativeColimitEdgeTransport.Transport.diagram,
              RelativeColimitEdgeTransport.target, i1]
            rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc, Category.assoc,
              Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
              show (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦ pullback pe g) (by
                  change SSet.const (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1]
                  rw [Category.comp_id, stdSimplex.δ_zero_eq_const]))).inv ≫
                  pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
                  pullback.fst pe (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1]) from
                pullback_fst_eqToIso pe (by
                  change stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1}) = SSet.const (stdSimplex.obj₀Equiv.symm 1)
                  rw [Category.comp_id, stdSimplex.δ_zero_eq_const]),
              Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
            have hRhs : eSrc.hom ≫ t.val ≫ (RelativeColimitEdgeTransport.edgeSections q eOp).ι ≫
                LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 0 ≫
                pullback.fst pe (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _) =
                sec ≫ LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 0 ≫
                pullback.fst pe (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _) := by
              dsimp only [sec]; simp only [Category.assoc]
            rw [hRhs, h1, ← Category.assoc (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Fβ.op)),
              ← Category.assoc]
            refine congrArg (· ≫ (sectionSpaceHomEquiv pe (𝟙 _) Fβ.op sec).val) ?_
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const] },
          fun x ↦ ?_⟩
        have hCocEdge := (LeanFormalizations.Quasicategories.mem_cocartesianEdgeSections_obj_zero pe (𝟙 _)
          ((eSrc.hom ≫ t.val).app (op ⦋0⦌) x).val).1 ((eSrc.hom ≫ t.val).app (op ⦋0⦌) x).property
        have hEq : IntervalCorrespondence.intervalEdge x ≫ cyl =
            LeanFormalizations.Quasicategories.sectionEdge pe (𝟙 _) ((eSrc.hom ≫ t.val).app (op ⦋0⦌) x).val := by
          dsimp only [cyl, sec]
          rw [show ((eSrc.hom ≫ t.val).app (op ⦋0⦌) x).val = sec.app (op ⦋0⦌) x from rfl,
            LeanFormalizations.Quasicategories.sectionEdge_vertex pe (𝟙 _) sec x,
            ← Category.assoc]
          refine congrArg (· ≫ (sectionSpaceHomEquiv pe (𝟙 _) Fβ.op sec).val) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
        rw [hEq]
        exact (isCocartesianEdge_iff_shared pe _).2 hCocEdge
      obtain ⟨FOp, hRight⟩ := M.exists_isAssociatedRight hpeCart
      let F : Fα ⟶ Fβ := SSet.opEquivalence.fullyFaithfulFunctor.preimage FOp
      have hFOp : SSet.opFunctor.map F = FOp := SSet.opEquivalence.fullyFaithfulFunctor.map_preimage FOp
      have hAdjOp : IsQuasicategoryLeftAdjoint GOp FOp :=
        ⟨{ toIntervalCorrespondence := M
           sourceQuasicategory := inferInstance
           targetQuasicategory := inferInstance
           cartesian := hpeCart
           cocartesian := hpeCoc }, hLeft, hRight⟩
      exact ⟨F, isQuasicategoryLeftAdjoint_of_op_rev (hGOp.symm ▸ hFOp.symm ▸ hAdjOp)⟩
    obtain ⟨F, hFG⟩ := hGHasLeft
    obtain ⟨τe, hGCont⟩ := IsInfinityTopos.exists_isKappaContinuousOfSize_rightAdjoint
      (hp.fiberTopos (nerveVertex e.val.2)) (hp.fiberTopos (nerveVertex e.val.1)) hFG
    refine ⟨t, τe, hGCont.isRegular, fun K _ hK c hc ↦ ?_⟩
    have hcG : IsColimitDiagram (c ≫ G) := hGCont.preserves_colimit hK c hc
    have hLim := (isColimitDiagram_iff_isLimitDiagram_opposite (c ≫ G)).1 hcG
    change IsLimitDiagram (oppositeCoconeDiagram c ≫ GOp)
    rw [← hGOp]
    simpa only [oppositeCoconeDiagram, SSet.opFunctor.map_comp, Category.assoc] using hLim
  choose tEdge τEdge hτEdgeReg hτEdgePres using hEdgeAcc
  -- Bound the nondegenerate simplices of `nerve A` in `Cardinal.{u}`.
  have hNerveSmall : FunctorToTypes.Small.{u} (nerve A) := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      refine small_of_injective (β := Fin (n + 1) → Shrink.{u} A)
        (f := fun z i ↦ equivShrink.{u} A (z.obj i)) fun z₁ z₂ h ↦ ?_
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact (equivShrink.{u} A).injective (congrFun h i)
  let AllSimp := Σ n : ℕ, (nerve A) _⦋n⦌
  let : Small.{u} AllSimp := inferInstance
  let τ : Cardinal.{u} := Order.succ (max Cardinal.aleph0
    (max (Cardinal.mk (Shrink.{u} AllSimp))
      (max (⨆ α : A, κfib α) (⨆ e : EdgeIdx, τEdge e))))
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκFibLe (α : A) : κfib α ≤ τ :=
    (le_ciSup (Cardinal.bddAbove_of_small) α).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ _))))
  have hτEdgeLe (e : EdgeIdx) : τEdge e ≤ τ :=
    (le_ciSup (Cardinal.bddAbove_of_small) e).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ _))))
  have hAllSimpLt : HasCardinalLT AllSimp τ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} AllSimp), hasCardinalLT_iff_cardinal_mk_lt]
    exact ((le_max_left _ _).trans (le_max_right Cardinal.aleph0 _)).trans_lt (Order.lt_succ _)
  -- Now prove `IsKappaContinuousOfSize (L ≫ CB.ι) τ` via `L ≫ CB.ι = φB ≫ R`.
  refine ⟨τ, ?_⟩
  rw [hLι]
  refine ⟨inferInstance, inferInstance, hτReg,
    fun _ d ↦ admitsSmallColimits_sectionSpace hp d, fun {K} _ hK c hc ↦ ?_⟩
  let : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 1}).obj K) := ‹FunctorToTypes.Small.{u} K›
  -- Step 1: `c ≫ φB` is a colimit diagram in `Csub` (colimits in both section spaces are fiberwise).
  let pB := pullback.snd p ιB
  have hpB : IsToposFibration.{u, u + 1} pB := hp.pullback ιB
  let : InnerFibration pB := hpB.isCartesian.innerFibration
  let : (sectionSpace pB (𝟙 (fullSubcategory (nerve A) P : SSet.{u + 1}))).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration pB _
  -- Step 2: Check `IsColimitDiagram (c ≫ φB ≫ R)` fiberwise at every `α : A` (HTT 5.1.2.2).
  refine (IsCartesianFibration.isColimitDiagram_sectionSpace_iff p hp.isCartesian (c ≫ φB ≫ R)
    fun s ↦ by
      let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)).Quasicategory :=
        (hp.fiberTopos s).quasicategory
      obtain ⟨c', hc'Base, hc'Col⟩ :=
        HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} (hp.fiberTopos s)
          (simplicialRightConeDiagram.app K ≫ (c ≫ φB ≫ R) ≫ strictFiberSectionEvaluation p s)
      exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c', hc'Base⟩,
        (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hc'Col)⟩).2
    fun v ↦ ?_
  obtain ⟨α, rfl⟩ := nerveVertex_surjective v
  let Fα := pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))
  let : Fα.Quasicategory := (hp.fiberTopos (nerveVertex α)).quasicategory
  let : Fα.op.Quasicategory := quasicategory_op
  let M := rightCommaLink P (nerveVertex α)
  let : Small.{u} (UpperIn B α) := small_of_injective Subtype.val_injective
  have hMSmall : FunctorToTypes.Small.{u} M := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      refine small_of_injective (β := Fin (n + 1) → Shrink.{u} (UpperIn B α))
        (f := fun z i ↦ equivShrink.{u} (UpperIn B α)
          (((rightCommaLinkIso B α).hom.app (op ⦋n⦌) z).obj i)) fun z₁ z₂ h ↦ ?_
      apply ((rightCommaLinkIso B α).app (op ⦋n⦌)).toEquiv.injective
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact (equivShrink.{u} (UpperIn B α)).injective (congrFun h i)
  have hMNLt : HasCardinalLT M.N τ := by
    let fIncl : M ⟶ nerve A :=
      coLinkProjection ιB (SSet.yonedaEquiv.symm (nerveVertex α)) ≫ ιB
    have hfEq : fIncl = (rightCommaLinkIso B α).hom ≫
        nerveMap (show Monotone (fun β : UpperIn B α ↦ β.val) from fun _ _ h ↦ h).functor :=
      (Iso.inv_comp_eq _).1 (rightCommaLinkIso_inv_proj B α)
    have hfInj (n : ℕ) : Function.Injective (fIncl.app (op ⦋n⦌)) := by
      intro x y hxy
      rw [hfEq] at hxy
      apply ((rightCommaLinkIso B α).app (op ⦋n⦌)).toEquiv.injective
      refine ComposableArrows.ext (fun i ↦ Subtype.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact congrArg (fun w : ComposableArrows A _ ↦ w.obj i) hxy
    refine hAllSimpLt.of_injective (fun z : M.N ↦ (⟨z.dim, fIncl.app (op ⦋z.dim⦌) z.simplex⟩ : AllSimp)) ?_
    have hS : ∀ {a b : Σ n : ℕ, M _⦋n⦌}, (⟨a.1, fIncl.app (op ⦋a.1⦌) a.2⟩ : AllSimp) =
        ⟨b.1, fIncl.app (op ⦋b.1⦌) b.2⟩ → a = b := by
      rintro ⟨da, a0⟩ ⟨db, b0⟩ h
      have hd : da = db := congrArg Sigma.fst h
      subst hd
      exact congrArg (Sigma.mk da) (hfInj da (eq_of_heq (Sigma.mk.inj h).2))
    intro x y hxy
    rw [SSet.N.ext_iff]
    exact congrArg (fun p : Σ n : ℕ, M _⦋n⦌ ↦ (SSet.S.mk p.2 : M.S))
      (hS (a := ⟨x.dim, x.simplex⟩) (b := ⟨y.dim, y.simplex⟩) hxy)
  -- Build the cone family `G : (Δ[0] ⋆ M) ⊗ K▷ ⟶ X` and its opposite `GOp : (M.op ⋆ Δ[0]) ⊗ (K▷).op ⟶ X.op`.
  let fam : nerve A ⊗ simplicialRightCone K ⟶ X :=
    (sectionSpaceHomEquiv p (𝟙 (nerve A)) (simplicialRightCone K) (c ≫ φB ≫ R)).val
  have hfamBase : fam ≫ p = fst (nerve A) (simplicialRightCone K) := by
    simpa only [Category.comp_id] using
      (sectionSpaceHomEquiv p (𝟙 (nerve A)) (simplicialRightCone K) (c ≫ φB ≫ R)).property
  let G : simplicialLeftCone M ⊗ simplicialRightCone K ⟶ X :=
    (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)) ▷ simplicialRightCone K) ≫ fam
  have hGBase : G ≫ p = fst (simplicialLeftCone M) (simplicialRightCone K) ≫
      coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)) := by
    dsimp only [G]
    rw [Category.assoc, hfamBase]
    exact whiskerRight_fst _ _
  let Lcone := simplicialJoin M.op (Δ[0] : SSet.{u + 1})
  let T := (simplicialRightCone K).op
  let eL : Lcone ≅ (simplicialLeftCone M).op := (simplicialLeftConeOpIso M).symm
  let eProd : Lcone ⊗ T ≅ (simplicialLeftCone M ⊗ simplicialRightCone K).op :=
    MonoidalCategory.tensorIso eL (Iso.refl T) ≪≫
      Functor.Monoidal.μIso SSet.opFunctor (simplicialLeftCone M) (simplicialRightCone K)
  let GOp : Lcone ⊗ T ⟶ X.op := eProd.hom ≫ SSet.opFunctor.map G
  have hGOpBase : GOp ≫ q =
      fst Lcone T ≫ eL.hom ≫ SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) := by
    dsimp only [GOp, q, eProd]
    rw [Iso.trans_hom, Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp, hGBase,
      SSet.opFunctor.map_comp, ← Category.assoc (Functor.Monoidal.μIso _ _ _).hom,
      show (Functor.Monoidal.μIso SSet.opFunctor (simplicialLeftCone M) (simplicialRightCone K)).hom ≫
          SSet.opFunctor.map (fst (simplicialLeftCone M) (simplicialRightCone K)) =
          fst (simplicialLeftCone M).op T from by
        ext d ⟨x, y⟩; rfl]
    simp [MonoidalCategory.tensorIso]
  -- Transport `GOp` to the strict fiber over `op (nerveVertex α)` using `apexCylinder M.op`.
  let Fbase : (Δ[1] : SSet.{u + 1}) ⊗ (Lcone ⊗ T) ⟶ (nerve A).op :=
    (α_ (Δ[1] : SSet.{u + 1}) Lcone T).inv ≫
      (HigherToposTheory.apexCylinder M.op ▷ T) ≫ GOp ≫ q
  have hFbase0 : leftCylinderEndpoint 0 (Lcone ⊗ T) ≫ Fbase = GOp ≫ q := by
    dsimp only [Fbase]
    have h1 : leftCylinderEndpoint 0 (Lcone ⊗ T) ≫ (α_ (Δ[1] : SSet.{u + 1}) Lcone T).inv =
        leftCylinderEndpoint 0 Lcone ▷ T := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [leftCylinderEndpoint, SSet.comp_const]
        · simp [leftCylinderEndpoint]
      · simp [leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc, h1, ← MonoidalCategory.comp_whiskerRight]
    dsimp only [Lcone]
    rw [HigherToposTheory.apexCylinder_initial, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  obtain ⟨HOp, hHOp0, hHOpBase, hHOpCoc⟩ :=
    MarkedSSet.exists_cocartesian_lift_leftCylinder hqCoc GOp Fbase (by
      rw [← hFbase0]
      simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const])
  have hHOp0' : leftCylinderEndpoint 0 (Lcone ⊗ T) ≫ HOp = GOp := by
    simpa only [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const] using hHOp0
  -- Endpoint `1` of `HOp` lands strictly in `pullback q (const (op (nerveVertex α))) ≅ Fα.op`.
  have hApexVal : simplicialRightConePoint.app M.op ≫ eL.hom ≫
      SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) =
      SSet.const (opObjEquiv.symm (nerveVertex α)) := by
    have hInl : simplicialRightConePoint.app M.op ≫ eL.hom =
        (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
          SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) M) := by
      dsimp only [eL, simplicialLeftConeOpIso]
      rw [Iso.symm_hom, Iso.comp_inv_eq, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
        Iso.prod_hom, Iso.refl_hom]
      change LeanFormalizations.Quasicategories.simplicialJoinInr M.op Δ[0] =
        ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
          SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] M)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso Δ[0] M).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 M.op ×ₘ (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).hom)
      rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
        LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [← Category.assoc, hInl, Category.assoc, ← SSet.opFunctor.map_comp, coLinkEvaluation_inl]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, LeanFormalizations.Quasicategories.yonedaEquiv_map_op,
      Equiv.apply_symm_apply]
  have hHOp1Base : (leftCylinderEndpoint 1 (Lcone ⊗ T) ≫ HOp) ≫ q =
      stdSimplex.isTerminalObj₀.from (Lcone ⊗ T) ≫ SSet.const (opObjEquiv.symm (nerveVertex α)) := by
    rw [Category.assoc, hHOpBase]
    dsimp only [Fbase]
    have h1 : leftCylinderEndpoint 1 (Lcone ⊗ T) ≫ (α_ (Δ[1] : SSet.{u + 1}) Lcone T).inv =
        leftCylinderEndpoint 1 Lcone ▷ T := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [leftCylinderEndpoint, SSet.comp_const]
        · simp [leftCylinderEndpoint]
      · simp [leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc, h1, ← MonoidalCategory.comp_whiskerRight]
    dsimp only [Lcone]
    rw [HigherToposTheory.apexCylinder_terminal,
      show GOp ≫ q = fst Lcone T ≫ eL.hom ≫
        SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) from hGOpBase,
      ← Category.assoc, whiskerRight_fst, Category.assoc, Category.assoc]
    change fst Lcone T ≫ stdSimplex.isTerminalObj₀.from Lcone ≫
        (simplicialRightConePoint.app M.op ≫ eL.hom ≫
          SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)))) = _
    rw [hApexVal, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  let GOp1Fib : Lcone ⊗ T ⟶ pullback q (SSet.const (X := (Δ[0] : SSet.{u + 1})) (opObjEquiv.symm (nerveVertex α))) :=
    pullback.lift (leftCylinderEndpoint 1 (Lcone ⊗ T) ≫ HOp) (stdSimplex.isTerminalObj₀.from _) hHOp1Base
  let GOp1 : Lcone ⊗ T ⟶ Fα.op := GOp1Fib ≫ (opFiberIsoDirect p (nerveVertex α)).inv
  let G0 : simplicialLeftCone M ⊗ simplicialRightCone K ⟶ Fα :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage (eProd.inv ≫ GOp1)
  have hG0Op : SSet.opFunctor.map G0 = eProd.inv ≫ GOp1 :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
  let q0 : simplicialLeftCone M ⟶ (ihom (simplicialRightCone K)).obj Fα :=
    curry ((β_ (simplicialRightCone K) (simplicialLeftCone M)).hom ≫ G0)
  -- Helper: check the 3 hypotheses of `isColimitDiagram_vertex_of_isLimitDiagram_of_presentation` on `q0`.
  have hq0Lim (x : (simplicialRightCone K) _⦋0⦌) : IsLimitDiagram (q0 ≫ evalAtVertex x Fα) := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite]
    -- Show `oppositeLimitConeDiagram (q0 ≫ evalAtVertex x Fα)` equals `Lcone ⟶ Fα.op` at `op x`.
    have hSliceEq : oppositeLimitConeDiagram (q0 ≫ evalAtVertex x Fα) =
        lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x)) ≫ GOp1 := by
      dsimp only [oppositeLimitConeDiagram, q0]
      rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
      have hLift : lift (SSet.const x) (𝟙 (simplicialLeftCone M)) ≫
          (β_ (simplicialRightCone K) (simplicialLeftCone M)).hom =
          lift (𝟙 (simplicialLeftCone M)) (SSet.const x) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hLift, SSet.opFunctor.map_comp, hG0Op, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ GOp1) ?_
      rw [Iso.comp_inv_eq, opFunctor_map_lift_const_right]
      dsimp only [eProd, eL]
      rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ (Functor.Monoidal.μIso SSet.opFunctor _ _).hom) ?_
      apply CartesianMonoidalCategory.hom_ext
      · ext d z; rfl
      · ext d z; rfl
    rw [hSliceEq]
    dsimp only [GOp1]
    rw [← Category.assoc]
    let : (pullback q (SSet.const (X := (Δ[0] : SSet.{u + 1})) (opObjEquiv.symm (nerveVertex α)))).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd q _)
    refine (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (opFiberIsoDirect p (nerveVertex α)).inv) _).2 ?_
    refine isColimitDiagram_of_isRelativeColimitDiagram_fiber hqCoc _ ?_
    -- Use HTT Proposition 4.3.1.9 on the `q`-coCartesian homotopy `HOp(-, -, op x)`.
    let hxHom : (Δ[1] : SSet.{u + 1}) ⊗ Lcone ⟶ X.op :=
      ((Δ[1] : SSet.{u + 1}) ◁ lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x))) ≫ HOp
    have hxCoc : ∀ v : Lcone _⦋0⦌,
        IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const v) ≫ hxHom) := by
      intro v
      dsimp only [hxHom]
      rw [← Category.assoc, lift_whiskerLeft]
      have h1 : SSet.const (X := (Δ[1] : SSet.{u + 1})) v ≫
          lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x)) =
          SSet.const (v, opObjEquiv.symm x) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id]; rfl
        · rw [Category.assoc, lift_snd, SSet.comp_const]; rfl
      rw [h1]
      exact hHOpCoc (v, opObjEquiv.symm x)
    have hxDeg : ∃ w : (nerve A).op _⦋0⦌,
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
          simplicialRightConePoint.app M.op) ≫ hxHom ≫ q = SSet.const w := by
      refine ⟨opObjEquiv.symm (nerveVertex α), ?_⟩
      dsimp only [hxHom]
      rw [Category.assoc, hHOpBase]
      dsimp only [Fbase]
      rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft]
      have hA : (lift (𝟙 (Δ[1] : SSet.{u + 1}))
          ((stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialRightConePoint.app M.op) ≫
            lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x))) ≫
          (α_ Δ[1] Lcone T).inv) ≫ (HigherToposTheory.apexCylinder M.op ▷ T) =
          lift (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialRightConePoint.app M.op) ≫
            HigherToposTheory.apexCylinder M.op)
            (SSet.const (opObjEquiv.symm x)) := by
        apply CartesianMonoidalCategory.hom_ext
        · ext d z; rfl
        · ext d z; rfl
      rw [← Category.assoc _ (HigherToposTheory.apexCylinder M.op ▷ T), hA,
        Category.assoc, show eProd.hom ≫ SSet.opFunctor.map G ≫ q =
          fst Lcone T ≫ eL.hom ≫ SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) from by
          rw [← Category.assoc]; exact hGOpBase,
        ← Category.assoc, lift_fst]
      have hAp : lift (𝟙 (Δ[1] : SSet.{u + 1}))
          (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ simplicialRightConePoint.app M.op) ≫
          HigherToposTheory.apexCylinder M.op =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ simplicialRightConePoint.app M.op := by
        have hL : lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ simplicialRightConePoint.app M.op) =
            lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
              (Δ[1] ◁ simplicialRightConePoint.app M.op) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hL, Category.assoc]
        dsimp only [simplicialRightConePoint]
        rw [HigherToposTheory.apexCylinder_apex, ← Category.assoc]
        exact congrArg (· ≫ LeanFormalizations.Quasicategories.simplicialJoinInr M.op Δ[0])
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hAp, Category.assoc, hApexVal, SSet.comp_const]
    -- Show endpoint 1 of `hxHom` is `lift (𝟙 Lcone) (const (op x)) ≫ GOp1Fib ≫ pullback.fst`.
    have hx1 : lift (stdSimplex.isTerminalObj₀.from Lcone ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 Lcone) ≫ hxHom =
        (lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x)) ≫ GOp1Fib) ≫ pullback.fst q _ := by
      dsimp only [hxHom, GOp1Fib]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ HOp) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, leftCylinderEndpoint,
          lift_fst, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, Category.assoc,
          leftCylinderEndpoint, lift_snd, Category.comp_id]
    -- Show endpoint 0 of `hxHom` is a `q`-relative colimit (since `(c ≫ φB ≫ R)(x) ∈ CB`!).
    have hx0Rel : HigherToposTheory.IsRelativeColimitDiagram q
        (lift (stdSimplex.isTerminalObj₀.from Lcone ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 Lcone) ≫ hxHom) := by
      have hx0 : lift (stdSimplex.isTerminalObj₀.from Lcone ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 Lcone) ≫ hxHom =
          lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x)) ≫ GOp := by
        dsimp only [hxHom]
        rw [← Category.assoc, show lift (stdSimplex.isTerminalObj₀.from Lcone ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 Lcone) ≫
            (Δ[1] ◁ lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x))) =
            lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x)) ≫ leftCylinderEndpoint 0 (Lcone ⊗ T) by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, leftCylinderEndpoint,
              lift_fst, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
          · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, Category.assoc,
              leftCylinderEndpoint, lift_snd, Category.comp_id],
          Category.assoc, hHOp0']
      rw [hx0]
      have hMemCB : pointwiseRightKanObjects p B
          (HomotopyCategory.mk ((c ≫ φB ≫ R).app (op ⦋0⦌) x)) := by
        have hLMem := (mem_fullSubcategory_obj_zero (pointwiseRightKanObjects p B) _).1
          ((c ≫ L).app (op ⦋0⦌) x).property
        have hEqV : ((c ≫ L) ≫ CB.ι).app (op ⦋0⦌) x = (c ≫ φB ≫ R).app (op ⦋0⦌) x := by
          rw [Category.assoc, hLι]
        rwa [← hEqV]
      have hRelLim := ((pointwiseRightKanObjects_mk p B _).1 hMemCB).pointwise (nerveVertex α)
      have hRelCol := (isRelativeColimitDiagram_iff_pointwise _ _).2
        ((isRelativeLimitDiagram_iff_oppositeRightCommaCone P p _).1 hRelLim)
      -- Match `lift (𝟙 Lcone) (const (op x)) ≫ GOp` with `oppositeRightCommaCone ...` via `oppositeRightCommaLinkIso`.
      let eOpCone : Lcone ≅
          simplicialRightCone (commaLink (oppositeObjectProperty P) (opObjEquiv.symm (nerveVertex α))) :=
        simplicialRightConeFunctor.mapIso (oppositeRightCommaLinkIso P (nerveVertex α))
      have hConeEq : lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x)) ≫ GOp =
          eOpCone.hom ≫ oppositeRightCommaCone P
            (inducedRightCommaCone P
              (strictSectionVertexEquiv p (𝟙 (nerve A)) ((c ≫ φB ≫ R).app (op ⦋0⦌) x)).val
              (nerveVertex α)) := by
        dsimp only [GOp, G, oppositeRightCommaCone, inducedRightCommaCone, eOpCone, eProd, eL]
        rw [oppositeRightCommaConeIso, Iso.trans_inv, Iso.trans_hom, Category.assoc, Category.assoc,
          Iso.hom_inv_id_assoc]
        have hSecX : lift (𝟙 (nerve A)) (SSet.const x) ≫ fam =
            (strictSectionVertexEquiv p (𝟙 (nerve A)) ((c ≫ φB ≫ R).app (op ⦋0⦌) x)).val := by
          dsimp only [fam]
          rw [strictSectionVertexEquiv_parameter p (𝟙 (nerve A)) (c ≫ φB ≫ R) x,
            sectionSpaceParameterFamily_eq, ← Category.assoc (lift (SSet.const x) (𝟙 (nerve A)))]
          refine congrArg (· ≫ (sectionSpaceHomEquiv p (𝟙 (nerve A)) (simplicialRightCone K) (c ≫ φB ≫ R)).val) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← hSecX, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]
        simp only [← Category.assoc]
        refine congrArg (· ≫ SSet.opFunctor.map fam) ?_
        have hμNat : (Functor.Monoidal.μIso SSet.opFunctor (simplicialLeftCone M) (simplicialRightCone K)).hom ≫
            SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)) ▷ simplicialRightCone K) =
            (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) ▷ T) ≫
            (Functor.Monoidal.μIso SSet.opFunctor (nerve A) (simplicialRightCone K)).hom := by
          ext d ⟨a, b⟩; rfl
        rw [opFunctor_map_lift_const_right,
          Category.assoc (lift (𝟙 Lcone) (SSet.const (opObjEquiv.symm x)) ≫
            ((simplicialLeftConeOpIso M).symm ⊗ᵢ Iso.refl T).hom), hμNat]
        simp only [← Category.assoc]
        refine congrArg (· ≫ (Functor.Monoidal.μIso SSet.opFunctor (nerve A) (simplicialRightCone K)).hom) ?_
        apply CartesianMonoidalCategory.hom_ext
        · ext d z; rfl
        · ext d z; rfl
      rw [hConeEq]
      exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
        q (isCofinal_of_isIso (oppositeRightCommaLinkIso P (nerveVertex α)).hom) _).1 hRelCol
    rw [← hx1]
    exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy
      q hxHom hxCoc hxDeg).1 hx0Rel
  have hq0Base (m : M _⦋0⦌) :
      IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K) Fα).symm
        (q0.app (op ⦋0⦌) (leftConeBaseVertex m))) := by
    let β : A := ((coLinkProjection ιB (SSet.yonedaEquiv.symm (nerveVertex α)) ≫ ιB).app (op ⦋0⦌) m).obj 0
    have hαβ : α ≤ β := ((rightCommaLinkIso B α).hom.app (op ⦋0⦌) m).obj 0 |>.property.2
    let eIdx : EdgeIdx := ⟨(α, β), hαβ⟩
    let eOp : (Δ[1] : SSet.{u + 1}) ⟶ (nerve A).op :=
      LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hαβ)
    have hmEval : (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)))).app (op ⦋0⦌)
        ((simplicialLeftConeOpIso M).inv.app (op ⦋0⦌)
          ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) =
        opObjEquiv.symm (nerveVertex β) := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialLeftConeOpIso_inv_diagram M) (op ⦋0⦌)) (opObjEquiv.symm m)
      change (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)))).app (op ⦋0⦌)
        (((simplicialRightConeDiagram.app M.op ≫ (simplicialLeftConeOpIso M).inv).app (op ⦋0⦌)) (opObjEquiv.symm m)) = _
      rw [h1]
      change opObjEquiv.symm (((LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) M ≫
        coLinkEvaluation ιB _).app (op ⦋0⦌)) m) = _
      have hInr := congrArg (fun f : M ⟶ nerve A ↦ opObjEquiv.symm (f.app (op ⦋0⦌) m))
        (coLinkEvaluation_inr ιB (SSet.yonedaEquiv.symm (nerveVertex α)))
      refine hInr.trans (congrArg opObjEquiv.symm ?_)
      exact ComposableArrows.ext₀ rfl
    -- The `m`-slice of `HOp` is a `q`-coCartesian cylinder over `eOp` from `c ≫ ev_β` to `q0(m)`.
    let hmCyl : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ X.op :=
      ((Δ[1] : SSet.{u + 1}) ◁ lift (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌)
        (opObjEquiv.symm m))) (𝟙 T)) ≫ HOp
    have hmBase : hmCyl ≫ q = fst (Δ[1] : SSet.{u + 1}) T ≫ eOp := by
      dsimp only [hmCyl]
      rw [Category.assoc, hHOpBase]
      dsimp only [Fbase]
      have h1 : (Δ[1] ◁ lift (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) (𝟙 T)) ≫
          (α_ Δ[1] Lcone T).inv ≫ (HigherToposTheory.apexCylinder M.op ▷ T) ≫ GOp ≫ q =
          fst (Δ[1] : SSet.{u + 1}) T ≫
            lift (𝟙 Δ[1]) (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) ≫
              HigherToposTheory.apexCylinder M.op ≫ eL.hom ≫
                SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) := by
        rw [hGOpBase, ← Category.assoc (HigherToposTheory.apexCylinder M.op ▷ T),
          whiskerRight_fst]
        simp only [← Category.assoc]
        refine congrArg (· ≫ SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)))) ?_
        refine congrArg (· ≫ eL.hom) ?_
        refine congrArg (· ≫ HigherToposTheory.apexCylinder M.op) ?_
        apply CartesianMonoidalCategory.hom_ext
        · ext d z; rfl
        · ext d z; rfl
      rw [h1]
      congr 1
      -- Compare two edges `Δ[1] ⟶ (nerve A).op` via their endpoints `op β` and `op α`.
      apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom).1
      let eLhs : (Δ[1] : SSet.{u + 1}) ⟶ nerve A :=
        SSet.opEquivalence.fullyFaithfulFunctor.preimage
          ((SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫
            lift (𝟙 Δ[1]) (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) ≫
              HigherToposTheory.apexCylinder M.op ≫ eL.hom ≫
                SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))))
      suffices hEq : eLhs = posetEdge hαβ by
        have hMap : SSet.opFunctor.map eLhs = _ := SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
        rw [← hMap, hEq]
        dsimp only [eOp, LeanFormalizations.Quasicategories.opEdgeMap]
        rw [Iso.hom_inv_id_assoc]
      refine hom_nerve_poset_ext fun v ↦ ?_
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      have hMap : SSet.opFunctor.map eLhs = _ := SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
      fin_cases k
      · have hδ : SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫
            (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom =
            (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) := by
          apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv).1
          rw [Iso.inv_hom_id_assoc]
          apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
        have hEnd : stdSimplex.δ (0 : Fin 2) ≫
            lift (𝟙 Δ[1]) (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) ≫
            HigherToposTheory.apexCylinder M.op =
            simplicialRightConePoint.app M.op := by
          have hL : stdSimplex.δ (0 : Fin 2) ≫
              lift (𝟙 Δ[1]) (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) =
              SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m)) ≫
                leftCylinderEndpoint 1 Lcone := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, Category.comp_id, leftCylinderEndpoint,
                Category.assoc, lift_fst, SSet.comp_const, stdSimplex.δ_zero_eq_const]
            · rw [Category.assoc, lift_snd, SSet.comp_const, leftCylinderEndpoint,
                Category.assoc, lift_snd, Category.comp_id]
          rw [← Category.assoc, hL, Category.assoc]
          dsimp only [Lcone]
          rw [HigherToposTheory.apexCylinder_terminal, ← Category.assoc]
          exact (congrArg (· ≫ simplicialRightConePoint.app M.op)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.id_comp _)
        have hC := congrArg (SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫ ·) hMap
        rw [← SSet.opFunctor.map_comp, ← Category.assoc, hδ, Category.assoc,
          ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
          ← Category.assoc (stdSimplex.δ (0 : Fin 2) ≫ lift _ _),
          Category.assoc (stdSimplex.δ (0 : Fin 2)) (lift _ _) (HigherToposTheory.apexCylinder M.op),
          hEnd, hApexVal] at hC
        have hA := congrArg (fun g : (Δ[0] : SSet.{u + 1}).op ⟶ (nerve A).op ↦
          (opObjEquiv (g.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)))).obj 0) hC
        exact hA
      · have hδ : SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫
            (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom =
            (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).hom ≫ stdSimplex.δ (1 : Fin 2) := by
          apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv).1
          rw [Iso.inv_hom_id_assoc]
          apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
        have hEnd : stdSimplex.δ (1 : Fin 2) ≫
            lift (𝟙 Δ[1]) (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) ≫
            HigherToposTheory.apexCylinder M.op =
            SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m)) := by
          have hL : stdSimplex.δ (1 : Fin 2) ≫
              lift (𝟙 Δ[1]) (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) =
              SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m)) ≫
                leftCylinderEndpoint 0 Lcone := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, Category.comp_id, leftCylinderEndpoint,
                Category.assoc, lift_fst, SSet.comp_const, stdSimplex.δ_one_eq_const]
            · rw [Category.assoc, lift_snd, SSet.comp_const, leftCylinderEndpoint,
                Category.assoc, lift_snd, Category.comp_id]
          rw [← Category.assoc, hL, Category.assoc]
          dsimp only [Lcone]
          rw [HigherToposTheory.apexCylinder_initial, Category.comp_id]
        have hC := congrArg (SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ ·) hMap
        have hmEvalConst : SSet.const (X := (Δ[0] : SSet.{u + 1}))
            ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m)) ≫
            eL.hom ≫ SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) =
            SSet.const (opObjEquiv.symm (nerveVertex β)) := by
          rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const hmEval
        rw [← SSet.opFunctor.map_comp, ← Category.assoc, hδ, Category.assoc,
          ← Category.assoc (stdSimplex.δ (1 : Fin 2)),
          ← Category.assoc (stdSimplex.δ (1 : Fin 2) ≫ lift _ _),
          Category.assoc (stdSimplex.δ (1 : Fin 2)) (lift _ _) (HigherToposTheory.apexCylinder M.op),
          hEnd, hmEvalConst] at hC
        have hA := congrArg (fun g : (Δ[0] : SSet.{u + 1}).op ⟶ (nerve A).op ↦
          (opObjEquiv (g.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)))).obj 0) hC
        exact hA
    have hmCoc : ∀ t : T _⦋0⦌,
        IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const t) ≫ hmCyl) := by
      intro t
      dsimp only [hmCyl]
      rw [← Category.assoc, lift_whiskerLeft]
      have h1 : SSet.const (X := (Δ[1] : SSet.{u + 1})) t ≫
          lift (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) (𝟙 T) =
          SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m), t) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, SSet.comp_const]; rfl
        · rw [Category.assoc, lift_snd, Category.comp_id]; rfl
      rw [h1]
      exact hHOpCoc _
    -- Compare the endpoints of `hmCyl` with `c ≫ ev_β` and `q0(m)`.
    let Fβ := pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex β))
    let : Fβ.Quasicategory := (hp.fiberTopos (nerveVertex β)).quasicategory
    let cβ : simplicialRightCone K ⟶ Fβ := c ≫ strictFiberSectionEvaluation p (nerveVertex β)
    have hcβCol : IsColimitDiagram cβ :=
      (IsCartesianFibration.isColimitDiagram_sectionSpace_iff p hp.isCartesian c fun s ↦ by
        let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)).Quasicategory :=
          (hp.fiberTopos s).quasicategory
        obtain ⟨c', hc'Base, hc'Col⟩ :=
          HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} (hp.fiberTopos s)
            (simplicialRightConeDiagram.app K ≫ c ≫ strictFiberSectionEvaluation p s)
        exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c', hc'Base⟩,
          (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hc'Col)⟩).1
        hc (nerveVertex β)
    -- Apply `hτEdgePres eIdx` to `cβ` and transport along `hmCyl` via `areHomotopic_target_of_cocartesianCylinder`.
    have hcβLim := hτEdgePres eIdx K (IsKappaFiltered.of_le hK (hτEdgeReg eIdx) (hτEdgeLe eIdx)) cβ hcβCol
    -- Wait: `c ≫ φB ≫ R` evaluated at `β ∈ B` agrees strictly with `c ≫ ev_β` since `R ≫ φB = 𝟙`!
    have hRβ : (c ≫ φB ≫ R) ≫ strictFiberSectionEvaluation p (nerveVertex β) = cβ := by
      -- Since `β ∈ B`, `nerveVertex β` lies in `fullSubcategory (nerve A) P`, so `ev_β` factors through `φB`.
      let mB : (fullSubcategory (nerve A) P : SSet.{u + 1}) _⦋0⦌ :=
        (coLinkProjection ιB (SSet.yonedaEquiv.symm (nerveVertex α))).app (op ⦋0⦌) m
      have hmB : ιB.app (op ⦋0⦌) mB = nerveVertex β := by
        apply ComposableArrows.ext₀
        rfl
      apply pullback.hom_ext
      · dsimp only [cβ]
        rw [Category.assoc (c ≫ φB ≫ R), comp_strictFiberSectionEvaluation_fst,
          Category.assoc c, comp_strictFiberSectionEvaluation_fst]
        have hSec : (φB ≫ R) ≫ φB = φB := by rw [Category.assoc, hRSec, Category.comp_id φB]
        have hFam : (lift (SSet.const (nerveVertex β)) (𝟙 (simplicialRightCone K))) ≫
            (sectionSpaceHomEquiv p (𝟙 (nerve A)) (simplicialRightCone K) (c ≫ φB ≫ R)).val =
            (lift (SSet.const (nerveVertex β)) (𝟙 (simplicialRightCone K))) ≫
              (sectionSpaceHomEquiv p (𝟙 (nerve A)) (simplicialRightCone K) c).val := by
          have h1 : lift (SSet.const (nerveVertex β)) (𝟙 (simplicialRightCone K)) =
              lift (SSet.const mB) (𝟙 (simplicialRightCone K)) ≫ (ιB ▷ simplicialRightCone K) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, whiskerRight_fst, lift_fst, lift_fst_assoc, SSet.const_comp, hmB]
            · simp
          rw [h1, Category.assoc, Category.assoc, ← sectionSpaceHomEquiv_comp_restriction,
            ← sectionSpaceHomEquiv_comp_restriction, Category.assoc c, hSec]
        exact hFam
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let eSrc := opEdgeSrcIso p hαβ
    let eTgt := opEdgeTgtIso p hαβ
    let q0m : simplicialRightCone K ⟶ Fα :=
      (functionSpaceVertexEquiv (simplicialRightCone K) Fα).symm (q0.app (op ⦋0⦌) (leftConeBaseVertex m))
    have hHomT : AreHomotopic
        (SSet.opFunctor.map q0m ≫ eTgt.hom)
        ((SSet.opFunctor.map cβ ≫ eSrc.hom) ≫ (tEdge eIdx).diagram) := by
      refine areHomotopic_target_of_cocartesianCylinder hqCoc eOp hmCyl hmBase hmCoc
        (SSet.opFunctor.map cβ ≫ eSrc.hom) ?_
        (SSet.opFunctor.map q0m ≫ eTgt.hom) ?_ (tEdge eIdx)
      · rw [← hRβ]
        dsimp only [hmCyl, eSrc, opEdgeSrcIso]
        rw [Category.assoc, Iso.trans_hom, Category.assoc, Category.assoc (opFiberIsoDirect _ _).hom,
          pullback_fst_eqToIso q (opEdgeMap_posetEdge_δ_one hαβ).symm,
          opFiberIsoDirect_hom_fst, ← SSet.opFunctor.map_comp,
          ← Category.assoc c (φB ≫ R) (strictFiberSectionEvaluation p (nerveVertex β)),
          Category.assoc (c ≫ φB ≫ R), comp_strictFiberSectionEvaluation_fst]
        rw [← Category.assoc (leftCylinderEndpoint 0 T), leftCylinderEndpoint_natural',
          Category.assoc, hHOp0']
        dsimp only [GOp, G, eProd, eL]
        rw [Iso.trans_hom, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
          opFunctor_map_lift_const_left]
        simp only [← Category.assoc]
        refine congrArg (· ≫ SSet.opFunctor.map fam) ?_
        have hμNat : (Functor.Monoidal.μIso SSet.opFunctor (simplicialLeftCone M) (simplicialRightCone K)).hom ≫
            SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)) ▷ simplicialRightCone K) =
            (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) ▷ T) ≫
            (Functor.Monoidal.μIso SSet.opFunctor (nerve A) (simplicialRightCone K)).hom := by
          ext d ⟨a, b⟩; rfl
        rw [Category.assoc (lift (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) (𝟙 T) ≫
            ((simplicialLeftConeOpIso M).symm ⊗ᵢ Iso.refl T).hom), hμNat]
        simp only [← Category.assoc]
        refine congrArg (· ≫ (Functor.Monoidal.μIso SSet.opFunctor (nerve A) (simplicialRightCone K)).hom) ?_
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.assoc,
            show lift (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) (𝟙 T) ≫
                ((simplicialLeftConeOpIso M).symm ⊗ᵢ Iso.refl T).hom ≫
                (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) ▷ T) ≫
                fst (nerve A).op T =
              SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m)) ≫
                (simplicialLeftConeOpIso M).inv ≫
                SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) from by
              ext d z; rfl,
            ← Category.assoc, SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const hmEval.symm
        · ext d z; rfl
      · dsimp only [hmCyl, eTgt, opEdgeTgtIso, q0m, q0]
        rw [Category.assoc, Iso.trans_hom, Category.assoc,
          pullback_fst_eqToIso q (opEdgeMap_posetEdge_δ_zero hαβ).symm,
          opFiberIsoDirect_hom_fst, ← Category.assoc (leftCylinderEndpoint 1 T),
          leftCylinderEndpoint_natural', Category.assoc]
        have hFst : GOp1Fib ≫ pullback.fst q _ = leftCylinderEndpoint 1 (Lcone ⊗ T) ≫ HOp :=
          pullback.lift_fst _ _ _
        rw [← hFst, ← Category.assoc]
        have hG0m : SSet.opFunctor.map ((functionSpaceVertexEquiv (simplicialRightCone K) Fα).symm
            ((curry ((β_ (simplicialRightCone K) (simplicialLeftCone M)).hom ≫ G0)).app (op ⦋0⦌)
              (leftConeBaseVertex m))) =
            lift (SSet.const ((simplicialJoinInl M.op Δ[0]).app (op ⦋0⦌) (opObjEquiv.symm m))) (𝟙 T) ≫ GOp1 := by
          rw [functionSpaceVertexEquiv_symm_curry_braiding, SSet.opFunctor.map_comp, hG0Op, ← Category.assoc]
          refine congrArg (· ≫ GOp1) ?_
          rw [Iso.comp_inv_eq, opFunctor_map_lift_const_left]
          dsimp only [eProd, eL]
          rw [Iso.trans_hom, ← Category.assoc]
          refine congrArg (· ≫ (Functor.Monoidal.μIso SSet.opFunctor _ _).hom) ?_
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, MonoidalCategory.tensorIso_hom, Iso.symm_hom,
              CartesianMonoidalCategory.tensorHom_fst, lift_fst_assoc, SSet.const_comp]
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (simplicialLeftConeOpIso_inv_diagram M) (op ⦋0⦌)) (opObjEquiv.symm m)
            change SSet.const (opObjEquiv.symm (leftConeBaseVertex m)) =
              SSet.const (((simplicialRightConeDiagram.app M.op ≫ (simplicialLeftConeOpIso M).inv).app (op ⦋0⦌)) (opObjEquiv.symm m))
            rw [h1]
            rfl
          · rw [Category.assoc, lift_snd, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
              CartesianMonoidalCategory.tensorHom_snd, lift_snd_assoc, Category.comp_id]
        rw [hG0m, Category.assoc, Category.assoc]
        dsimp only [GOp1]
        rw [(Iso.inv_comp_eq (opFiberIsoDirect p (nerveVertex α))).2
          (opFiberIsoDirect_hom_fst p (nerveVertex α)).symm, Category.assoc]
    have hHom' : AreHomotopic (oppositeCoconeDiagram q0m)
        (oppositeCoconeDiagram cβ ≫ eSrc.hom ≫ (tEdge eIdx).diagram ≫ eTgt.inv) := by
      have h := (hHomT.comp_left (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv).comp_right eTgt.inv
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
      exact h
    rw [isColimitDiagram_iff_isLimitDiagram_opposite]
    exact (isLimitDiagram_iff_of_areHomotopic hHom'.symm).1 hcβLim
  -- Apply `ToposExactness.isColimitDiagram_vertex_of_isLimitDiagram_of_presentation` in `Fα`!
  have hq0Apex : IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) Fα).symm
        (q0.app (op ⦋0⦌) (simplicialLeftConeVertex M))) :=
    isColimitDiagram_vertex_of_isLimitDiagram_of_presentation
      (hAdjFib α) (hRFFFib α)
      (isKappaContinuousOfSize_of_le (hRκFib α) hτReg (hκFibLe α))
      hK hMNLt q0 hq0Lim hq0Base
  -- Finally, show `q0(apex)` is homotopic to `(c ≫ φB ≫ R) ≫ strictFiberSectionEvaluation p (nerveVertex α)`.
  let cAp : simplicialRightCone K ⟶ Fα :=
    (functionSpaceVertexEquiv (simplicialRightCone K) Fα).symm
      (q0.app (op ⦋0⦌) (simplicialLeftConeVertex M))
  let cEv : simplicialRightCone K ⟶ Fα :=
    (c ≫ φB ≫ R) ≫ strictFiberSectionEvaluation p (nerveVertex α)
  let eDeg : (Δ[1] : SSet.{u + 1}) ⟶ (nerve A).op :=
    stdSimplex.σ (0 : Fin 1) ≫ SSet.const (opObjEquiv.symm (nerveVertex α))
  let vAp : Lcone _⦋0⦌ := simplicialRightConeVertex M.op
  let hApCyl : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ X.op :=
    ((Δ[1] : SSet.{u + 1}) ◁ lift (SSet.const vAp) (𝟙 T)) ≫ HOp
  have hApBase : hApCyl ≫ q = fst (Δ[1] : SSet.{u + 1}) T ≫ eDeg := by
    dsimp only [hApCyl, eDeg]
    rw [Category.assoc, hHOpBase]
    dsimp only [Fbase]
    rw [hGOpBase, ← Category.assoc, ← Category.assoc]
    have h1 : (Δ[1] ◁ lift (SSet.const vAp) (𝟙 T) ≫
        (α_ Δ[1] Lcone T).inv) ≫ (HigherToposTheory.apexCylinder M.op ▷ T) ≫ fst Lcone T =
        stdSimplex.isTerminalObj₀.from (Δ[1] ⊗ T) ≫ simplicialRightConePoint.app M.op := by
      rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
      have hV0 : SSet.const (X := (Δ[0] : SSet.{u + 1})) vAp =
          simplicialRightConePoint.app M.op :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const vAp)
      have h2 : (Δ[1] ◁ lift (SSet.const vAp) (𝟙 T) ≫ (α_ Δ[1] Lcone T).inv) ≫
          fst (Δ[1] ⊗ Lcone) T =
          lift (fst Δ[1] T) (stdSimplex.isTerminalObj₀.from (Δ[1] ⊗ T)) ≫
            (Δ[1] ◁ simplicialRightConePoint.app M.op) := by
        rw [← hV0]
        apply CartesianMonoidalCategory.hom_ext
        · ext d z; rfl
        · rw [Category.assoc (lift _ _), whiskerLeft_snd, lift_snd_assoc, SSet.comp_const,
            Category.assoc, Category.assoc,
            show (α_ Δ[1] Lcone T).inv ≫ fst (Δ[1] ⊗ Lcone) T ≫ snd Δ[1] Lcone =
              snd Δ[1] (Lcone ⊗ T) ≫ fst Lcone T from by ext d z; rfl,
            ← Category.assoc, whiskerLeft_snd, Category.assoc, lift_fst, SSet.comp_const]
      rw [← Category.assoc _ (fst (Δ[1] ⊗ simplicialJoin M.op Δ[0]) T), h2, Category.assoc]
      dsimp only [simplicialRightConePoint]
      rw [HigherToposTheory.apexCylinder_apex, ← Category.assoc]
      exact congrArg (· ≫ LeanFormalizations.Quasicategories.simplicialJoinInr M.op Δ[0])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← Category.assoc _ (fst Lcone T),
      Category.assoc (Δ[1] ◁ lift (SSet.const vAp) (𝟙 T) ≫ (α_ Δ[1] Lcone T).inv)
        (HigherToposTheory.apexCylinder M.op ▷ T) (fst Lcone T),
      h1, Category.assoc, hApexVal, SSet.comp_const, ← Category.assoc, SSet.comp_const]
  have hApCoc : ∀ t : T _⦋0⦌,
      IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const t) ≫ hApCyl) := by
    intro t
    dsimp only [hApCyl]
    rw [← Category.assoc, lift_whiskerLeft]
    have h1 : SSet.const (X := (Δ[1] : SSet.{u + 1})) t ≫ lift (SSet.const vAp) (𝟙 T) =
        SSet.const (vAp, t) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, SSet.comp_const]; rfl
      · rw [Category.assoc, lift_snd, Category.comp_id]; rfl
    rw [h1]
    exact hHOpCoc _
  obtain ⟨tId, htId⟩ := exists_id_transport_degenerate hqCoc (SSet.const (opObjEquiv.symm (nerveVertex α)))
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ eDeg = SSet.const (opObjEquiv.symm (nerveVertex α)) := by
    dsimp only [eDeg]
    rw [← Category.assoc]
    exact (congrArg (· ≫ SSet.const _) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
      (Category.id_comp _)
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ eDeg = SSet.const (opObjEquiv.symm (nerveVertex α)) := by
    dsimp only [eDeg]
    rw [← Category.assoc]
    exact (congrArg (· ≫ SSet.const _) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
      (Category.id_comp _)
  let eDeg1 : Fα.op ≅ RelativeColimitEdgeTransport.endpointFiber q eDeg 1 :=
    opFiberIsoDirect p (nerveVertex α) ≪≫
      eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ1.symm)
  let eDeg0 : Fα.op ≅ RelativeColimitEdgeTransport.endpointFiber q eDeg 0 :=
    opFiberIsoDirect p (nerveVertex α) ≪≫
      eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ0.symm)
  have hApHom := areHomotopic_target_of_cocartesianCylinder hqCoc eDeg hApCyl hApBase hApCoc
    (SSet.opFunctor.map cEv ≫ eDeg1.hom)
    (by
      dsimp only [hApCyl, eDeg1, cEv]
      rw [Category.assoc, Iso.trans_hom, Category.assoc, Category.assoc (opFiberIsoDirect _ _).hom,
        pullback_fst_eqToIso q hδ1.symm, opFiberIsoDirect_hom_fst, ← SSet.opFunctor.map_comp,
        ← Category.assoc c (φB ≫ R) (strictFiberSectionEvaluation p (nerveVertex α)),
        Category.assoc (c ≫ φB ≫ R), comp_strictFiberSectionEvaluation_fst]
      rw [← Category.assoc (leftCylinderEndpoint 0 T),
        leftCylinderEndpoint_natural' 0 (U := Lcone ⊗ T),
        Category.assoc, hHOp0']
      dsimp only [GOp, G, eProd, eL]
      rw [Iso.trans_hom, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
        opFunctor_map_lift_const_left]
      simp only [← Category.assoc]
      refine congrArg (· ≫ SSet.opFunctor.map fam) ?_
      have hμNat : (Functor.Monoidal.μIso SSet.opFunctor (simplicialLeftCone M) (simplicialRightCone K)).hom ≫
          SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)) ▷ simplicialRightCone K) =
          (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) ▷ T) ≫
          (Functor.Monoidal.μIso SSet.opFunctor (nerve A) (simplicialRightCone K)).hom := by
        ext d ⟨a, b⟩; rfl
      rw [Category.assoc (lift (SSet.const vAp) (𝟙 T) ≫
          ((simplicialLeftConeOpIso M).symm ⊗ᵢ Iso.refl T).hom), hμNat]
      simp only [← Category.assoc]
      refine congrArg (· ≫ (Functor.Monoidal.μIso SSet.opFunctor (nerve A) (simplicialRightCone K)).hom) ?_
      apply CartesianMonoidalCategory.hom_ext
      · have hPt0 : (simplicialRightConePoint.app M.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vAp :=
          congrArg ((simplicialRightConePoint.app M.op).app (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
        have hApV : (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)))).app (op ⦋0⦌)
            ((simplicialLeftConeOpIso M).inv.app (op ⦋0⦌) vAp) =
            opObjEquiv.symm (nerveVertex α) := by
          have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app hApexVal (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
          change (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α)))).app (op ⦋0⦌)
              ((simplicialLeftConeOpIso M).inv.app (op ⦋0⦌)
                ((simplicialRightConePoint.app M.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
              opObjEquiv.symm (nerveVertex α) at hEq
          rwa [hPt0] at hEq
        rw [Category.assoc, lift_fst, Category.assoc,
          show lift (SSet.const vAp) (𝟙 T) ≫ ((simplicialLeftConeOpIso M).symm ⊗ᵢ Iso.refl T).hom ≫
              (SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) ▷ T) ≫
              fst (nerve A).op T =
            SSet.const vAp ≫ (simplicialLeftConeOpIso M).inv ≫
              SSet.opFunctor.map (coLinkEvaluation ιB (SSet.yonedaEquiv.symm (nerveVertex α))) from by
            ext d z; rfl,
          ← Category.assoc, SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const hApV.symm
      · ext d z; rfl)
    (SSet.opFunctor.map cAp ≫ eDeg0.hom)
    (by
      dsimp only [hApCyl, eDeg0, cAp, q0]
      rw [Category.assoc, Iso.trans_hom, Category.assoc,
        pullback_fst_eqToIso q hδ0.symm, opFiberIsoDirect_hom_fst,
        ← Category.assoc (leftCylinderEndpoint 1 T),
        leftCylinderEndpoint_natural' 1 (U := Lcone ⊗ T),
        Category.assoc]
      have hFst : GOp1Fib ≫ pullback.fst q _ = leftCylinderEndpoint 1 (Lcone ⊗ T) ≫ HOp :=
        pullback.lift_fst _ _ _
      rw [← hFst, ← Category.assoc]
      have hG0Ap : SSet.opFunctor.map ((functionSpaceVertexEquiv (simplicialRightCone K) Fα).symm
          ((curry ((β_ (simplicialRightCone K) (simplicialLeftCone M)).hom ≫ G0)).app (op ⦋0⦌)
            (simplicialLeftConeVertex M))) =
          lift (SSet.const vAp) (𝟙 T) ≫ GOp1 := by
        rw [functionSpaceVertexEquiv_symm_curry_braiding, SSet.opFunctor.map_comp, hG0Op, ← Category.assoc]
        refine congrArg (· ≫ GOp1) ?_
        rw [Iso.comp_inv_eq, opFunctor_map_lift_const_left]
        dsimp only [eProd, eL]
        rw [Iso.trans_hom, ← Category.assoc]
        refine congrArg (· ≫ (Functor.Monoidal.μIso SSet.opFunctor _ _).hom) ?_
        apply CartesianMonoidalCategory.hom_ext
        · have hInl : simplicialRightConePoint.app M.op ≫ (simplicialLeftConeOpIso M).inv =
              (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
                SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) M) := by
            dsimp only [simplicialLeftConeOpIso]
            rw [Iso.comp_inv_eq, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
              Iso.prod_hom, Iso.refl_hom]
            change LeanFormalizations.Quasicategories.simplicialJoinInr M.op Δ[0] =
              ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
                SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] M)) ≫
              (LeanFormalizations.Quasicategories.simplicialJoinOpIso Δ[0] M).hom ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                (𝟙 M.op ×ₘ (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).hom)
            rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
              LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl,
              LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
              ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hInl (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
          have hPt0 : (simplicialRightConePoint.app M.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vAp :=
            congrArg ((simplicialRightConePoint.app M.op).app (op ⦋0⦌))
              (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
          have hL0 : ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
              SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) M)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = opObjEquiv.symm (simplicialLeftConeVertex M) := by
            change opObjEquiv.symm ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) M).app (op ⦋0⦌) _) =
              opObjEquiv.symm ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) M).app (op ⦋0⦌) _)
            exact congrArg (fun x ↦ opObjEquiv.symm ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) M).app (op ⦋0⦌) x))
              (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
          have hEqV : opObjEquiv.symm (simplicialLeftConeVertex M) =
              (simplicialLeftConeOpIso M).inv.app (op ⦋0⦌) vAp :=
            hL0.symm.trans (h1.symm.trans (congrArg ((simplicialLeftConeOpIso M).inv.app (op ⦋0⦌)) hPt0))
          rw [Category.assoc, lift_fst,
            show lift (SSet.const vAp) (𝟙 T) ≫ ((simplicialLeftConeOpIso M).symm ⊗ᵢ Iso.refl T).hom ≫
                fst (simplicialLeftCone M).op T =
              SSet.const vAp ≫ (simplicialLeftConeOpIso M).inv from by ext d z; rfl,
            SSet.const_comp]
          exact congrArg SSet.const hEqV
        · ext d z; rfl
      rw [hG0Ap, Category.assoc, Category.assoc,
        (Iso.inv_comp_eq (opFiberIsoDirect p (nerveVertex α))).2
          (opFiberIsoDirect_hom_fst p (nerveVertex α)).symm, Category.assoc])
    tId
  have hApHom' : AreHomotopic (oppositeCoconeDiagram cAp) (oppositeCoconeDiagram cEv) := by
    have h := (hApHom.comp_left (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv).comp_right eDeg0.inv
    have hId : eDeg1.hom ≫ tId.diagram ≫ eDeg0.inv = 𝟙 Fα.op := by
      dsimp only [eDeg1, eDeg0]
      rw [Iso.trans_hom, Iso.trans_inv, Category.assoc,
        show tId.diagram ≫ (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ0.symm)).inv ≫
            (opFiberIsoDirect p (nerveVertex α)).inv =
          (tId.diagram ≫ (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ0)).hom) ≫
            (opFiberIsoDirect p (nerveVertex α)).inv from by rw [← Category.assoc tId.diagram]; rfl]
      have htId' : tId.diagram ≫
          (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ0)).hom =
          (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ1)).hom := htId
      rw [htId', ← Category.assoc (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ1.symm)).hom,
        show (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ1.symm)).hom ≫
            (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦ pullback q g) hδ1)).hom = 𝟙 _ from by
          simp [eqToIso],
        Category.id_comp, Iso.hom_inv_id]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc, Category.assoc, Category.assoc, hId, Category.comp_id] at h
    exact h
  rw [isColimitDiagram_iff_isLimitDiagram_opposite]
  exact (isLimitDiagram_iff_of_areHomotopic hApHom').1
    ((isColimitDiagram_iff_isLimitDiagram_opposite cAp).1 hq0Apex)

end

end HigherToposTheory.FilteredToposCartesianSections
