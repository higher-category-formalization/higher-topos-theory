module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
public import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
public import HigherToposTheory.Chapter4.WeakExponentialLimit.QuillenConeTransfer
import HigherToposTheory.Chapter1.CoherentRealizationComponents
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import all HigherToposTheory.Chapter4.WeakExponentialLimit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.QuillenConeTransfer
import all HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveLimitReflection
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantCoconeComparison
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.EnrichedChunkPathObject
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.HomCongr

/-!
# Realization of the weak exponential tests in HTT A.3.6.15

[Definition A.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=915)
uses products in the homotopy category. We transport these tests along the
localization induced by the realization, comparing the product lifts by both
projections. This gives the diagonal equivalences for the actual evaluation
end, without choosing a lift of the mate to a transformation.

We also discharge the two general hypotheses of the realized diagonal comparison:
`bifibrantRealization_isLocalization` and `quillenRealization_isLocalization`
prove that `realizationFunctor` presents the weak-equivalence localization for
both the simplicial bifibrant realization and the Quillen-equivalent change of
model, while `CartesianMultiplication` derives `CartesianAt` and pointwise
invertibility of the product comparison from a right adjoint to the diagonal.

The existing `ModelWeakExponential` tests strict spans only. We keep the
existence of such spans separate, discharging it for fibrant `Y`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open Opposite SSet HomotopicalAlgebra MorphismProperty
open HigherToposTheory.AdjointFunctorCategories LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u v w b t

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem conj_eqToHom_of_heq {B : Type*} [Category* B] {a a' b b' : B}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (h : HEq f g) :
    f ≫ eqToHom hb = eqToHom ha ≫ g := by
  subst ha hb
  cases h
  simp

private def natIsoOfHEq {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B}
    (hobj : ∀ x, F.obj x = G.obj x)
    (hmap : ∀ {x y} (f : x ⟶ y), HEq (F.map f) (G.map f)) : F ≅ G :=
  NatIso.ofComponents (fun x ↦ eqToIso (hobj x)) fun f ↦
    conj_eqToHom_of_heq (hobj _) (hobj _) (hmap f)

private theorem congr_hom_heq {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (h : F = G) {x y : A} (u : x ⟶ y) :
    HEq (F.map u) (G.map u) := by
  subst h; rfl

private theorem homMk_heq {X : SSet.{t}} {a b a' b' : X _⦋0⦌}
    (e : X.Edge a b) (e' : X.Edge a' b') (ha : a = a') (hb : b = b')
    (he : e.edge = e'.edge) :
    HEq (homMk e) (homMk e') := by
  subst ha hb
  rw [show e = e' from SSet.Edge.ext he]

/-- The functor on ordinary arrows induced by the supplied realization. -/
@[expose] def realizationFunctor {M : Type v} [Category.{w} M] {C : SSet.{max v w b}}
    (r : ModelNerve.{v,w,b} M ⟶ C) : M ⥤ C.HomotopyCategory where
  obj x := HomotopyCategory.mk (r.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x)))
  map f := homMk ((nerve.edgeMk (AsSmall.up.map f)).map r)
  map_id x := by rw [AsSmall.up.map_id, nerve.edgeMk_id, SSet.Edge.map_id, HomotopyCategory.homMk_id]
  map_comp f g := by
    rw [AsSmall.up.map_comp]
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (AsSmall.up.map f) (AsSmall.up.map g) _).2 rfl
    exact (homMk_comp_homMk (t.map r)).symm

section RealizationComp

variable {M N : Type (u + 1)} [Category.{u} M] [Category.{u} N]
  (F : M ⥤ N) {C : SSet.{u + 1}} (s : ModelNerve.{u+1,u,u} N ⟶ C)

/-- Precomposing a realization with an ordinary functor acts by precomposition on
`realizationFunctor`. -/
def realizationFunctorCompIso :
    realizationFunctor.{u+1,u,u}
      (nerveMap (AsSmall.down.{u,u+1,u+1} ⋙ F ⋙ AsSmall.up.{u,u+1,u+1}) ≫ s) ≅
      F ⋙ realizationFunctor.{u+1,u,u} s := by
  have hvtx (x : M) :
      (nerveMap (AsSmall.down.{u,u+1,u+1} ⋙ F ⋙ AsSmall.up.{u,u+1,u+1}) ≫ s).app (op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj x)) =
        s.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (F.obj x))) := by
    apply congrArg (s.app (op ⦋0⦌) ·)
    exact ComposableArrows.ext₀ rfl
  refine natIsoOfHEq (fun x ↦ congrArg HomotopyCategory.mk (hvtx x)) fun {x y} f ↦ ?_
  apply homMk_heq _ _ (hvtx x) (hvtx y)
  change s.app (op ⦋1⦌) ((nerveMap (AsSmall.down.{u,u+1,u+1} ⋙ F ⋙ AsSmall.up.{u,u+1,u+1})).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (AsSmall.up.map f))) =
    s.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (F.map f)))
  rw [nerveMap_app_mk₁]
  rfl

end RealizationComp

section BifibrantLocalization

open LeanFormalizations.Quasicategories.SimplicialComponents
  (ComponentCategory of componentFunctor componentFunctor_comp)

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [EnrichedOrdinaryCategory SSet.{u} M] [IsLocallyPresentable.{u} M]
  {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

omit [IsLocallyPresentable.{u} M] in
private def bifibrantComponentsToLocalization (T : EnrichedModelTensors SSet.{u} M) :
    ComponentCategory.{u+1} (bifibrantSimplicialCategory.{u,u+1,u,0} M) ⥤
      (weakEquivalences M).Localization where
  obj x := (Q[M]).obj x.down.obj
  map {x y} a :=
    (Q[M]).map (Classical.choose (components_map_surjective (M := M) (X := x.down) (Y := y.down) a)).hom
  map_id x := by
    let H := toBifibrantComponents.{u,u+1,u,0} M
    have hspec := Classical.choose_spec
      (components_map_surjective (M := M) (X := x.down) (Y := x.down) (𝟙 x))
    have hid : H.map (𝟙 x.down) = 𝟙 x := H.map_id x.down
    rw [localized_map_eq T _ (𝟙 x.down) (hspec.trans hid.symm)]
    exact (Q[M]).map_id x.down.obj
  map_comp {x y z} a b := by
    let H := toBifibrantComponents.{u,u+1,u,0} M
    let fa := Classical.choose (components_map_surjective (M := M) (X := x.down) (Y := y.down) a)
    let fb := Classical.choose (components_map_surjective (M := M) (X := y.down) (Y := z.down) b)
    have ha : H.map fa = a := Classical.choose_spec
      (components_map_surjective (M := M) (X := x.down) (Y := y.down) a)
    have hb : H.map fb = b := Classical.choose_spec
      (components_map_surjective (M := M) (X := y.down) (Y := z.down) b)
    have hab := Classical.choose_spec
      (components_map_surjective (M := M) (X := x.down) (Y := z.down) (a ≫ b))
    have hcomp : H.map (fa ≫ fb) = a ≫ b := by rw [H.map_comp, ha, hb]
    rw [localized_map_eq T _ (fa ≫ fb) (hab.trans hcomp.symm)]
    exact (Q[M]).map_comp fa.hom fb.hom

omit [IsLocallyPresentable.{u} M] in
private theorem bifibrantComponentsToLocalization_map (T : EnrichedModelTensors SSet.{u} M)
    {X Y : BifibrantObject M} (f : X ⟶ Y) :
    (bifibrantComponentsToLocalization T).map ((toBifibrantComponents.{u,u+1,u,0} M).map f) =
      (Q[M]).map f.hom :=
  localized_map_eq T _ f (Classical.choose_spec (components_map_surjective _))

include hI hG in
private theorem bifibrantComponentsToLocalization_isEquivalence
    (T : EnrichedModelTensors SSet.{u} M) :
    (bifibrantComponentsToLocalization T).IsEquivalence := by
  let H := toBifibrantComponents.{u,u+1,u,0} M
  refine ⟨⟨fun {x y} a b hab ↦ ?_⟩, ⟨fun {x y} q ↦ ?_⟩, ⟨fun Z ↦ ?_⟩⟩
  · let fa := Classical.choose (components_map_surjective (M := M) (X := x.down) (Y := y.down) a)
    let fb := Classical.choose (components_map_surjective (M := M) (X := x.down) (Y := y.down) b)
    have ha : H.map fa = a := Classical.choose_spec
      (components_map_surjective (M := M) (X := x.down) (Y := y.down) a)
    have hb : H.map fb = b := Classical.choose_spec
      (components_map_surjective (M := M) (X := x.down) (Y := y.down) b)
    rw [← ha, ← hb]
    exact toBifibrantComponents_map_eq M T fa fb hab
  · let : IsCofibrant x.down.obj := x.down.property.1
    let : IsFibrant y.down.obj := y.down.property.2
    obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (Q[M]) x.down.obj y.down.obj q
    refine ⟨H.map (ObjectProperty.homMk f), ?_⟩
    rw [bifibrantComponentsToLocalization_map T]
    exact hf
  · let := Localization.essSurj (Q[M]) (weakEquivalences M)
    let A := (Q[M]).objPreimage Z
    let B := (bifibrantReplacement hI hG).obj A
    let e₁ := Localization.isoOfHom (Q[M]) (weakEquivalences M)
      ((cofProjection hI).app A) ((weakEquivalence_iff _).1 (cofProjection_trivial hI A).2)
    let e₂ := Localization.isoOfHom (Q[M]) (weakEquivalences M)
      ((fibInclusion hI hG).app A) ((weakEquivalence_iff _).1 (fibInclusion_trivial hI hG A).2)
    exact ⟨H.obj B, ⟨e₂.symm ≪≫ e₁ ≪≫ (Q[M]).objObjPreimageIso Z⟩⟩

private def whiskerRightWeakIso {A B : Type*} [Category* A] [Category* B] [ModelCategory B]
    {F₁ F₂ : A ⥤ B} (α : F₁ ⟶ F₂) (hα : ∀ X, WeakEquivalence (α.app X)) :
    F₁ ⋙ Q[B] ≅ F₂ ⋙ Q[B] := by
  have : ∀ X, IsIso ((Functor.whiskerRight α (Q[B])).app X) := fun X ↦
    Localization.inverts (Q[B]) (weakEquivalences B) (α.app X)
      ((weakEquivalence_iff _).1 (hα X))
  have : IsIso (Functor.whiskerRight α (Q[B])) := NatIso.isIso_of_isIso_app _
  exact asIso (Functor.whiskerRight α (Q[B]))

/-- The bifibrant realization of a locally presentable simplicial model category
presents its weak-equivalence localization on homotopy categories. -/
theorem bifibrantRealization_isLocalization (hM : IsSimplicialModelCategory.{u} M) :
    (realizationFunctor.{u+1,u,u} (bifibrantRealization hI hG)).IsLocalization
      (weakEquivalences M) := by
  obtain ⟨T, hT⟩ := hM
  let EM := T.enrichedModelTensors hT
  let := bifibrant_hom_kan.{u,u+1,u,0} M EM
  let C := bifibrantSimplicialCategory.{u,u+1,u,0} M
  let N := simplicialNerveFunctor.obj C
  let ε : coherentRealization.obj N ⟶ C := coherentRealizationAdjunction.counit.app C
  let K : ComponentCategory.{u+1} (coherentRealization.obj N) ⥤ N.HomotopyCategory :=
    (coherentRealizationComponentsIso.hom.app N).toFunctor
  let Kinv : N.HomotopyCategory ⥤ ComponentCategory.{u+1} (coherentRealization.obj N) :=
    (coherentRealizationComponentsIso.inv.app N).toFunctor
  have hKinv : K ⋙ Kinv = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (coherentRealizationComponentsIso.app N).hom_inv_id
  let : Kinv.IsEquivalence :=
    (Cat.equivOfIso (coherentRealizationComponentsIso.app N).symm).isEquivalence_functor
  let : (componentFunctor ε).IsEquivalence :=
    (LeanFormalizations.Quasicategories.SimplicialComponents.isEquivalence_iff _).2
      ⟨fun a b ↦ (isIso_iff_bijective (SSet.π₀Functor.map (ε.map a b))).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _
          ((JoyalBergner.derivedCounit_weakEquivalence C).1 a b)),
        (JoyalBergner.derivedCounit_weakEquivalence C).2⟩
  let E₂ := bifibrantComponentsToLocalization EM
  let := bifibrantComponentsToLocalization_isEquivalence hI hG EM
  let E : N.HomotopyCategory ⥤ (weakEquivalences M).Localization :=
    Kinv ⋙ componentFunctor ε ⋙ E₂
  let R := realizationFunctor.{u+1,u,u} (bifibrantRealization hI hG)
  let B := bifibrantReplacement hI hG
  let H := toBifibrantComponents.{u,u+1,u,0} M
  have hEdge {X Y : M} (f : X ⟶ Y) :
      ((R ⋙ Kinv ⋙ componentFunctor ε).obj X = (B ⋙ H).obj X) ∧
      ((R ⋙ Kinv ⋙ componentFunctor ε).obj Y = (B ⋙ H).obj Y) ∧
      HEq ((R ⋙ Kinv ⋙ componentFunctor ε).map f) ((B ⋙ H).map f) := by
    let e := bifibrantCoherentEdge (B.map f)
    let P : SSet.{u+1} := Δ[1]
    let HP : ComponentCategory.{u+1} (coherentRealization.obj P) ⥤ P.HomotopyCategory :=
      (coherentRealizationComponentsIso.hom.app P).toFunctor
    let g := (coherentRealizationStdSimplexIso.app ⦋1⦌).inv
    let u := (coherentIntervalPathIso.{u+1}.hom).app (op ⦋0⦌) PUnit.unit
    let k := (componentFunctor g).map (SimplicialComponents.homMk u)
    let h := coherentRealization.map e.val
    have het : g ≫ h ≫ ε = SSet.yonedaEquiv e.val := by
      have he := coherentRealizationAdjunction_generator (X := N) ε e.val
      have he' : (coherentRealizationAdjunction.homEquiv N C) ε = 𝟙 N := by
        apply (coherentRealizationAdjunction.homEquiv N C).symm.injective
        rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit,
          coherentRealization.map_id N, Category.id_comp]
      change ((coherentRealizationAdjunction.homEquiv N C) ε).app (op ⦋1⦌) _ = _ at he
      rw [he'] at he
      exact he.symm
    let eId := SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 P))
    have hv (i : Fin 2) :
        HP.obj (of.{u+1, u+1} (g.obj (SimplicialThickening.mk (ULift.up i)))) =
          SSet.HomotopyCategory.mk (SSet.stdSimplex.obj₀Equiv.{u+1}.symm i) := by
      let a := g.obj (SimplicialThickening.mk (ULift.up i))
      have h₁ : coherentRealizationObjectsIso.hom.app P a = SSet.stdSimplex.obj₀Equiv.symm i := by
        rw [coherentRealizationObjectsIso_stdSimplex]
        have ha := congrArg (fun F : cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶
          cosimplicialThickening.obj ⦋1⦌ ↦ F.obj (SimplicialThickening.mk (ULift.up i)))
          ((coherentRealizationStdSimplexIso.app ⦋1⦌).inv_hom_id)
        change (coherentRealizationStdSimplexIso.hom.app ⦋1⦌).obj a = _ at ha
        rw [ha]; rfl
      have h₂ : coherentRealizationObjectsIso.inv.app P
          (SSet.stdSimplex.obj₀Equiv.{u+1}.symm i) = a := by
        rw [← h₁]
        exact ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app P) a
      change HP.obj (of.{u+1, u+1} a) = _
      rw [← h₂]
      exact coherentRealizationComponentsIso_vertex _
    let Hthin := Cat.equivOfIso (ordinaryStandardIso.{u+1}.app ⦋1⦌)
    let (a b : SSet.HomotopyCategory P) : Subsingleton (a ⟶ b) :=
      ⟨fun u v ↦ Hthin.functor.map_injective
        ((orderHomThin (ULift.{u+1} (Fin 2)) (Hthin.functor.obj a)
          (Hthin.functor.obj b)).elim _ _)⟩
    have h₀ : HP.obj ((componentFunctor g).obj (of coherentIntervalSource)) =
        SSet.HomotopyCategory.mk (P.δ 1 eId.edge) := (hv 0).trans (by
          change _ = SSet.HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 P))
          rw [Category.comp_id, stdSimplex.δ_one_eq_const, ← SSet.yonedaEquiv_symm_zero,
            Equiv.apply_symm_apply])
    have h₁ : HP.obj ((componentFunctor g).obj (of coherentIntervalTarget)) =
        SSet.HomotopyCategory.mk (P.δ 0 eId.edge) := (hv 1).trans (by
          change _ = SSet.HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 P))
          rw [Category.comp_id, stdSimplex.δ_zero_eq_const, ← SSet.yonedaEquiv_symm_zero,
            Equiv.apply_symm_apply])
    have hk : HEq (HP.map k) (homMk eId) :=
      EnrichedChunkPathObject.thinHomHEq h₀ h₁ (HP.map k) (homMk eId)
    have hn : componentFunctor h ⋙ K = HP ⋙ mapHomotopyCategory e.val :=
      coherentRealizationComponentsIso_naturality e.val
    let m := (componentFunctor h).map k
    let p₀ := (componentFunctor h).obj ((componentFunctor g).obj (of coherentIntervalSource))
    let p₁ := (componentFunctor h).obj ((componentFunctor g).obj (of coherentIntervalTarget))
    have hMapLeft : HEq (K.map m) ((mapHomotopyCategory e.val).map (homMk eId)) :=
      (congr_hom_heq hn k).trans (EnrichedChunkPathObject.map_heq (mapHomotopyCategory e.val) h₀ h₁ hk)
    let rEdge := (nerve.edgeMk (AsSmall.up.map f)).map (bifibrantRealization hI hG)
    have hValEdge : (eId.map e.val).edge = rEdge.edge := by
      change e.val.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 P)) =
        (bifibrantRealization hI hG).app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      dsimp only [e, bifibrantCoherentEdge, bifibrantEdge]
      rw [Equiv.apply_symm_apply, bifibrantRealization, NatTrans.comp_app,
        ConcreteCategory.comp_apply, nerveMap_app_mk₁]
      rfl
    have hs : e.val.app (op ⦋0⦌) (P.δ 1 eId.edge) =
        (bifibrantRealization hI hG).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj X)) :=
      (eId.map e.val).src_eq.symm.trans ((congrArg (N.δ 1) hValEdge).trans rEdge.src_eq)
    have ht : e.val.app (op ⦋0⦌) (P.δ 0 eId.edge) =
        (bifibrantRealization hI hG).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj Y)) :=
      (eId.map e.val).tgt_eq.symm.trans ((congrArg (N.δ 0) hValEdge).trans rEdge.tgt_eq)
    have hK₀ : K.obj p₀ = R.obj X := by
      change (componentFunctor h ⋙ K).obj _ = _
      rw [hn]
      change (mapHomotopyCategory e.val).obj (HP.obj _) = _
      rw [h₀]
      exact congrArg SSet.HomotopyCategory.mk hs
    have hK₁ : K.obj p₁ = R.obj Y := by
      change (componentFunctor h ⋙ K).obj _ = _
      rw [hn]
      change (mapHomotopyCategory e.val).obj (HP.obj _) = _
      rw [h₁]
      exact congrArg SSet.HomotopyCategory.mk ht
    have hKm : HEq (K.map m) (R.map f) := by
      refine hMapLeft.trans ?_
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact homMk_heq (eId.map e.val) rEdge hs ht hValEdge
    have hp₀ : Kinv.obj (R.obj X) = p₀ := by
      rw [← hK₀]; exact Functor.congr_obj hKinv p₀
    have hp₁ : Kinv.obj (R.obj Y) = p₁ := by
      rw [← hK₁]; exact Functor.congr_obj hKinv p₁
    have hm_heq : HEq (Kinv.map (R.map f)) m :=
      (EnrichedChunkPathObject.map_heq Kinv hK₀ hK₁ hKm).symm.trans (congr_hom_heq hKinv m)
    have hfun : componentFunctor (g ≫ h ≫ ε) =
        componentFunctor g ⋙ componentFunctor h ⋙ componentFunctor ε := by
      change componentFunctor (g.comp SSet.{u+1} (h.comp SSet.{u+1} ε)) = _
      rw [componentFunctor_comp, componentFunctor_comp]
    have hε₀ : (componentFunctor ε).obj p₀ = (B ⋙ H).obj X := by
      change (componentFunctor g ⋙ componentFunctor h ⋙ componentFunctor ε).obj
        (of coherentIntervalSource) = _
      rw [← hfun, het]
      exact congrArg of ((coherentNerveEdge_source e.val).symm.trans e.property.1)
    have hε₁ : (componentFunctor ε).obj p₁ = (B ⋙ H).obj Y := by
      change (componentFunctor g ⋙ componentFunctor h ⋙ componentFunctor ε).obj
        (of coherentIntervalTarget) = _
      rw [← hfun, het]
      exact congrArg of ((coherentNerveEdge_target e.val).symm.trans e.property.2)
    have hεm : HEq ((componentFunctor ε).map m) ((B ⋙ H).map f) := by
      have hv' := EnrichedChunkPathObject.nerveHom_value e
      rw [coherentNerveEdgeEquiv_bifibrantCoherentEdge] at hv'
      have hc : HEq ((componentFunctor ε).map m)
          ((componentFunctor (SSet.yonedaEquiv e.val)).map (SimplicialComponents.homMk u)) :=
        congr_hom_heq (hfun.symm.trans (congrArg componentFunctor het)) (SimplicialComponents.homMk u)
      exact hc.trans hv'
    refine ⟨(congrArg (componentFunctor ε).obj hp₀).trans hε₀,
      (congrArg (componentFunctor ε).obj hp₁).trans hε₁, ?_⟩
    exact (EnrichedChunkPathObject.map_heq (componentFunctor ε) hp₀ hp₁ hm_heq).trans hεm
  let iso₁ : R ⋙ Kinv ⋙ componentFunctor ε ≅ B ⋙ H :=
    natIsoOfHEq (fun X ↦ (hEdge (𝟙 X)).1) (fun f ↦ (hEdge f).2.2)
  let iso₂ : (B ⋙ H) ⋙ E₂ ≅ (cofReplacement hI ⋙ fibReplacement hG) ⋙ Q[M] :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      dsimp only [Iso.refl_hom, Functor.comp_map]
      rw [Category.comp_id, Category.id_comp, bifibrantComponentsToLocalization_map EM]
      rfl
  let isoCof : cofReplacement hI ⋙ Q[M] ≅ 𝟭 M ⋙ Q[M] :=
    whiskerRightWeakIso (cofProjection hI) (fun X ↦ (cofProjection_trivial hI X).2)
  let isoFib : cofReplacement hI ⋙ Q[M] ≅ (cofReplacement hI ⋙ fibReplacement hG) ⋙ Q[M] :=
    whiskerRightWeakIso (fibInclusion hI hG) (fun X ↦ (fibInclusion_trivial hI hG X).2)
  have hE : E.IsEquivalence := inferInstance
  let isoRE : R ⋙ E ≅ Q[M] :=
    (Functor.associator R (Kinv ⋙ componentFunctor ε) E₂).symm ≪≫
      Functor.isoWhiskerRight iso₁ E₂ ≪≫ iso₂ ≪≫ isoFib.symm ≪≫ isoCof ≪≫
      Functor.leftUnitor (Q[M])
  let eqv := E.asEquivalence.symm
  have isoQ : Q[M] ⋙ eqv.functor ≅ R :=
    Functor.isoWhiskerRight isoRE.symm E.asEquivalence.inverse ≪≫
      Functor.associator R E E.asEquivalence.inverse ≪≫
      Functor.isoWhiskerLeft R E.asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor R
  exact Functor.IsLocalization.of_equivalence_target (Q[M]) (weakEquivalences M) R eqv isoQ

end BifibrantLocalization

section QuillenLocalization

variable {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [Category.{u} N] [ModelCategory N] {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G}
  (q : IsQuillenAdjunction adj) (eqv : q.WeakEquivalenceCriterion)
  [IsLocallyPresentable.{u} M]
  {T : MorphismProperty M} [IsSmall.{u} T] (hT : T.rlp = fibrations M)
  [IsLocallyPresentable.{u} N]
  {I' T' : MorphismProperty N} [IsSmall.{u} I'] [IsSmall.{u} T']
  (hI' : I'.rlp = trivialFibrations N) (hT' : T'.rlp = fibrations N)
  [EnrichedOrdinaryCategory SSet.{u} N]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

include q eqv in
/-- The realization obtained across a Quillen equivalence to a locally
presentable simplicial model category presents the weak-equivalence
localization of the original model category. -/
theorem quillenRealization_isLocalization (hN : IsSimplicialModelCategory.{u} N) :
    (realizationFunctor.{u+1,u,u} (quillenRealization hT hI' hT' G)).IsLocalization
      (weakEquivalences M) := by
  let RN := realizationFunctor.{u+1,u,u} (bifibrantRealization hI' hT')
  let : RN.IsLocalization (weakEquivalences N) :=
    bifibrantRealization_isLocalization hI' hT' hN
  let EN : (weakEquivalences N).Localization ≌ (modelBifibrantNerve.{u,u+1,u} N).HomotopyCategory :=
    Localization.equivalenceFromModel RN (weakEquivalences N)
  have : q.rightDerived.IsEquivalence :=
    q.right_isEquivalence_iff_criterion.2 eqv
  let isoComp : realizationFunctor.{u+1,u,u} (quillenRealization hT hI' hT' G) ≅
      (fibReplacement hT ⋙ G) ⋙ RN :=
    realizationFunctorCompIso (fibReplacement hT ⋙ G) (bifibrantRealization hI' hT')
  let isoRN : Q[N] ⋙ EN.functor ≅ RN :=
    Localization.qCompEquivalenceFromModelFunctorIso RN (weakEquivalences N)
  have : ∀ X, IsIso ((Functor.whiskerLeft (fibReplacement hT) q.rightComparison).app X) := fun X ↦ by
    let := fibReplacement_fibrant hT X
    exact q.isIso_rightComparison ((fibReplacement hT).obj X)
  have : IsIso (Functor.whiskerLeft (fibReplacement hT) q.rightComparison) :=
    NatIso.isIso_of_isIso_app _
  let isoDer : fibReplacement hT ⋙ (G ⋙ Q[N]) ≅ fibReplacement hT ⋙ (Q[M] ⋙ q.rightDerived) :=
    asIso (Functor.whiskerLeft (fibReplacement hT) q.rightComparison)
  let isoFib : 𝟭 M ⋙ Q[M] ≅ fibReplacement hT ⋙ Q[M] :=
    whiskerRightWeakIso (toFibReplacement hT) (toFibReplacement_weakEquivalence hT)
  let Etotal : (weakEquivalences M).Localization ≌ (modelBifibrantNerve.{u,u+1,u} N).HomotopyCategory :=
    q.rightDerived.asEquivalence.trans EN
  let isoBase : Q[M] ⋙ q.rightDerived ≅ (fibReplacement hT ⋙ G) ⋙ Q[N] :=
    Functor.isoWhiskerRight ((Functor.leftUnitor (Q[M])).symm ≪≫ isoFib) q.rightDerived ≪≫
      Functor.associator (fibReplacement hT) (Q[M]) q.rightDerived ≪≫
      isoDer.symm ≪≫
      (Functor.associator (fibReplacement hT) G (Q[N])).symm
  let isoTotal : Q[M] ⋙ Etotal.functor ≅
      realizationFunctor.{u+1,u,u} (quillenRealization hT hI' hT' G) :=
    (Functor.associator (Q[M]) q.rightDerived EN.functor).symm ≪≫
      Functor.isoWhiskerRight isoBase EN.functor ≪≫
      Functor.associator (fibReplacement hT ⋙ G) (Q[N]) EN.functor ≪≫
      Functor.isoWhiskerLeft (fibReplacement hT ⋙ G) isoRN ≪≫
      isoComp.symm
  exact Functor.IsLocalization.of_equivalence_target (Q[M]) (weakEquivalences M) _ Etotal isoTotal

end QuillenLocalization

section Transport

variable {B : Type*} [Category* B] {D : Type*} [Category* D]

/-- Compare a product test through an equivalence, with the two natural
projections of multiplication. The comparison to `P` must respect both
projections, not just identify the product objects. -/
theorem bijective_productTest_of_equivalence (E : B ⥤ D) [E.IsEquivalence]
    {P Z Y X V W : B} {p : P ⟶ Z} {q : P ⟶ Y} (e : P ⟶ X)
    (h : IsLimit (BinaryFan.mk p q)) {a : V ⟶ W} {b : V ⟶ Y}
    (hv : IsLimit (BinaryFan.mk a b))
    (hw : Function.Bijective (fun f : W ⟶ Z ↦ BinaryFan.IsLimit.lift h (a ≫ f) b ≫ e))
    {z : D} (i : E.obj Z ≅ z) {L : D ⥤ D} (π : L ⟶ 𝟭 D)
    (ρ : L ⟶ (Functor.const D).obj (E.obj Y))
    (hl : IsLimit (BinaryFan.mk (π.app (E.obj W)) (ρ.app (E.obj W))))
    (k : L.obj z ⟶ E.obj P) (hk₁ : k ≫ E.map p ≫ i.hom = π.app z)
    (hk₂ : k ≫ E.map q = ρ.app z) :
    Function.Bijective (fun f : E.obj W ⟶ z ↦ L.map f ≫ k ≫ E.map e) := by
  let h' := mapIsLimitOfPreservesOfIsLimit E p q h
  let hv' := mapIsLimitOfPreservesOfIsLimit E a b hv
  let j : E.obj V ≅ L.obj (E.obj W) := hv'.conePointUniqueUpToIso hl
  have j₁ : j.hom ≫ π.app (E.obj W) = E.map a :=
    hv'.conePointUniqueUpToIso_hom_comp hl ⟨WalkingPair.left⟩
  have j₂ : j.hom ≫ ρ.app (E.obj W) = E.map b :=
    hv'.conePointUniqueUpToIso_hom_comp hl ⟨WalkingPair.right⟩
  let ff := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful E
  let src : (W ⟶ Z) ≃ (E.obj W ⟶ z) := ff.homEquiv.trans ((Iso.refl _).homCongr i)
  let tgt : (V ⟶ X) ≃ (L.obj (E.obj W) ⟶ E.obj X) :=
    ff.homEquiv.trans (j.homCongr (Iso.refl _))
  rw [← Function.Bijective.of_comp_iff _ src.bijective]
  suffices eq : (fun f : E.obj W ⟶ z ↦ L.map f ≫ k ≫ E.map e) ∘ src =
      tgt ∘ (fun f : W ⟶ Z ↦ BinaryFan.IsLimit.lift h (a ≫ f) b ≫ e) by
    rw [eq]
    exact tgt.bijective.comp hw
  funext f
  let t := BinaryFan.IsLimit.lift h (a ≫ f) b
  have e₁ : L.map (src f) ≫ π.app z = π.app (E.obj W) ≫ src f := π.naturality _
  have e₂ : L.map (src f) ≫ ρ.app z = ρ.app (E.obj W) := by
    rw [ρ.naturality]
    exact Category.comp_id _
  have eq : j.hom ≫ L.map (src f) ≫ k = E.map t := by
    apply BinaryFan.IsLimit.hom_ext h'
    · rw [BinaryFan.mk_fst, ← cancel_mono i.hom, Category.assoc, Category.assoc,
        Category.assoc, hk₁, e₁, ← Category.assoc, j₁, ← E.map_comp,
        show t ≫ p = a ≫ f from BinaryFan.IsLimit.lift_fst h _ _, E.map_comp]
      simp [src, ff]
    · rw [BinaryFan.mk_snd, Category.assoc, Category.assoc, hk₂, e₂, j₂, ← E.map_comp,
        show t ≫ q = b from BinaryFan.IsLimit.lift_snd h _ _]
  change L.map (src f) ≫ k ≫ E.map e = j.inv ≫ E.map (t ≫ e) ≫ 𝟙 _
  rw [Category.comp_id, E.map_comp, ← eq, Category.assoc j.hom, j.inv_hom_id_assoc]
  simp only [Category.assoc]

end Transport

section Localized

variable {M : Type v} [Category.{w} M] [ModelCategory M]

local notation "Q[" M "]" => MorphismProperty.Q (weakEquivalences M)

/-- Definition A.3.6.1 on the localized projections and evaluation. For each
fibrant test object we need one product in the localization, not necessarily
represented by a strict span in the model. Fibrant sources suffice since
every object is weakly equivalent to its fibrant replacement. -/
@[expose] def LocalizedWeakExponential {P Z Y X : M} (p : P ⟶ Z) (q : P ⟶ Y) (e : P ⟶ X) : Prop :=
  ∃ h : IsLimit (BinaryFan.mk ((Q[M]).map p) ((Q[M]).map q)),
    ∀ (W : M) [IsFibrant W], ∃ (V : (weakEquivalences M).Localization)
      (a : V ⟶ (Q[M]).obj W) (b : V ⟶ (Q[M]).obj Y), Nonempty (IsLimit (BinaryFan.mk a b)) ∧
        Function.Bijective (fun f : (Q[M]).obj W ⟶ (Q[M]).obj Z ↦
          BinaryFan.IsLimit.lift h (a ≫ f) b ≫ (Q[M]).map e)

/-- To pass from strict tests to localized tests it suffices to have a
strict product representative for every fibrant test source. -/
theorem ModelWeakExponential.localized_of_products {P Z Y X : M}
    {p : P ⟶ Z} {q : P ⟶ Y} {e : P ⟶ X} (h : ModelWeakExponential p q e)
    (products : ∀ (W : M) [IsFibrant W], ∃ (V : M) (a : V ⟶ W) (b : V ⟶ Y),
      PresentsHomotopyProduct a b) : LocalizedWeakExponential p q e := by
  obtain ⟨h, hw⟩ := h
  refine ⟨h, fun W _ ↦ ?_⟩
  obtain ⟨V, a, b, t⟩ := products W
  exact ⟨(Q[M]).obj V, (Q[M]).map a, (Q[M]).map b, t, hw a b t⟩

/-- When `Y` is fibrant the strict tests in `ModelWeakExponential` already
supply these localized products. No fibrancy of `Z`, `P` or `X` is used. -/
theorem ModelWeakExponential.localized {P Z Y X : M} [IsFibrant Y]
    {p : P ⟶ Z} {q : P ⟶ Y} {e : P ⟶ X} (h : ModelWeakExponential p q e) :
    LocalizedWeakExponential p q e :=
  h.localized_of_products fun W _ ↦ ⟨W ⨯ Y, prod.fst, prod.snd, fibrantProduct_isHomotopyProduct W Y⟩

private theorem test_of_iso {D : Type*} [Category* D] {L : D ⥤ D} {z x V W : D}
    (g : L.obj z ⟶ x) (i : V ≅ W)
    (h : Function.Bijective (fun f : V ⟶ z ↦ L.map f ≫ g)) :
    Function.Bijective (fun f : W ⟶ z ↦ L.map f ≫ g) := by
  let s := i.symm.homCongr (Iso.refl z)
  let t := (L.mapIso i).homCongr (Iso.refl x)
  have eq : (fun f : W ⟶ z ↦ L.map f ≫ g) = t ∘ (fun f : V ⟶ z ↦ L.map f ≫ g) ∘ s := by
    funext f
    simp only [s, t, Function.comp_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
      Iso.symm_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [eq]
  exact t.bijective.comp (h.comp s.bijective)

/-- Transport the localized tests to another localization and arbitrary test
sources, using the natural product projections there. -/
theorem LocalizedWeakExponential.bijective {P Z Y X : M}
    {p : P ⟶ Z} {q : P ⟶ Y} {e : P ⟶ X} (h : LocalizedWeakExponential p q e)
    {D : Type*} [Category* D] (R : M ⥤ D) [R.IsLocalization (weakEquivalences M)]
    {z : D} (i : R.obj Z ≅ z) {L : D ⥤ D} (π : L ⟶ 𝟭 D)
    (ρ : L ⟶ (Functor.const D).obj (R.obj Y))
    (hl : ∀ W, Nonempty (IsLimit (BinaryFan.mk (π.app W) (ρ.app W))))
    (k : L.obj z ⟶ R.obj P) (hk₁ : k ≫ R.map p ≫ i.hom = π.app z)
    (hk₂ : k ≫ R.map q = ρ.app z) (W : D) :
    Function.Bijective (fun f : W ⟶ z ↦ L.map f ≫ k ≫ R.map e) := by
  let := Localization.essSurj R (weakEquivalences M)
  let T := R.objPreimage W
  let U := FibrantObject.HoCat.resolutionObj T
  let j : R.obj U ≅ W := (Localization.isoOfHom R (weakEquivalences M)
    (FibrantObject.HoCat.iResolutionObj T) (mem_weakEquivalences _)).symm ≪≫ R.objObjPreimageIso W
  apply test_of_iso _ j
  obtain ⟨hp, hw⟩ := h
  obtain ⟨V, a, b, ⟨hv⟩, ht⟩ := hw U
  let E := Localization.Construction.lift R (Localization.inverts R (weakEquivalences M))
  have fac {A B : M} (f : A ⟶ B) : E.map ((Q[M]).map f) = R.map f := by
    have he : Q[M] ⋙ E = R := Localization.Construction.fac _ _
    simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
      CategoryTheory.Functor.congr_hom he f
  rw [← fac p] at hk₁
  rw [← fac q] at hk₂
  rw [← fac e]
  exact bijective_productTest_of_equivalence E ((Q[M]).map e) hp hv ht i π ρ
    (hl _).some k hk₁ hk₂

end Localized

section DiagramEdges

/-- Package a cylinder with prescribed endpoints as a diagram edge. -/
def diagramEdgeOfCylinder {X Y : SSet.{t}} {F G : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G) : DiagramEdge F G :=
  ⟨SSet.yonedaEquiv (curry H),
    (LeftExtension.curry_edge_face H 1).trans (congrArg diagramVertex h₀),
    (LeftExtension.curry_edge_face H 0).trans (congrArg diagramVertex h₁)⟩

theorem diagramEdgeCylinder_ofCylinder {X Y : SSet.{t}} {F G : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G) :
    diagramEdgeCylinder (diagramEdgeOfCylinder H h₀ h₁) = H := by
  change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H))) = H
  rw [Equiv.symm_apply_apply, uncurry_curry]

theorem diagramEdgeCylinder_ι₀ {X Y : SSet.{t}} {F G : X ⟶ Y} (e : DiagramEdge F G) :
    SSet.ι₀ ≫ diagramEdgeCylinder e = F :=
  (homotopyOfDiagramEdge e).h₀

theorem diagramEdgeCylinder_ι₁ {X Y : SSet.{t}} {F G : X ⟶ Y} (e : DiagramEdge F G) :
    SSet.ι₁ ≫ diagramEdgeCylinder e = G :=
  (homotopyOfDiagramEdge e).h₁

/-- Precompose a diagram edge with a simplicial map. -/
def DiagramEdge.whiskerLeft {W X Y : SSet.{t}} (q : W ⟶ X) {F G : X ⟶ Y}
    (e : DiagramEdge F G) : DiagramEdge (q ≫ F) (q ≫ G) :=
  diagramEdgeOfCylinder ((q ▷ (Δ[1] : SSet.{t})) ≫ diagramEdgeCylinder e)
    (by rw [SSet.ι₀_comp_assoc, diagramEdgeCylinder_ι₀])
    (by rw [SSet.ι₁_comp_assoc, diagramEdgeCylinder_ι₁])

theorem DiagramEdge.component_whiskerLeft {W X Y : SSet.{t}} (q : W ⟶ X) {F G : X ⟶ Y}
    (e : DiagramEdge F G) (w : W _⦋0⦌) :
    DiagramEdge.component (DiagramEdge.whiskerLeft q e) w =
      DiagramEdge.component e (q.app (op ⦋0⦌) w) := by
  apply SSet.Edge.ext
  rw [component_simplex, component_simplex, DiagramEdge.whiskerLeft,
    diagramEdgeCylinder_ofCylinder, ← Category.assoc]
  have h : lift (SSet.const w) (𝟙 (Δ[1] : SSet.{t})) ≫ (q ▷ (Δ[1] : SSet.{t})) =
      lift (SSet.const (q.app (op ⦋0⦌) w)) (𝟙 (Δ[1] : SSet.{t})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [h]

private theorem component_eq_ofSimplicialObjectHomotopy {X Y : SSet.{t}} {F G : X ⟶ Y}
    (e : DiagramEdge F G) (x : X _⦋0⦌) :
    Edge.ofSimplicialObjectHomotopy (homotopyOfDiagramEdge e).toSimplicialObjectHomotopy x =
      DiagramEdge.component e x := by
  apply SSet.Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda (homotopyOfDiagramEdge e) x, component_simplex,
    Equiv.symm_apply_apply]
  rfl

/-- The natural transformation on homotopy categories induced by a diagram edge. -/
def DiagramEdge.natTrans {X Y : SSet.{t}} {F G : X ⟶ Y} (e : DiagramEdge F G) :
    mapHomotopyCategory F ⟶ mapHomotopyCategory G :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun x ↦ homMk (DiagramEdge.component e x))
    (fun {x y} u ↦ by
      let u' : X.Edge x y := Edge.mk u.edge u.src_eq u.tgt_eq
      let h := (homotopyOfDiagramEdge e).toSimplicialObjectHomotopy
      change homMk (u'.map F) ≫ homMk (DiagramEdge.component e y) =
        homMk (DiagramEdge.component e x) ≫ homMk (u'.map G)
      rw [← component_eq_ofSimplicialObjectHomotopy e x,
        ← component_eq_ofSimplicialObjectHomotopy e y]
      exact (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy h u')).trans
        (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' h u')).symm)

@[simp]
theorem DiagramEdge.natTrans_app_mk {X Y : SSet.{t}} {F G : X ⟶ Y} (e : DiagramEdge F G)
    (x : X _⦋0⦌) :
    (DiagramEdge.natTrans e).app (HomotopyCategory.mk x) = homMk (DiagramEdge.component e x) := by
  rfl

end DiagramEdges

section Labels
variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
  {C : SSet.{max u v w b}} {d : ModelDiagram A M}
  {r : ModelNerve.{v,w,max u b} M ⟶ C} {mul : C ⊗ C ⟶ C}

section Arrows
variable {C : SSet.{max v w b}} {r : ModelNerve.{v,w,b} M ⟶ C}

private theorem component_realize {B : Type (max v w b)} [SmallCategory B]
    {F G : B ⥤ M} (α : F ⟶ G) {T U : nerve B ⟶ C} (s : DiagramEdge T U)
    (hs : diagramEdgeCylinder s = realizeNatTrans.{v,w,b} α r) (j : B) :
    (DiagramEdge.component s (nerveEquiv.symm j)).edge =
      r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (α.app j))) := by
  rw [component_simplex, hs, realizeNatTrans]
  change cylinderEdge (nerveNatTransCylinder _ ≫ r) _ = _
  rw [cylinderEdge_comp, cylinderEdge_nerveNatTransCylinder]
  rfl

private theorem realized_component {S T : C _⦋0⦌} (e : C.Edge S T) {U V : M} (f : U ⟶ V)
    (h : e.edge = r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f)))
    (hS : HomotopyCategory.mk S = (realizationFunctor.{v,w,b} r).obj U)
    (hT : HomotopyCategory.mk T = (realizationFunctor.{v,w,b} r).obj V) :
    eqToHom hS ≫ (realizationFunctor.{v,w,b} r).map f ≫ eqToHom hT.symm = homMk e := by
  let g := (nerve.edgeMk (AsSmall.up.map f)).map r
  exact homMk_transport (e := e) (e' := g) (congrArg HomotopyCategory.objEquiv hS.symm)
    (congrArg HomotopyCategory.objEquiv hT.symm) h.symm

end Arrows

set_option quotPrecheck false
set_option hygiene false in
local notation "J[" a "]" => (diagonal (ULift.up a : Raised.{u,max v w b} A))
set_option hygiene false in
local notation "R" => realizationFunctor.{v,w,max u b} r
set_option hygiene false in
local notation "Z[" a "]" => HomotopyCategory.mk ((ModelDiagram.realizedZ.{u,v,w,b} d r).app
  (op ⦋0⦌) (nerveEquiv.symm (op (ULift.up a))))
set_option hygiene false in
local notation "Y[" a "]" => HomotopyCategory.mk ((ModelDiagram.realizedY.{u,v,w,b} d r).app
  (op ⦋0⦌) (nerveEquiv.symm (ULift.up a)))
set_option hygiene false in
local notation "L[" a "]" => mapHomotopyCategory (atPoint C (SSet.yonedaEquiv.symm
  ((ModelDiagram.realizedY.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up a)))) ≫ mul)

private theorem labelP (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) (a : A) :
    HomotopyCategory.mk ((ModelDiagram.realizedP.{u,v,w,b} d r).app (op ⦋0⦌)
      (nerveEquiv.symm J[a])) = (R).obj (d.P.obj (diagonal a)) := by
  apply congrArg HomotopyCategory.mk
  apply congrArg (r.app (op ⦋0⦌) ·)
  exact ComposableArrows.ext₀ rfl

private theorem labelZ (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) (a : A) :
    Z[a] = (R).obj (d.Z.obj (op a)) := by
  apply congrArg HomotopyCategory.mk
  apply congrArg (r.app (op ⦋0⦌) ·)
  exact ComposableArrows.ext₀ rfl

/-- The label of `Y(a)` in the realized diagram agrees with its image under the functor. -/
theorem ModelDiagram.realizedY_obj (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) (a : A) :
    Y[a] = (R).obj (d.Y.obj a) := by
  apply congrArg HomotopyCategory.mk
  apply congrArg (r.app (op ⦋0⦌) ·)
  exact ComposableArrows.ext₀ rfl

/-- The two supplied product projections are the components of natural
product projections for multiplication by the realized `Y(a)` on `hC`. -/
@[expose] def ProductComparison.CartesianAt (p : ProductComparison.{u,v,w,b} d r mul) (a : A) : Prop :=
  let t := eqToHom (congrArg HomotopyCategory.mk (ModelDiagram.diagonalProduct.{u,v,w,b} d r mul a))
  ∃ (π : L[a] ⟶ 𝟭 C.HomotopyCategory) (ρ : L[a] ⟶ (Functor.const _).obj ((R).obj (d.Y.obj a))),
    (∀ W, Nonempty (IsLimit (BinaryFan.mk (π.app W) (ρ.app W)))) ∧
    t ≫ homMk (DiagramEdge.component p.firstProjection (nerveEquiv.symm J[a])) = π.app Z[a] ∧
    t ≫ homMk (DiagramEdge.component p.secondProjection (nerveEquiv.symm J[a])) ≫
      eqToHom (ModelDiagram.realizedY_obj.{u,v,w,b} d r a) = ρ.app Z[a]

variable [C.Quasicategory] [ModelCategory M]

/-- A localized weak exponential makes the prescribed diagonal test bijective.
The realization is required to present the weak-equivalence localization on
homotopy categories, and multiplication to carry the indicated projections. -/
theorem ProductComparison.diagonalTest_bijective
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    [hR : (R).IsLocalization (weakEquivalences M)] (a : A) (hc : p.CartesianAt a)
    (hw : LocalizedWeakExponential (d.fst.app (diagonal a)) (d.snd.app (diagonal a))
      (d.eval.app (diagonal a))) (W : C.HomotopyCategory) :
    Function.Bijective (p.diagonalTest hp a W) := by
  let j := nerveEquiv.symm J[a]
  let t := eqToHom (congrArg HomotopyCategory.mk (ModelDiagram.diagonalProduct.{u,v,w,b} d r mul a))
  let q := homMk (DiagramEdge.component (p.transport hp).inverse j)
  let k := t ≫ q ≫ eqToHom (labelP.{u,v,w,b} d r a)
  let i := eqToIso (labelZ.{u,v,w,b} d r a).symm
  obtain ⟨π, ρ, hl, h₁, h₂⟩ := hc
  obtain ⟨q₁, q₂⟩ := p.inverse_projections hp j
  have hf := realized_component (r := r) (DiagramEdge.component p.originalFirst j)
    (d.fst.app (diagonal a)) (component_realize _ _ p.firstLabel J[a])
    (labelP.{u,v,w,b} d r a) (labelZ.{u,v,w,b} d r a)
  have hg := realized_component (r := r) (DiagramEdge.component p.originalSecond j)
    (d.snd.app (diagonal a)) (component_realize _ _ p.secondLabel J[a])
    (labelP.{u,v,w,b} d r a) (ModelDiagram.realizedY_obj.{u,v,w,b} d r a)
  have he := realized_component (r := r) (ModelDiagram.evaluationEdge.{u,v,w,b} d r J[a])
    (d.eval.app (diagonal a)) (ModelDiagram.evaluationEdge_edge.{u,v,w,b} d r J[a])
    (labelP.{u,v,w,b} d r a) rfl
  rw [eqToHom_refl, Category.comp_id] at he
  have hk₁ : k ≫ (R).map (d.fst.app (diagonal a)) ≫ i.hom = π.app Z[a] := by
    unfold k i q
    rw [Category.assoc, Category.assoc, eqToIso.hom, hf, q₁]
    exact h₁
  have hk₂ : k ≫ (R).map (d.snd.app (diagonal a)) = ρ.app Z[a] := by
    rw [← h₂, ← q₂, ← hg]
    simp only [k, q, t, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have test := hw.bijective R i π ρ hl k hk₁ hk₂ W
  unfold k at test
  simp only [Category.assoc, he] at test
  exact test

/-- The original mapping-family mate satisfies the diagonal criterion of
A.3.6.15 by the weak exponential condition of A.3.6.1. -/
theorem ProductComparison.diagonalEquivalences_of_localized
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    [hR : (R).IsLocalization (weakEquivalences M)] (P : ProductAdjointFamily mul)
    (hc : ∀ a, p.CartesianAt a)
    (hw : ∀ a, LocalizedWeakExponential (d.fst.app (diagonal a)) (d.snd.app (diagonal a))
      (d.eval.app (diagonal a))) :
    DiagonalEquivalences (p.matePoint hp (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
      (P.realizedEndMate.{u,v,w,b} d r)) :=
  (p.diagonalEquivalences_iff hp P).2 fun a ↦ p.diagonalTest_bijective hp a (hc a) (hw a)

end Labels

section CartesianMultiplication

/-- Natural product projections for `mul : C ⊗ C ⟶ C` exhibiting `mul` as the
binary product on `C.HomotopyCategory`. -/
structure CartesianMultiplication {C : SSet.{t}} (mul : C ⊗ C ⟶ C) where
  fstProj : DiagramEdge mul (fst C C)
  sndProj : DiagramEdge mul (snd C C)
  isLimit : ∀ p : (C ⊗ C) _⦋0⦌,
    IsLimit (BinaryFan.mk
      (homMk (DiagramEdge.component fstProj p))
      (homMk (DiagramEdge.component sndProj p)))

section ProductHomotopy

private theorem quasicategory_tensor {X Y : SSet.{t}} [X.Quasicategory] [Y.Quasicategory] :
    (X ⊗ Y).Quasicategory where
  hornFilling' {_ _} σ h₀ hₙ := by
    obtain ⟨a, ha⟩ := Quasicategory.hornFilling h₀ hₙ (σ ≫ fst X Y)
    obtain ⟨b, hb⟩ := Quasicategory.hornFilling h₀ hₙ (σ ≫ snd X Y)
    refine ⟨lift a b, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← ha]
    · rw [Category.assoc, lift_snd, ← hb]

private def unopEdge {X : SSet.{t}} {x y : X.op _⦋0⦌} (f : X.op.Edge x y) :
    X.Edge (opObjEquiv y) (opObjEquiv x) :=
  SSet.Edge.mk (opObjEquiv f.edge)
    (by simp only [SSet.δ_opObjEquiv, show (1 : Fin 2).rev = 0 from rfl, f.tgt_eq])
    (by simp only [SSet.δ_opObjEquiv, show (0 : Fin 2).rev = 1 from rfl, f.src_eq])

private def edgeOfTrunc {X : SSet.{t}} {x y : X _⦋0⦌}
    (e : ((truncation 2).obj X).Edge x y) : X.Edge x y :=
  Edge.mk e.edge e.src_eq e.tgt_eq

private theorem opHomotopyFunctor_id (X : SSet.{t})
    (x : ((truncation 2).obj X).obj (op ⟨⦋0⦌, by decide⟩)) :
    (homMk (opEdge (edgeOfTrunc (X := X) (Truncated.Edge.id x)))).op =
      𝟙 (op (HomotopyCategory.mk (opObjEquiv.symm x))) := by
  have hid : edgeOfTrunc (X := X) (Truncated.Edge.id x) = Edge.id (X := X) x :=
    Edge.ext rfl
  change (homMk (opEdge (edgeOfTrunc (X := X) (Truncated.Edge.id x)))).op = 𝟙 _
  rw [hid, opEdge_id, HomotopyCategory.homMk_id, op_id]

private theorem opHomotopyFunctor_comp (X : SSet.{t})
    {x₀ x₁ x₂ : ((truncation 2).obj X).obj (op ⟨⦋0⦌, by decide⟩)}
    {e₀₁ : Truncated.Edge x₀ x₁} {e₁₂ : Truncated.Edge x₁ x₂} {e₀₂ : Truncated.Edge x₀ x₂}
    (s : e₀₁.CompStruct e₁₂ e₀₂) :
    (homMk (opEdge (edgeOfTrunc (X := X) e₀₁))).op ≫
      (homMk (opEdge (edgeOfTrunc (X := X) e₁₂))).op =
      (homMk (opEdge (edgeOfTrunc (X := X) e₀₂))).op := by
  let t : Edge.CompStruct (edgeOfTrunc (X := X) e₀₁)
      (edgeOfTrunc (X := X) e₁₂) (edgeOfTrunc (X := X) e₀₂) :=
    Edge.CompStruct.mk s.simplex s.d₂ s.d₀ s.d₁
  have ht := opTriangle t
  change (homMk (opEdge (edgeOfTrunc (X := X) e₁₂)) ≫
    homMk (opEdge (edgeOfTrunc (X := X) e₀₁))).op =
    (homMk (opEdge (edgeOfTrunc (X := X) e₀₂))).op
  rw [homMk_comp_homMk ht]

private def opHomotopyFunctor (X : SSet.{t}) :
    X.HomotopyCategory ⥤ (X.op.HomotopyCategory)ᵒᵖ :=
  Truncated.HomotopyCategory.lift
    (fun x ↦ op (HomotopyCategory.mk (opObjEquiv.symm x)))
    (fun e ↦ (homMk (opEdge (edgeOfTrunc (X := X) e))).op)
    (opHomotopyFunctor_id X) (opHomotopyFunctor_comp X)

private theorem unopHomotopyFunctor_id (X : SSet.{t})
    (x : ((truncation 2).obj X.op).obj (op ⟨⦋0⦌, by decide⟩)) :
    (homMk (unopEdge (edgeOfTrunc (X := X.op) (Truncated.Edge.id x)))).op =
      𝟙 (op (HomotopyCategory.mk (X := X) (opObjEquiv x))) := by
  have hid : unopEdge (edgeOfTrunc (X := X.op) (Truncated.Edge.id x)) =
      Edge.id (X := X) (opObjEquiv x) := by
    apply SSet.Edge.ext
    change opObjEquiv (X.op.σ 0 x) = X.σ 0 (opObjEquiv x)
    rw [SSet.op_σ, Equiv.apply_symm_apply]
    rfl
  change (homMk (unopEdge (edgeOfTrunc (X := X.op) (Truncated.Edge.id x)))).op = 𝟙 _
  rw [hid, HomotopyCategory.homMk_id, op_id]

private theorem unopHomotopyFunctor_comp (X : SSet.{t})
    {x₀ x₁ x₂ : ((truncation 2).obj X.op).obj (op ⟨⦋0⦌, by decide⟩)}
    {e₀₁ : Truncated.Edge x₀ x₁} {e₁₂ : Truncated.Edge x₁ x₂} {e₀₂ : Truncated.Edge x₀ x₂}
    (s : e₀₁.CompStruct e₁₂ e₀₂) :
    (homMk (unopEdge (edgeOfTrunc (X := X.op) e₀₁))).op ≫
      (homMk (unopEdge (edgeOfTrunc (X := X.op) e₁₂))).op =
      (homMk (unopEdge (edgeOfTrunc (X := X.op) e₀₂))).op := by
  let f' := unopEdge (edgeOfTrunc (X := X.op) e₁₂)
  let g' := unopEdge (edgeOfTrunc (X := X.op) e₀₁)
  let h' := unopEdge (edgeOfTrunc (X := X.op) e₀₂)
  have hop : Edge.CompStruct (opEdge g') (opEdge f') (opEdge h') :=
    Edge.CompStruct.mk s.simplex
      (by rw [opEdge_edge]; exact s.d₂.trans (Equiv.symm_apply_apply _ _).symm)
      (by rw [opEdge_edge]; exact s.d₀.trans (Equiv.symm_apply_apply _ _).symm)
      (by rw [opEdge_edge]; exact s.d₁.trans (Equiv.symm_apply_apply _ _).symm)
  change (homMk f' ≫ homMk g').op = (homMk h').op
  rw [homMk_comp_homMk (unopTriangle hop)]

private def unopHomotopyFunctor (X : SSet.{t}) :
    X.op.HomotopyCategory ⥤ (X.HomotopyCategory)ᵒᵖ :=
  Truncated.HomotopyCategory.lift
    (fun x ↦ op (HomotopyCategory.mk (opObjEquiv x)))
    (fun e ↦ (homMk (unopEdge (edgeOfTrunc (X := X.op) e))).op)
    (unopHomotopyFunctor_id X) (unopHomotopyFunctor_comp X)

private theorem opHomotopyFunctor_map_homMk {X : SSet.{t}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    (opHomotopyFunctor X).map (homMk e) = (homMk (opEdge e)).op := by
  dsimp only [opHomotopyFunctor, HomotopyCategory.homMk]
  exact Truncated.HomotopyCategory.lift_map_homMk _ _
    (opHomotopyFunctor_id X) (opHomotopyFunctor_comp X) e.toTruncated

private theorem unopHomotopyFunctor_map_homMk {X : SSet.{t}} {x y : X.op _⦋0⦌} (e : X.op.Edge x y) :
    (unopHomotopyFunctor X).map (homMk e) = (homMk (unopEdge e)).op := by
  dsimp only [unopHomotopyFunctor, HomotopyCategory.homMk]
  exact Truncated.HomotopyCategory.lift_map_homMk _ _
    (unopHomotopyFunctor_id X) (unopHomotopyFunctor_comp X) e.toTruncated

private def opHomEquiv (X : SSet.{t}) [X.Quasicategory] (x y : X _⦋0⦌) :
    (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk (opObjEquiv.symm y) ⟶ HomotopyCategory.mk (opObjEquiv.symm x)) where
  toFun f := ((opHomotopyFunctor X).map f).unop
  invFun g := ((unopHomotopyFunctor X).map g).unop
  left_inv f := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    dsimp only
    rw [opHomotopyFunctor_map_homMk, Quiver.Hom.unop_op, unopHomotopyFunctor_map_homMk,
      Quiver.Hom.unop_op]
    exact congrArg homMk (SSet.Edge.ext (Equiv.apply_symm_apply _ _))
  right_inv g := by
    let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    dsimp only
    rw [unopHomotopyFunctor_map_homMk, Quiver.Hom.unop_op, opHomotopyFunctor_map_homMk,
      Quiver.Hom.unop_op]
    exact eq_of_heq (homMk_heq _ _ (Equiv.symm_apply_apply _ _)
      (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _))

private theorem prodHom_bijective {X Y : SSet.{t}} [X.Quasicategory] [Y.Quasicategory]
    (u v : (X ⊗ Y) _⦋0⦌) :
    Function.Bijective (fun f : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v ↦
      ((mapHomotopyCategory (fst X Y)).map f, (mapHomotopyCategory (snd X Y)).map f)) := by
  let : (X ⊗ Y).Quasicategory := quasicategory_tensor
  constructor
  · intro f g eq
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
    simp only [mapHomotopyCategory_map_homMk, Prod.mk.injEq] at eq
    have hFX : (LeanFormalizations.Quasicategories.toEdgeHomotopyCategory X).map
        (homMk (e.map (fst X Y))) =
        (LeanFormalizations.Quasicategories.toEdgeHomotopyCategory X).map
          (homMk (e'.map (fst X Y))) := congrArg _ eq.1
    have hFY : (LeanFormalizations.Quasicategories.toEdgeHomotopyCategory Y).map
        (homMk (e.map (snd X Y))) =
        (LeanFormalizations.Quasicategories.toEdgeHomotopyCategory Y).map
          (homMk (e'.map (snd X Y))) := congrArg _ eq.2
    have hLift {Z : SSet.{t}} [Z.Quasicategory] {a b : Z _⦋0⦌} (d : Z.Edge a b) :
        (LeanFormalizations.Quasicategories.toEdgeHomotopyCategory Z).map (homMk d) =
          Truncated.HomotopyCategory₂.homMk d.toTruncated := by
      dsimp only [LeanFormalizations.Quasicategories.toEdgeHomotopyCategory, HomotopyCategory.homMk]
      exact Truncated.HomotopyCategory.lift_map_homMk _ _
        (fun z ↦ Truncated.HomotopyCategory₂.homMk_id (.mk z))
        (fun t ↦ t.homotopyCategory₂_fac) d.toTruncated
    rw [hLift, hLift] at hFX
    rw [hLift, hLift] at hFY
    obtain ⟨t₁⟩ := Quotient.exact hFX
    obtain ⟨t₂⟩ := Quotient.exact hFY
    let v' : (X ⊗ Y) _⦋0⦌ := HomotopyCategory.objEquiv (HomotopyCategory.mk v)
    let c : e.CompStruct (Edge.id v') e' :=
      Edge.CompStruct.mk (t₁.simplex, t₂.simplex)
        (Prod.ext t₁.d₂ t₂.d₂) (Prod.ext t₁.d₀ t₂.d₀) (Prod.ext t₁.d₁ t₂.d₁)
    exact (Category.comp_id (homMk e)).symm.trans
      ((congrArg (homMk e ≫ ·) (HomotopyCategory.homMk_id v').symm).trans (homMk_comp_homMk c))
  · rintro ⟨f₁, f₂⟩
    obtain ⟨e₁, rfl⟩ := exists_edge_of_homotopyCategory_hom f₁
    obtain ⟨e₂, rfl⟩ := exists_edge_of_homotopyCategory_hom f₂
    let e : (X ⊗ Y).Edge u v := Edge.mk (e₁.edge, e₂.edge)
      (Prod.ext e₁.src_eq e₂.src_eq) (Prod.ext e₁.tgt_eq e₂.tgt_eq)
    refine ⟨homMk e, Prod.ext ?_ ?_⟩
    · change homMk (e.map (fst X Y)) = homMk e₁
      exact congrArg homMk (Edge.ext rfl)
    · change homMk (e.map (snd X Y)) = homMk e₂
      exact congrArg homMk (Edge.ext rfl)

/-- A right adjoint to the diagonal functor `C ⟶ C ⊗ C` carries natural product
projections exhibiting it as the binary product on `C.HomotopyCategory`. -/
theorem CartesianMultiplication.of_diagonalAdjunction {C : SSet.{t}} [C.Quasicategory]
    {mul : C ⊗ C ⟶ C} (h : IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul) :
    Nonempty (CartesianMultiplication mul) := by
  let Δ : C ⟶ C ⊗ C := lift (𝟙 C) (𝟙 C)
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (C ⊗ C).op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
  let ε := ηop.opCounit
  let εEdge : DiagramEdge (mul ≫ Δ) (𝟙 (C ⊗ C)) :=
    diagramEdgeOfCylinder ε.h ε.h₀ ε.h₁
  let fstProj : DiagramEdge mul (fst C C) :=
    diagramEdgeOfCylinder (ε.h ≫ fst C C)
      (by rw [← Category.assoc, ε.h₀, Category.assoc, lift_fst, Category.comp_id])
      (by rw [← Category.assoc, ε.h₁, Category.id_comp])
  let sndProj : DiagramEdge mul (snd C C) :=
    diagramEdgeOfCylinder (ε.h ≫ snd C C)
      (by rw [← Category.assoc, ε.h₀, Category.assoc, lift_snd, Category.comp_id])
      (by rw [← Category.assoc, ε.h₁, Category.id_comp])
  have hεComp (p : (C ⊗ C) _⦋0⦌) :
      (opEdge (DiagramEdge.component εEdge p)).edge =
        (ηop.component (opObjEquiv.symm p)).edge := by
    have hC := congrArg SSet.yonedaEquiv (ηop.component_yoneda (opObjEquiv.symm p))
    rw [Equiv.apply_symm_apply] at hC
    rw [hC, opEdge_edge, component_simplex, diagramEdgeCylinder_ofCylinder]
    let s : (Δ[1] : SSet.{t}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let c := (SSet.const (opObjEquiv.symm p) : (Δ[1] : SSet.{t}) ⟶ (C ⊗ C).op).app (op ⦋1⦌) s
    change opObjEquiv.symm (opObjEquiv (ηop.h.app (op ⦋1⦌)
        (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s)))) =
      ηop.h.app (op ⦋1⦌) (c, s)
    rw [Equiv.symm_apply_apply]
    apply congrArg (fun u : (Δ[1] : SSet.{t}) _⦋1⦌ ↦ ηop.h.app (op ⦋1⦌) (c, u))
    apply stdSimplex.ext
    intro j
    rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
    exact Fin.rev_rev j
  have hFstMap (p : (C ⊗ C) _⦋0⦌) :
      (DiagramEdge.component εEdge p).map (fst C C) = DiagramEdge.component fstProj p := by
    apply SSet.Edge.ext
    rw [SSet.Edge.map_edge, component_simplex, component_simplex,
      diagramEdgeCylinder_ofCylinder, diagramEdgeCylinder_ofCylinder,
      ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((fst C C).app (op ⦋1⦌)) (SSet.yonedaEquiv_comp _ _).symm
  have hSndMap (p : (C ⊗ C) _⦋0⦌) :
      (DiagramEdge.component εEdge p).map (snd C C) = DiagramEdge.component sndProj p := by
    apply SSet.Edge.ext
    rw [SSet.Edge.map_edge, component_simplex, component_simplex,
      diagramEdgeCylinder_ofCylinder, diagramEdgeCylinder_ofCylinder,
      ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((snd C C).app (op ⦋1⦌)) (SSet.yonedaEquiv_comp _ _).symm
  refine ⟨⟨fstProj, sndProj, fun pxy ↦ ?_⟩⟩
  suffices hbij : ∀ W : C.HomotopyCategory,
      Function.Bijective (fun f : W ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
        (f ≫ homMk (DiagramEdge.component fstProj pxy),
         f ≫ homMk (DiagramEdge.component sndProj pxy))) by
    refine BinaryFan.isLimitMk
      (fun s ↦ ((hbij s.pt).2 (s.fst, s.snd)).choose)
      (fun s ↦ congrArg Prod.fst (((hbij s.pt).2 (s.fst, s.snd)).choose_spec))
      (fun s ↦ congrArg Prod.snd (((hbij s.pt).2 (s.fst, s.snd)).choose_spec))
      (fun s m h₁ h₂ ↦ (hbij s.pt).1
        ((Prod.ext h₁ h₂).trans (((hbij s.pt).2 (s.fst, s.snd)).choose_spec).symm))
  intro W
  induction W using HomotopyCategory.rec with
  | mk w =>
    let pww : (C ⊗ C) _⦋0⦌ := (w, w)
    have hUnit := bijective_ordinaryUnit ηop hηop
      (HomotopyCategory.mk (opObjEquiv.symm pxy)) (HomotopyCategory.mk (opObjEquiv.symm w))
    let eSrc := opHomEquiv C w (mul.app (op ⦋0⦌) pxy)
    let eMid := opHomEquiv (C ⊗ C) pww pxy
    have hMidBij : Function.Bijective (fun f : HomotopyCategory.mk w ⟶
          HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
        (mapHomotopyCategory Δ).map f ≫ homMk (DiagramEdge.component εEdge pxy)) := by
      rw [← eMid.bijective.of_comp_iff']
      suffices heq : eMid ∘ (fun f : HomotopyCategory.mk w ⟶
            HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          (mapHomotopyCategory Δ).map f ≫ homMk (DiagramEdge.component εEdge pxy)) =
          (fun g ↦ (ordinaryUnit ηop).app (HomotopyCategory.mk (opObjEquiv.symm pxy)) ≫
            (mapHomotopyCategory (opFunctor.map Δ)).map g) ∘ eSrc by
        rw [heq]
        exact hUnit.comp eSrc.bijective
      funext f
      obtain ⟨ef, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      dsimp only [Function.comp_apply, eSrc, eMid, opHomEquiv, Equiv.coe_fn_mk]
      rw [mapHomotopyCategory_map_homMk, Functor.map_comp,
        opHomotopyFunctor_map_homMk, opHomotopyFunctor_map_homMk, opHomotopyFunctor_map_homMk]
      change homMk (opEdge (DiagramEdge.component εEdge pxy)) ≫ homMk (opEdge (ef.map Δ)) =
        (ordinaryUnit ηop).app (HomotopyCategory.mk (opObjEquiv.symm pxy)) ≫
          (mapHomotopyCategory (opFunctor.map Δ)).map (homMk (opEdge ef))
      rw [ordinaryUnit_app, mapHomotopyCategory_map_homMk]
      have h₁' : homMk (opEdge (DiagramEdge.component εEdge pxy)) =
          homMk (ηop.component (opObjEquiv.symm pxy)) :=
        congrArg homMk (SSet.Edge.ext (hεComp pxy))
      have h₂' : opEdge (ef.map Δ) = (opEdge ef).map (opFunctor.map Δ) :=
        SSet.Edge.ext rfl
      rw [h₁', h₂']
    have hComp : Function.Bijective
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          ((mapHomotopyCategory (fst C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)),
           (mapHomotopyCategory (snd C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)))) :=
      (prodHom_bijective pww pxy).comp hMidBij
    suffices hfun :
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          (f ≫ homMk (DiagramEdge.component fstProj pxy),
           f ≫ homMk (DiagramEdge.component sndProj pxy))) =
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          ((mapHomotopyCategory (fst C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)),
           (mapHomotopyCategory (snd C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)))) by
      rwa [hfun]
    funext f
    obtain ⟨ef, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    rw [Functor.map_comp, Functor.map_comp,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk, hFstMap, hSndMap]
    have hef₁ : (ef.map Δ).map (fst C C) = ef := by
      apply SSet.Edge.ext
      change (Δ ≫ fst C C).app (op ⦋1⦌) ef.edge = ef.edge
      rw [show Δ ≫ fst C C = 𝟙 C from lift_fst _ _]
      rfl
    have hef₂ : (ef.map Δ).map (snd C C) = ef := by
      apply SSet.Edge.ext
      change (Δ ≫ snd C C).app (op ⦋1⦌) ef.edge = ef.edge
      rw [show Δ ≫ snd C C = 𝟙 C from lift_snd _ _]
      rfl
    rw [hef₁, hef₂]

end ProductHomotopy

section RealizedCartesianAt

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
  {C : SSet.{max u v w b}} {d : ModelDiagram A M}
  {r : ModelNerve.{v,w,max u b} M ⟶ C} {mul : C ⊗ C ⟶ C}

set_option quotPrecheck false
set_option hygiene false in
local notation "I" => Raised.{u,max v w b} A
set_option hygiene false in
local notation "J[" a "]" => (diagonal (ULift.up a : I))
set_option hygiene false in
local notation "R" => realizationFunctor.{v,w,max u b} r
set_option hygiene false in
local notation "Z₁" => nerveMap (first (A := I)) ≫ ModelDiagram.realizedZ.{u,v,w,b} d r
set_option hygiene false in
local notation "Y₂" => nerveMap (second (A := I)) ≫ ModelDiagram.realizedY.{u,v,w,b} d r

/-- Whisker `cm.fstProj` along the realized pair `(Z₁, Y₂)` to obtain the
first projection edge on the product diagram. -/
def CartesianMultiplication.diagramFirstProjection (cm : CartesianMultiplication mul)
    (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) :
    DiagramEdge (ModelDiagram.productDiagram.{u,v,w,b} d r mul) Z₁ :=
  diagramEdgeOfCylinder (((lift Z₁ Y₂) ▷ Δ[1]) ≫ diagramEdgeCylinder cm.fstProj)
    (by rw [SSet.ι₀_comp_assoc, diagramEdgeCylinder_ι₀]; rfl)
    (by rw [SSet.ι₁_comp_assoc, diagramEdgeCylinder_ι₁, lift_fst])

/-- Whisker `cm.sndProj` along the realized pair `(Z₁, Y₂)` to obtain the
second projection edge on the product diagram. -/
def CartesianMultiplication.diagramSecondProjection (cm : CartesianMultiplication mul)
    (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) :
    DiagramEdge (ModelDiagram.productDiagram.{u,v,w,b} d r mul) Y₂ :=
  diagramEdgeOfCylinder (((lift Z₁ Y₂) ▷ Δ[1]) ≫ diagramEdgeCylinder cm.sndProj)
    (by rw [SSet.ι₀_comp_assoc, diagramEdgeCylinder_ι₀]; rfl)
    (by rw [SSet.ι₁_comp_assoc, diagramEdgeCylinder_ι₁, lift_snd])

private theorem component_diagramFirstProjection
    (cm : CartesianMultiplication mul) (d : ModelDiagram A M)
    (r : ModelNerve.{v,w,max u b} M ⟶ C) (j : (nerve (Index I)) _⦋0⦌) :
    DiagramEdge.component (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r) j =
      DiagramEdge.component cm.fstProj ((lift Z₁ Y₂).app (op ⦋0⦌) j) := by
  rw [← DiagramEdge.component_whiskerLeft (lift Z₁ Y₂) cm.fstProj j]
  exact SSet.Edge.ext rfl

private theorem component_diagramSecondProjection
    (cm : CartesianMultiplication mul) (d : ModelDiagram A M)
    (r : ModelNerve.{v,w,max u b} M ⟶ C) (j : (nerve (Index I)) _⦋0⦌) :
    DiagramEdge.component (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r) j =
      DiagramEdge.component cm.sndProj ((lift Z₁ Y₂).app (op ⦋0⦌) j) := by
  rw [← DiagramEdge.component_whiskerLeft (lift Z₁ Y₂) cm.sndProj j]
  exact SSet.Edge.ext rfl

theorem CartesianMultiplication.component_diagramFirstProjection_edge
    (cm : CartesianMultiplication mul) (d : ModelDiagram A M)
    (r : ModelNerve.{v,w,max u b} M ⟶ C) (j : (nerve (Index I)) _⦋0⦌) :
    (DiagramEdge.component (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r) j).edge =
      (DiagramEdge.component cm.fstProj ((lift Z₁ Y₂).app (op ⦋0⦌) j)).edge :=
  congrArg SSet.Edge.edge (component_diagramFirstProjection cm d r j)

theorem CartesianMultiplication.component_diagramSecondProjection_edge
    (cm : CartesianMultiplication mul) (d : ModelDiagram A M)
    (r : ModelNerve.{v,w,max u b} M ⟶ C) (j : (nerve (Index I)) _⦋0⦌) :
    (DiagramEdge.component (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r) j).edge =
      (DiagramEdge.component cm.sndProj ((lift Z₁ Y₂).app (op ⦋0⦌) j)).edge :=
  congrArg SSet.Edge.edge (component_diagramSecondProjection cm d r j)

private theorem nonempty_compStruct_of_homMk_comp_eq {X : SSet.{t}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {e : X.Edge x y} {f : X.Edge y z} {g : X.Edge x z}
    (h : homMk e ≫ homMk f = homMk g) : Nonempty (e.CompStruct f g) := by
  let F := LeanFormalizations.Quasicategories.toEdgeHomotopyCategory X
  have hLift {a b : X _⦋0⦌} (k : X.Edge a b) :
      F.map (homMk k) = Truncated.HomotopyCategory₂.homMk k.toTruncated := by
    dsimp only [F, LeanFormalizations.Quasicategories.toEdgeHomotopyCategory,
      HomotopyCategory.homMk]
    exact Truncated.HomotopyCategory.lift_map_homMk _ _
      (fun w ↦ Truncated.HomotopyCategory₂.homMk_id (.mk w))
      (fun t ↦ t.homotopyCategory₂_fac) k.toTruncated
  have h' : Truncated.HomotopyCategory₂.homMk e.toTruncated ≫
      Truncated.HomotopyCategory₂.homMk f.toTruncated =
      Truncated.HomotopyCategory₂.homMk g.toTruncated := by
    rw [← hLift e, ← hLift f, ← hLift g, ← F.map_comp, h]
  obtain ⟨t⟩ := Truncated.Edge.CompStruct.nonempty_iff.mpr h'
  exact ⟨Edge.CompStruct.ofTruncated t⟩

/-- When the whiskered projections of a `CartesianMultiplication` form a binary
product in the diagram homotopy category, they assemble with the realized first
and second projections into a `ProductComparison`. -/
theorem CartesianMultiplication.exists_productComparison_of_diagramIsLimit [C.Quasicategory]
    (cm : CartesianMultiplication mul) (d : ModelDiagram A M)
    (r : ModelNerve.{v,w,max u b} M ⟶ C)
    (hlim : IsLimit (BinaryFan.mk
      (homMk (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r))
      (homMk (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r)))) :
    ∃ p : ProductComparison.{u,v,w,b} d r mul,
      p.firstProjection = CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r ∧
      p.secondProjection = CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r := by
  let orig₁ : DiagramEdge (ModelDiagram.realizedP.{u,v,w,b} d r) Z₁ :=
    diagramEdgeOfCylinder (ModelDiagram.realizedFst.{u,v,w,b} d r)
      (ModelDiagram.realizedFst_endpoints.{u,v,w,b} d r).1
      (ModelDiagram.realizedFst_endpoints.{u,v,w,b} d r).2
  let orig₂ : DiagramEdge (ModelDiagram.realizedP.{u,v,w,b} d r) Y₂ :=
    diagramEdgeOfCylinder (ModelDiagram.realizedSnd.{u,v,w,b} d r)
      (ModelDiagram.realizedSnd_endpoints.{u,v,w,b} d r).1
      (ModelDiagram.realizedSnd_endpoints.{u,v,w,b} d r).2
  let cHom : HomotopyCategory.mk (diagramVertex (ModelDiagram.realizedP.{u,v,w,b} d r)) ⟶
      HomotopyCategory.mk (diagramVertex (ModelDiagram.productDiagram.{u,v,w,b} d r mul)) :=
    BinaryFan.IsLimit.lift hlim (homMk orig₁) (homMk orig₂)
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom cHom
  have h₁ : homMk c ≫ homMk (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r) =
      homMk orig₁ :=
    (congrArg (· ≫ homMk (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r)) hc).trans
      (BinaryFan.IsLimit.lift_fst hlim (homMk orig₁) (homMk orig₂))
  have h₂ : homMk c ≫ homMk (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r) =
      homMk orig₂ :=
    (congrArg (· ≫ homMk (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r)) hc).trans
      (BinaryFan.IsLimit.lift_snd hlim (homMk orig₁) (homMk orig₂))
  obtain ⟨t₁⟩ := nonempty_compStruct_of_homMk_comp_eq h₁
  obtain ⟨t₂⟩ := nonempty_compStruct_of_homMk_comp_eq h₂
  exact ⟨⟨c, _, _, orig₁, orig₂, t₁, t₂,
    diagramEdgeCylinder_ofCylinder _ _ _, diagramEdgeCylinder_ofCylinder _ _ _⟩, rfl, rfl⟩

/-- Any `ProductComparison` whose diagonal projections agree in `hC` with
those of a `CartesianMultiplication` satisfies `CartesianAt`. -/
theorem CartesianMultiplication.cartesianAt (cm : CartesianMultiplication mul)
    (p : ProductComparison.{u,v,w,b} d r mul) (a : A)
    (hfst : homMk (DiagramEdge.component p.firstProjection (nerveEquiv.symm J[a])) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r)
        (nerveEquiv.symm J[a])))
    (hsnd : homMk (DiagramEdge.component p.secondProjection (nerveEquiv.symm J[a])) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r)
        (nerveEquiv.symm J[a]))) :
    p.CartesianAt a := by
  let y := (ModelDiagram.realizedY.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up a))
  let z := (ModelDiagram.realizedZ.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm (op (ULift.up a)))
  let atY := atPoint C (SSet.yonedaEquiv.symm y)
  have hConst0 (w : C _⦋0⦌) : (SSet.const y : C ⟶ C).app (op ⦋0⦌) w = y := by
    have hc := SSet.yonedaEquiv_comp (SSet.const w : Δ[0] ⟶ C) (SSet.const y : C ⟶ C)
    rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
    exact hc.symm
  have hAtY (w : C _⦋0⦌) : atY.app (op ⦋0⦌) w = ((w, y) : (C ⊗ C) _⦋0⦌) := by
    have h₁ : (atY ≫ fst C C).app (op ⦋0⦌) w = w :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (atPoint_fst C (SSet.yonedaEquiv.symm y)) _) w
    have h₂ : (atY ≫ snd C C).app (op ⦋0⦌) w = y := by
      have hs : atY ≫ snd C C = SSet.const y := by
        dsimp only [atY, atPoint]
        rw [lift_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) w).trans (hConst0 w)
    exact Prod.ext h₁ h₂
  let eFst : DiagramEdge (atY ≫ mul) (𝟙 C) :=
    diagramEdgeOfCylinder ((atY ▷ Δ[1]) ≫ diagramEdgeCylinder cm.fstProj)
      (by rw [SSet.ι₀_comp_assoc, diagramEdgeCylinder_ι₀])
      (by rw [SSet.ι₁_comp_assoc, diagramEdgeCylinder_ι₁, atPoint_fst])
  have hSndConst : atY ≫ snd C C = SSet.const y := by
    dsimp only [atY, atPoint]
    rw [lift_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let eSnd : DiagramEdge (atY ≫ mul) (SSet.const y) :=
    diagramEdgeOfCylinder ((atY ▷ Δ[1]) ≫ diagramEdgeCylinder cm.sndProj)
      (by rw [SSet.ι₀_comp_assoc, diagramEdgeCylinder_ι₀])
      (by rw [SSet.ι₁_comp_assoc, diagramEdgeCylinder_ι₁, hSndConst])
  let toId : mapHomotopyCategory (𝟙 C) ⟶ 𝟭 C.HomotopyCategory :=
    { app := fun W ↦ eqToHom (by
        induction W using HomotopyCategory.rec with
        | mk w => rfl)
      naturality := fun {V W} f ↦ by
        induction f using HomotopyCategory.hom_rec with
        | homMk e =>
          dsimp only [mapHomotopyCategory_obj_mk, mapHomotopyCategory_map_homMk,
            Functor.id_obj, Functor.id_map]
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
          exact congrArg homMk (SSet.Edge.ext rfl)
        | comp f g hf hg =>
          simp only [Functor.map_comp, Category.assoc, hg]
          rw [← Category.assoc, hf, Category.assoc] }
  let toConst : mapHomotopyCategory (SSet.const y) ⟶ (Functor.const _).obj ((R).obj (d.Y.obj a)) :=
    { app := fun W ↦ eqToHom (by
        induction W using HomotopyCategory.rec with
        | mk w =>
          exact (congrArg HomotopyCategory.mk (hConst0 w)).trans
            (ModelDiagram.realizedY_obj.{u,v,w,b} d r a))
      naturality := fun {V W} f ↦ by
        induction f using HomotopyCategory.hom_rec with
        | homMk e =>
          rename_i w₁ w₂
          have hEdge1 : ((e.map (SSet.const y)).edge : C _⦋1⦌) = (SSet.Edge.id y).edge := by
            change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = C.map (SimplexCategory.σ 0).op y
            exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map φ.op y) (Subsingleton.elim _ _)
          have hheq := homMk_heq (e.map (SSet.const y)) (SSet.Edge.id y)
            (hConst0 w₁) (hConst0 w₂) hEdge1
          have hc := conj_eqToHom_of_heq
            (congrArg HomotopyCategory.mk (hConst0 w₁))
            (congrArg HomotopyCategory.mk (hConst0 w₂)) hheq
          rw [HomotopyCategory.homMk_id, Category.comp_id] at hc
          dsimp only [mapHomotopyCategory_obj_mk, mapHomotopyCategory_map_homMk,
            Functor.const_obj_obj, Functor.const_obj_map]
          rw [Category.comp_id,
            ← eqToHom_trans (congrArg HomotopyCategory.mk (hConst0 w₂))
              (ModelDiagram.realizedY_obj.{u,v,w,b} d r a),
            ← Category.assoc, hc]
        | comp f g hf hg =>
          simp only [Functor.map_comp, Category.assoc, hg]
          rw [← Category.assoc, hf, Category.assoc] }
  let π : mapHomotopyCategory (atY ≫ mul) ⟶ 𝟭 C.HomotopyCategory :=
    DiagramEdge.natTrans eFst ≫ toId
  let ρ : mapHomotopyCategory (atY ≫ mul) ⟶ (Functor.const _).obj ((R).obj (d.Y.obj a)) :=
    DiagramEdge.natTrans eSnd ≫ toConst
  have hπ_mk (w : C _⦋0⦌) :
      π.app (HomotopyCategory.mk w) =
        eqToHom (congrArg HomotopyCategory.mk (congrArg (mul.app (op ⦋0⦌)) (hAtY w))) ≫
          homMk (DiagramEdge.component cm.fstProj ((w, y) : (C ⊗ C) _⦋0⦌)) := by
    have htoId : toId.app (HomotopyCategory.mk w) = 𝟙 (HomotopyCategory.mk w) :=
      eqToHom_refl (HomotopyCategory.mk w) rfl
    have hEdgeEq : (DiagramEdge.component eFst w).edge =
        (DiagramEdge.component cm.fstProj ((w, y) : (C ⊗ C) _⦋0⦌)).edge := by
      rw [← hAtY w, ← DiagramEdge.component_whiskerLeft atY cm.fstProj w]
      rfl
    have hheq := homMk_heq (DiagramEdge.component eFst w)
      (DiagramEdge.component cm.fstProj ((w, y) : (C ⊗ C) _⦋0⦌))
      (congrArg (mul.app (op ⦋0⦌)) (hAtY w)) rfl hEdgeEq
    have hc := conj_eqToHom_of_heq
      (congrArg HomotopyCategory.mk (congrArg (mul.app (op ⦋0⦌)) (hAtY w))) rfl hheq
    rw [eqToHom_refl, Category.comp_id] at hc
    exact (congrArg ((DiagramEdge.natTrans eFst).app (HomotopyCategory.mk w) ≫ ·) htoId).trans
      ((Category.comp_id _).trans hc)
  have hρ_mk (w : C _⦋0⦌) :
      ρ.app (HomotopyCategory.mk w) =
        eqToHom (congrArg HomotopyCategory.mk (congrArg (mul.app (op ⦋0⦌)) (hAtY w))) ≫
          homMk (DiagramEdge.component cm.sndProj ((w, y) : (C ⊗ C) _⦋0⦌)) ≫
            eqToHom (ModelDiagram.realizedY_obj.{u,v,w,b} d r a) := by
    have hEdgeEq : (DiagramEdge.component eSnd w).edge =
        (DiagramEdge.component cm.sndProj ((w, y) : (C ⊗ C) _⦋0⦌)).edge := by
      rw [← hAtY w, ← DiagramEdge.component_whiskerLeft atY cm.sndProj w]
      rfl
    have hheq := homMk_heq (DiagramEdge.component eSnd w)
      (DiagramEdge.component cm.sndProj ((w, y) : (C ⊗ C) _⦋0⦌))
      (congrArg (mul.app (op ⦋0⦌)) (hAtY w)) (hConst0 w) hEdgeEq
    have hc := conj_eqToHom_of_heq
      (congrArg HomotopyCategory.mk (congrArg (mul.app (op ⦋0⦌)) (hAtY w)))
      (congrArg HomotopyCategory.mk (hConst0 w)) hheq
    let rEq := eqToHom (ModelDiagram.realizedY_obj.{u,v,w,b} d r a)
    have hc' := congrArg (· ≫ rEq) hc
    have hlhs : ρ.app (HomotopyCategory.mk w) =
        (homMk (DiagramEdge.component eSnd w) ≫
          eqToHom (congrArg HomotopyCategory.mk (hConst0 w))) ≫ rEq := by
      change homMk (DiagramEdge.component eSnd w) ≫
          eqToHom ((congrArg HomotopyCategory.mk (hConst0 w)).trans
            (ModelDiagram.realizedY_obj.{u,v,w,b} d r a)) = _
      rw [← eqToHom_trans, ← Category.assoc]
    exact hlhs.trans (hc'.trans (Category.assoc _ _ _))
  refine ⟨π, ρ, fun W ↦ ?_, ?_, ?_⟩
  · induction W using HomotopyCategory.rec with
    | mk w =>
      let pwy : (C ⊗ C) _⦋0⦌ := (w, y)
      change Nonempty (IsLimit (BinaryFan.mk (π.app (HomotopyCategory.mk w))
        (ρ.app (HomotopyCategory.mk w))))
      rw [hπ_mk w, hρ_mk w]
      let hlim := cm.isLimit pwy
      let i₀ : HomotopyCategory.mk ((atY ≫ mul).app (op ⦋0⦌) w) ≅
          HomotopyCategory.mk (mul.app (op ⦋0⦌) pwy) :=
        eqToIso (congrArg HomotopyCategory.mk (congrArg (mul.app (op ⦋0⦌)) (hAtY w)))
      let i₂ : HomotopyCategory.mk y ≅ (R).obj (d.Y.obj a) :=
        eqToIso (ModelDiagram.realizedY_obj.{u,v,w,b} d r a)
      let p1 (s : BinaryFan ((𝟭 C.HomotopyCategory).obj (HomotopyCategory.mk w))
          (((Functor.const _).obj ((R).obj (d.Y.obj a))).obj (HomotopyCategory.mk w))) :
          s.pt ⟶ HomotopyCategory.mk ((fst C C).app (op ⦋0⦌) pwy) := s.fst
      let p2 (s : BinaryFan ((𝟭 C.HomotopyCategory).obj (HomotopyCategory.mk w))
          (((Functor.const _).obj ((R).obj (d.Y.obj a))).obj (HomotopyCategory.mk w))) :
          s.pt ⟶ HomotopyCategory.mk ((snd C C).app (op ⦋0⦌) pwy) :=
        (show s.pt ⟶ (R).obj (d.Y.obj a) from s.snd) ≫ i₂.inv
      refine ⟨BinaryFan.isLimitMk
        (fun s ↦ BinaryFan.IsLimit.lift hlim (p1 s) (p2 s) ≫ i₀.inv)
        (fun s ↦ by
          change (BinaryFan.IsLimit.lift hlim (p1 s) (p2 s) ≫ i₀.inv) ≫
            (i₀.hom ≫ homMk (DiagramEdge.component cm.fstProj pwy)) = p1 s
          rw [Category.assoc, ← Category.assoc i₀.inv, i₀.inv_hom_id, Category.id_comp]
          exact BinaryFan.IsLimit.lift_fst hlim (p1 s) (p2 s))
        (fun s ↦ by
          change (BinaryFan.IsLimit.lift hlim (p1 s) (p2 s) ≫ i₀.inv) ≫
            (i₀.hom ≫ homMk (DiagramEdge.component cm.sndProj pwy) ≫ i₂.hom) = s.snd
          rw [Category.assoc, ← Category.assoc i₀.inv, i₀.inv_hom_id, Category.id_comp,
            ← Category.assoc (BinaryFan.IsLimit.lift hlim (p1 s) (p2 s)),
            show BinaryFan.IsLimit.lift hlim (p1 s) (p2 s) ≫
              homMk (DiagramEdge.component cm.sndProj pwy) = p2 s from
              BinaryFan.IsLimit.lift_snd hlim (p1 s) (p2 s)]
          dsimp only [p2]
          rw [Category.assoc, i₂.inv_hom_id, Category.comp_id])
        (fun s m h₁ h₂ ↦ by
          let m' : s.pt ⟶ HomotopyCategory.mk ((atY ≫ mul).app (op ⦋0⦌) w) := m
          change m' = BinaryFan.IsLimit.lift hlim (p1 s) (p2 s) ≫ i₀.inv
          rw [← cancel_mono i₀.hom, Category.assoc, i₀.inv_hom_id]
          refine (?_ : m' ≫ i₀.hom = BinaryFan.IsLimit.lift hlim (p1 s) (p2 s)).trans
            (Category.comp_id _).symm
          apply BinaryFan.IsLimit.hom_ext hlim
          · exact (Category.assoc m' i₀.hom _).trans
              (h₁.trans (BinaryFan.IsLimit.lift_fst hlim (p1 s) (p2 s)).symm)
          · let f3 := homMk (DiagramEdge.component cm.sndProj pwy)
            have cancel_i₂ : (f3 ≫ i₂.hom) ≫ i₂.inv = f3 :=
              (Category.assoc f3 i₂.hom i₂.inv).trans
                ((congrArg (f3 ≫ ·) i₂.hom_inv_id).trans (Category.comp_id f3))
            have step1 : m' ≫ (i₀.hom ≫ f3) = p2 s :=
              (congrArg (fun k ↦ m' ≫ (i₀.hom ≫ k)) cancel_i₂.symm).trans
                ((congrArg (m' ≫ ·) (Category.assoc i₀.hom (f3 ≫ i₂.hom) i₂.inv).symm).trans
                  ((Category.assoc m' (i₀.hom ≫ (f3 ≫ i₂.hom)) i₂.inv).symm.trans
                    (congrArg (· ≫ i₂.inv) h₂)))
            exact (Category.assoc m' i₀.hom f3).trans
              (step1.trans (BinaryFan.IsLimit.lift_snd hlim (p1 s) (p2 s)).symm))⟩
  · rw [hπ_mk z, hfst, component_diagramFirstProjection]
    rfl
  · rw [hρ_mk z, hsnd, component_diagramSecondProjection]
    rfl

private theorem isIso_of_binaryFan_comp {D : Type*} [Category* D]
    {PP PT PR ZR YR ZT YT : D} {pR : PR ⟶ ZR} {qR : PR ⟶ YR}
    {pT : PT ⟶ ZT} {qT : PT ⟶ YT}
    (hR : IsLimit (BinaryFan.mk pR qR)) (hT : IsLimit (BinaryFan.mk pT qT))
    (iP : PP ≅ PR) (iZ : ZT ≅ ZR) (iY : YT ≅ YR) (c : PP ⟶ PT)
    (hc₁ : c ≫ pT ≫ iZ.hom = iP.hom ≫ pR) (hc₂ : c ≫ qT ≫ iY.hom = iP.hom ≫ qR) :
    IsIso c := by
  let l : PT ⟶ PR := BinaryFan.IsLimit.lift hR (pT ≫ iZ.hom) (qT ≫ iY.hom)
  have hl₁ : l ≫ pR = pT ≫ iZ.hom := BinaryFan.IsLimit.lift_fst hR _ _
  have hl₂ : l ≫ qR = qT ≫ iY.hom := BinaryFan.IsLimit.lift_snd hR _ _
  let cInv : PT ⟶ PP := l ≫ iP.inv
  refine ⟨⟨cInv, ?_, ?_⟩⟩
  · dsimp only [cInv]
    rw [← cancel_mono iP.hom, Category.id_comp, Category.assoc, Category.assoc,
      iP.inv_hom_id, Category.comp_id]
    apply BinaryFan.IsLimit.hom_ext hR
    · dsimp only [BinaryFan.mk_fst]
      rw [Category.assoc, hl₁, hc₁]
    · dsimp only [BinaryFan.mk_snd]
      rw [Category.assoc, hl₂, hc₂]
  · apply BinaryFan.IsLimit.hom_ext hT
    · dsimp only [BinaryFan.mk_fst, cInv]
      rw [← cancel_mono iZ.hom, Category.id_comp, Category.assoc, Category.assoc, hc₁,
        Category.assoc l iP.inv, ← Category.assoc iP.inv, iP.inv_hom_id, Category.id_comp, hl₁]
    · dsimp only [BinaryFan.mk_snd, cInv]
      rw [← cancel_mono iY.hom, Category.id_comp, Category.assoc, Category.assoc, hc₂,
        Category.assoc l iP.inv, ← Category.assoc iP.inv, iP.inv_hom_id, Category.id_comp, hl₂]

/-- When `R` is a weak-equivalence localization and `(d.fst, d.snd)` presents
the homotopy product at `j`, any `ProductComparison` compatible with a
`CartesianMultiplication` at `j` is an equivalence at `j`. -/
theorem CartesianMultiplication.isIso_comparison [C.Quasicategory] [ModelCategory M]
    (cm : CartesianMultiplication mul) (p : ProductComparison.{u,v,w,b} d r mul)
    [hR : (R).IsLocalization (weakEquivalences M)]
    (j : (nerve (Index I)) _⦋0⦌)
    (hfst : homMk (DiagramEdge.component p.firstProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r) j))
    (hsnd : homMk (DiagramEdge.component p.secondProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r) j))
    (hprod : PresentsHomotopyProduct (d.fst.app (lowerIndex.obj (nerveEquiv j)))
      (d.snd.app (lowerIndex.obj (nerveEquiv j)))) :
    IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C j))) := by
  let idx := nerveEquiv j
  have hj : nerveEquiv.symm idx = j := nerveEquiv.symm_apply_apply j
  let idx₀ := lowerIndex.obj idx
  obtain ⟨hQ⟩ : PresentsHomotopyProduct (d.fst.app idx₀) (d.snd.app idx₀) := hprod
  let E := Localization.Construction.lift (R) (Localization.inverts (R) (weakEquivalences M))
  have fac {U V : M} (f : U ⟶ V) : E.map ((MorphismProperty.Q (weakEquivalences M)).map f) =
      (R).map f := by
    have he : MorphismProperty.Q (weakEquivalences M) ⋙ E = (R) := Localization.Construction.fac _ _
    simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
      CategoryTheory.Functor.congr_hom he f
  let hE := mapIsLimitOfPreservesOfIsLimit E _ _ hQ
  have hRlim : IsLimit (BinaryFan.mk ((R).map (d.fst.app idx₀)) ((R).map (d.snd.app idx₀))) := by
    change IsLimit (BinaryFan.mk (E.map ((MorphismProperty.Q (weakEquivalences M)).map (d.fst.app idx₀)))
      (E.map ((MorphismProperty.Q (weakEquivalences M)).map (d.snd.app idx₀)))) at hE
    rwa [fac, fac] at hE
  have hP : HomotopyCategory.mk ((ModelDiagram.realizedP.{u,v,w,b} d r).app (op ⦋0⦌) j) =
      (R).obj (d.P.obj idx₀) := by
    rw [← hj]
    apply congrArg HomotopyCategory.mk
    apply congrArg (r.app (op ⦋0⦌) ·)
    exact ComposableArrows.ext₀ rfl
  have hZ : HomotopyCategory.mk ((Z₁).app (op ⦋0⦌) j) = (R).obj (d.Z.obj (first.obj idx₀)) := by
    rw [← hj]
    apply congrArg HomotopyCategory.mk
    apply congrArg (r.app (op ⦋0⦌) ·)
    exact ComposableArrows.ext₀ rfl
  have hY : HomotopyCategory.mk ((Y₂).app (op ⦋0⦌) j) = (R).obj (d.Y.obj (second.obj idx₀)) := by
    rw [← hj]
    apply congrArg HomotopyCategory.mk
    apply congrArg (r.app (op ⦋0⦌) ·)
    exact ComposableArrows.ext₀ rfl
  have hf : eqToHom hP ≫ (R).map (d.fst.app idx₀) ≫ eqToHom hZ.symm =
      homMk (DiagramEdge.component p.originalFirst j) := by
    have hc : (DiagramEdge.component p.originalFirst j).edge =
        r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (d.fst.app idx₀))) := by
      rw [← hj]
      exact component_realize (r := r) (Functor.whiskerLeft lowerIndex d.fst)
        p.originalFirst p.firstLabel idx
    exact realized_component (r := r) (DiagramEdge.component p.originalFirst j)
      (d.fst.app idx₀) hc hP hZ
  have hg : eqToHom hP ≫ (R).map (d.snd.app idx₀) ≫ eqToHom hY.symm =
      homMk (DiagramEdge.component p.originalSecond j) := by
    have hc : (DiagramEdge.component p.originalSecond j).edge =
        r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (d.snd.app idx₀))) := by
      rw [← hj]
      exact component_realize (r := r) (Functor.whiskerLeft lowerIndex d.snd)
        p.originalSecond p.secondLabel idx
    exact realized_component (r := r) (DiagramEdge.component p.originalSecond j)
      (d.snd.app idx₀) hc hP hY
  have hTlim : IsLimit (BinaryFan.mk (homMk (DiagramEdge.component p.firstProjection j))
      (homMk (DiagramEdge.component p.secondProjection j))) := by
    rw [hfst, hsnd, component_diagramFirstProjection, component_diagramSecondProjection]
    exact cm.isLimit ((lift Z₁ Y₂).app (op ⦋0⦌) j)
  have hCompIso : IsIso (homMk (DiagramEdge.component p.comparison j)) := by
    refine isIso_of_binaryFan_comp hRlim hTlim (eqToIso hP) (eqToIso hZ) (eqToIso hY)
      (homMk (DiagramEdge.component p.comparison j)) ?_ ?_
    · rw [← Category.assoc, component_comp p.firstTriangle j, ← hf]
      simp only [eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · rw [← Category.assoc, component_comp p.secondTriangle j, ← hg]
      simp only [eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact isIso_of_same_edge (DiagramEdge.component p.comparison j)
    (p.comparison.map (PointwiseIsomorphisms.evaluation _ C j)) rfl hCompIso

/-- Combining `CartesianMultiplication.isIso_comparison` and `cartesianAt`
discharges both `hp` and `CartesianAt` in `diagonalEquivalences_of_localized`. -/
theorem CartesianMultiplication.diagonalEquivalences [C.Quasicategory] [ModelCategory M]
    (cm : CartesianMultiplication mul) (p : ProductComparison.{u,v,w,b} d r mul)
    [hR : (R).IsLocalization (weakEquivalences M)]
    (hfst : ∀ j, homMk (DiagramEdge.component p.firstProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r) j))
    (hsnd : ∀ j, homMk (DiagramEdge.component p.secondProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r) j))
    (hprod : ∀ i : Index A, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i))
    (P : ProductAdjointFamily mul)
    (hw : ∀ a, LocalizedWeakExponential (d.fst.app (diagonal a)) (d.snd.app (diagonal a))
      (d.eval.app (diagonal a))) :
    DiagonalEquivalences (p.matePoint
      (fun j ↦ CartesianMultiplication.isIso_comparison.{u,v,w,b} cm p j (hfst j) (hsnd j) (hprod _))
      (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
      (P.realizedEndMate.{u,v,w,b} d r)) :=
  p.diagonalEquivalences_of_localized
    (fun j ↦ CartesianMultiplication.isIso_comparison.{u,v,w,b} cm p j (hfst j) (hsnd j) (hprod _)) P
    (fun a ↦ CartesianMultiplication.cartesianAt.{u,v,w,b} cm p a (hfst _) (hsnd _)) hw

end RealizedCartesianAt

end CartesianMultiplication

end

end HigherToposTheory.WeakExponentialLimit
