module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
public import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AssociatedFunctorClassification
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import all HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Dual Cartesian and coCartesian classifications of a biCartesian fibration

Formalization of [HTT Warning 3.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229)
(April 9, 2017, printed p. 211, PDF p. 229), together with the dual classification predicates of
HTT Definition 3.3.2.2, arbitrary-base classifier existence via HTT Remark 3.3.2.3
(`exists_classifiesCartesianFibration` in `Chapter6/UniversalColimitsUnconditional.lean`), the
source erratum for the coCartesian clause of Definition 3.3.2.2 (Hub `#3655`, mounted for strict
diagrams in `Chapter3/QuasicategoryRelativeNerveClassification.lean`), and the edge-adjunction
complement from HTT §5.2.2 (Definition 5.2.2.1 / Corollary 5.2.2.5):

When a map of simplicial sets `p : X ⟶ S` is both a Cartesian fibration and a coCartesian fibration
(a *biCartesian fibration*), the classification terminology of HTT Definition 3.3.2.2 applies in
two distinct ways:

1. Viewed as a Cartesian fibration, `p` is classified by a contravariant functor
   `χCart : S↑ ⟶ catInfinity.op`, sending each vertex `s` to a quasicategory equivalent to the
   strict fiber `X_s` (`ClassifiesAsCartesian.exists_fiber_categoricalEquivalence`) and each edge
   `e : Δ¹ ⟶ S` to the Cartesian pullback functor `e^* : X_{e(1)} ⟶ X_{e(0)}`.
2. Viewed as a coCartesian fibration, **two variance conventions** must be distinguished
   (Hub `#3655`):
   - **Literal printed HTT Definition 3.3.2.2 (`ClassifiesAsCocartesian`)**:
     `χCocart : S↑ ⟶ catInfinity` satisfies `ClassifiesAsCartesian p.op χCocart.op`. Because the
     universal Cartesian fibration has fiber `C` over `C`, this literal clause identifies the
     vertex `χCocart(s)` with the **opposite** fiber `X_sᵒᵖ`
     (`ClassifiesAsCocartesian.exists_opposite_fiber_categoricalEquivalence`) and the edge functor
     with `(e_!)ᵒᵖ`.
   - **Corrected coCartesian classification (Hub `#3655` / HTT Proposition 3.2.5.21(3))**:
     to classify `p` by actual fibers `s ↦ X_s` and actual covariant pushforwards `e ↦ e_!`, one
     first applies the objectwise-opposite involution `catInfinityOpposite : Cat∞ ⟶ Cat∞`
     (`C ↦ Cᵒᵖ`) before taking the opposite classifying map (`ClassifiesAsCocartesianVia
     catInfinityOpposite p χ`, which is definitionally `ClassifiesCocartesianFibration p χ` from
     `Chapter5/PresentableFibrationClassifiers.lean`, bridged by
     `classifiesCocartesianFibration_iff_classifiesAsCocartesianVia`). Arbitrary small-base
     existence holds unconditionally via `exists_dualClassifications_corrected` (combining
     `exists_classifiesAsCartesian` and `exists_classifiesCocartesianFibration`), and
     `dualClassifications_corrected_edge_equivalences_tfae` /
     `dualClassifications_corrected_exists_edgeFunctor_tfae` identify the actual pushforward `e_!`
     with the functor `F` represented by `classifierEdge χCocart e` via
     `ClassifiesCocartesianFibration.areEquivalentFunctors`. On strict quasicategory diagrams
     `F : C ⥤ SSet` mounted in `Chapter3/QuasicategoryRelativeNerveClassification.lean`, this is
     also exposed directly as `ClassifiesAsCocartesianDiagram p F hF`, which holds for
     `relativeNerveProjection F` (`classifiesAsCocartesianDiagram_relativeNerveProjection`) and
     satisfies the exact bridge `ClassifiesAsCocartesianDiagram p F hF ↔
     ClassifiesAsCocartesian p (strictQuasicategoryDiagramNerve (F ⋙ SSet.opFunctor) _)`.
     Whenever a fiber `X_s` is non-self-dual (`X_s ≄ X_sᵒᵖ`), the unmodified classifying map
     `strictQuasicategoryDiagramNerve F hF` fails the literal predicate
     (`ClassifiesAsCocartesian.not_of_nonSelfDual_vertex`).
3. As an illustration / complement of Warning 3.3.2.4 via HTT §5.2.2 (Definition 5.2.2.1 /
   Corollary 5.2.2.5), for every edge `e : Δ¹ ⟶ S` the restriction `X ×_S Δ¹ ⟶ Δ¹` is biCartesian
   and presents an adjunction `e_! ⊣ e^*` rather than an equivalence; in general neither `e_!` nor
   `e^*` is a categorical equivalence, so the two classifications are genuinely distinct.

## Main results

* `IsBicartesianFibration`, `ClassifiesAsCartesian`, `ClassifiesAsCocartesian`,
  `ClassifiesAsCocartesianVia`, `ClassifiesAsCocartesianDiagram`:
  biCartesian fibrations, the literal Cartesian and coCartesian classification predicates of HTT
  Definition 3.3.2.2, the Hub `#3655` corrected parameterized predicate, and the mounted strict
  diagram corrected coCartesian predicate.
* `classifiesCartesianFibration_iff_isCartesianClassifiedBy`,
  `classifiesAsCocartesianDiagram_iff_literal_opDiagram`,
  `classifiesAsCocartesianDiagram_relativeNerveProjection`:
  exact bridge between `ClassifiesCartesianFibration` (`UniversalColimitsClassification`) and
  `IsCartesianClassifiedBy` (`QuasicategoryRelativeNerveClassification`), plus exact variance
  comparison between literal and corrected coCartesian classification.
* `ClassifiesAsCartesian.exists_fiber_categoricalEquivalence`,
  `ClassifiesAsCocartesian.exists_opposite_fiber_categoricalEquivalence`,
  `ClassifiesAsCocartesian.not_of_nonSelfDual_vertex`:
  vertex-fiber identifications showing that `ClassifiesAsCartesian` classifies `X_s` while literal
  `ClassifiesAsCocartesian` classifies `X_sᵒᵖ`, giving a direct obstruction whenever `X_s ≄ X_sᵒᵖ`.
* `exists_classifiesAsCartesian`, `exists_classifiesAsCocartesian`, `exists_dualClassifications`,
  `classifiesCocartesianFibration_iff_classifiesAsCocartesianVia`,
  `exists_dualClassifications_corrected`
  (and interval specializations `exists_classifiesAsCartesian_of_interval`,
  `exists_classifiesAsCocartesian_of_interval`, `exists_dualClassifications_of_interval`):
  over any small simplicial base `S : SSet.{u}`, every Cartesian, coCartesian, or biCartesian
  fibration unconditionally admits its classifying functor(s) under both the literal printed
  Definition 3.3.2.2 convention and the Hub `#3655` corrected `ClassifiesCocartesianFibration`
  convention.
* `IsBicartesianFibration.exists_adjoint_edge_transitions`,
  `IsBicartesianFibration.isQuasicategoryLeftAdjoint_of_associated`:
  over an arbitrary simplicial base `S`, every edge `e : Δ¹ ⟶ S` of a biCartesian fibration
  determines a coCartesian pushforward `e_!` and Cartesian pullback `e^*` with `e_! ⊣ e^*`.
* `ClassifiesAsCartesian.categoricalEquivalences_edgeFunctor_iff`,
  `ClassifiesAsCocartesian.categoricalEquivalences_edgeFunctor_iff`,
  `ClassifiesAsCocartesianDiagram.categoricalEquivalences_edgeFunctor_iff`,
  `categoricalEquivalences_correctedEdgeFunctor_iff`,
  `dualClassifications_edge_equivalences_tfae`,
  `dualClassifications_diagram_edge_equivalences_tfae`,
  `dualClassifications_corrected_edge_equivalences_tfae`,
  `dualClassifications_corrected_exists_edgeFunctor_tfae`:
  over an arbitrary simplicial base `S`, categorical equivalence of `e_!`, `e^*`, and the
  classifying edge functors (literal, corrected strict-diagram pushforward `F.map α`, and
  general-base corrected pushforward `F` representing `classifierEdge χCocart e`) coincide.
* `asymmetricProjection` (`stdSimplex.σ 1 : Δ[2] ⟶ Δ[1]`) and `trivialProjection`
  (`snd C Δ[1] : C ⊗ Δ[1] ⟶ Δ[1]`):
  concrete asymmetric non-equivalence witness and symmetric equivalence boundary contrast (while
  `Examples/BicartesianDualClassification.lean` additionally supplies a moving non-self-dual
  biCartesian witness distinguishing the literal and corrected coCartesian conventions).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.BicartesianDualClassification

noncomputable section

/-- Self-duality of `WalkingIso` fixing both objects. -/
private def walkingIsoOpFunctor : WalkingIso.{u} ⥤ WalkingIso.{u}ᵒᵖ where
  obj x := op x
  map _ := Opposite.op ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free-living isomorphism is canonically self-dual, fixing both endpoints `x₀` and `x₁`. -/
private def coherentIsoToOp : coherentIso.{u} ⟶ coherentIso.{u}.op :=
  nerveMap walkingIsoOpFunctor ≫ (nerveOpIso WalkingIso.{u}).hom

private theorem coherentIsoToOp_x₀ :
    coherentIsoToOp.{u}.app (op ⦋0⦌) coherentIso.x₀ = opObjEquiv.symm coherentIso.x₀ := by
  change (nerveOpIso WalkingIso.{u}).hom.app (op ⦋0⦌)
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₀) = _
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  exact (nerveOpIso_hom_app_obj (A := WalkingIso.{u})
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₀) 0)

private theorem coherentIsoToOp_x₁ :
    coherentIsoToOp.{u}.app (op ⦋0⦌) coherentIso.x₁ = opObjEquiv.symm coherentIso.x₁ := by
  change (nerveOpIso WalkingIso.{u}).hom.app (op ⦋0⦌)
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₁) = _
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  exact (nerveOpIso_hom_app_obj (A := WalkingIso.{u})
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₁) 0)

/-- Universe-polymorphic opposite reflection of `AreHomotopic`: two maps into a quasicategory
whose simplicial opposites are homotopic are themselves homotopic. -/
private theorem areHomotopic_of_opFunctor_map_univ {A B : SSet.{u}} [B.Quasicategory]
    {f f' : A ⟶ B} (h : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map f')) :
    AreHomotopic f f' := by
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let ι : A ⊗ coherentIso.{u} ⟶ (A.op ⊗ coherentIso.{u}).op :=
    ((opFunctorCompOpFunctorIso.app A).inv ⊗ₘ coherentIsoToOp.{u}) ≫
      (Functor.LaxMonoidal.μ SSet.opFunctor.{u} A.op coherentIso.{u})
  let H' : A ⊗ coherentIso.{u} ⟶ B :=
    ι ≫ SSet.opFunctor.map H ≫ (opFunctorCompOpFunctorIso.app B).hom
  have hAt (x : coherentIso.{u} _⦋0⦌)
      (hx : coherentIsoToOp.{u}.app (op ⦋0⦌) x = opObjEquiv.symm x)
      (g : A ⟶ B) (hg : lift (𝟙 A.op) (SSet.const x) ≫ H = SSet.opFunctor.map g) :
      lift (𝟙 A) (SSet.const x) ≫ H' = g := by
    have hLift : lift (𝟙 A) (SSet.const x) ≫ ι =
        (opFunctorCompOpFunctorIso.app A).inv ≫
          SSet.opFunctor.map (lift (𝟙 A.op) (SSet.const x)) := by
      have h1 : lift (𝟙 A) (SSet.const x) ≫
          ((opFunctorCompOpFunctorIso.app A).inv ⊗ₘ coherentIsoToOp.{u}) =
          lift (opFunctorCompOpFunctorIso.app A).inv (SSet.const (opObjEquiv.symm x)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro a
          change coherentIsoToOp.{u}.app d ((SSet.const x).app d a) =
            (SSet.const (opObjEquiv.symm x)).app d a
          have hNat := ConcreteCategory.congr_hom
            (coherentIsoToOp.{u}.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) x
          exact hNat.trans (congrArg (coherentIso.{u}.op.map _) hx)
      dsimp only [ι]
      rw [← Category.assoc, h1]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro a
      apply opObjEquiv.injective
      apply Prod.ext
      · have hFst := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.opFunctor.{u} A.op coherentIso.{u}) d)
          ⟨((opFunctorCompOpFunctorIso.app A).inv).app d a,
            (SSet.const (opObjEquiv.symm x)).app d a⟩
        exact congrArg opObjEquiv hFst
      · have hSnd := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.opFunctor.{u} A.op coherentIso.{u}) d)
          ⟨((opFunctorCompOpFunctorIso.app A).inv).app d a,
            (SSet.const (opObjEquiv.symm x)).app d a⟩
        exact congrArg opObjEquiv hSnd
    calc lift (𝟙 A) (SSet.const x) ≫ H'
        = (lift (𝟙 A) (SSet.const x) ≫ ι) ≫ SSet.opFunctor.map H ≫
            (opFunctorCompOpFunctorIso.app B).hom := by simp only [H', Category.assoc]
      _ = (opFunctorCompOpFunctorIso.app A).inv ≫
            SSet.opFunctor.map (lift (𝟙 A.op) (SSet.const x) ≫ H) ≫
            (opFunctorCompOpFunctorIso.app B).hom := by
          rw [hLift, Functor.map_comp, Category.assoc, Category.assoc]
      _ = (opFunctorCompOpFunctorIso.app A).inv ≫
            (SSet.opFunctor.map (SSet.opFunctor.map g) ≫
              (opFunctorCompOpFunctorIso.app B).hom) := by rw [hg]
      _ = g := by
          have hNat : SSet.opFunctor.map (SSet.opFunctor.map g) ≫
              (opFunctorCompOpFunctorIso.app B).hom =
              (opFunctorCompOpFunctorIso.app A).hom ≫ g :=
            opFunctorCompOpFunctorIso.{u}.hom.naturality g
          rw [hNat, Iso.inv_hom_id_assoc]
  exact (areHomotopic_iff_functionSpaceIsoClass_eq f f').2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H'
      (hAt coherentIso.x₀ coherentIsoToOp_x₀ f h₀)
      (hAt coherentIso.x₁ coherentIsoToOp_x₁ f' h₁))

private def walkingIsoLift : WalkingIso.{u} ⥤ WalkingIso.{u + 1} where
  obj w := Codiscrete.mk (ULift.up w.as.down)
  map _ := ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def walkingIsoDown : WalkingIso.{u + 1} ⥤ WalkingIso.{u} where
  obj w := Codiscrete.mk (ULift.up w.as.down)
  map _ := ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def uliftCoherentIso :
    (SSet.uliftFunctor.{u + 1, u}).obj coherentIso.{u} ≅ coherentIso.{u + 1} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ walkingIsoLift.{u}
      invFun := fun x ↦ ULift.up (x ⋙ walkingIsoDown.{u})
      left_inv := fun ⟨x⟩ ↦ by
        apply ULift.ext
        dsimp only
        apply CategoryTheory.Functor.ext
        · intro i j f; exact Subsingleton.elim _ _
        · intro i; rfl
      right_inv := fun x ↦ by
        dsimp only
        apply CategoryTheory.Functor.ext
        · intro i j f; exact Subsingleton.elim _ _
        · intro i; rfl })
    (fun _ ↦ by
      ext ⟨x⟩
      rfl)

private theorem areHomotopic_ulift_iff {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B} :
    AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g) ↔
      AreHomotopic f g := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  let cIso := uliftCoherentIso.{u}
  let μ := Functor.LaxMonoidal.μ L A coherentIso.{u}
  constructor
  · intro h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
    let H₀ : A ⊗ coherentIso.{u} ⟶ B :=
      ff.preimage ((inv μ) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom) ≫ H)
    have hAt (v₀ : coherentIso.{u} _⦋0⦌) (v₁ : coherentIso.{u + 1} _⦋0⦌)
        (hv : cIso.hom.app (op ⦋0⦌) (ULift.up v₀) = v₁) (k : A ⟶ B)
        (hk : lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H = L.map k) :
        lift (𝟙 A) (SSet.const v₀) ≫ H₀ = k := by
      apply ff.map_injective
      rw [Functor.map_comp, ff.map_preimage]
      have hPre : L.map (lift (𝟙 A) (SSet.const v₀)) ≫ inv μ ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom) =
          lift (𝟙 (L.obj A)) (SSet.const v₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · have hinv : inv μ ≫ fst (L.obj A) (L.obj coherentIso.{u}) =
              L.map (fst A coherentIso.{u}) := by
            rw [IsIso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst L A coherentIso.{u}).symm
          rw [Category.assoc, Category.assoc, tensorHom_fst, Category.comp_id, hinv,
            ← Functor.map_comp, lift_fst, L.map_id, lift_fst]
        · have hinv : inv μ ≫ snd (L.obj A) (L.obj coherentIso.{u}) =
              L.map (snd A coherentIso.{u}) := by
            rw [IsIso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd L A coherentIso.{u}).symm
          rw [Category.assoc, Category.assoc, tensorHom_snd, ← Category.assoc (inv μ), hinv,
            ← Category.assoc, ← Functor.map_comp, lift_snd, lift_snd]
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro a
          change cIso.hom.app d (ULift.up ((SSet.const v₀).app d a.down)) = (SSet.const v₁).app d a
          have hNat := ConcreteCategory.congr_hom
            (cIso.hom.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
            (ULift.up.{u + 1} v₀ : (L.obj coherentIso.{u}) _⦋0⦌)
          exact hNat.trans (congrArg (coherentIso.{u + 1}.map _) hv)
      calc L.map (lift (𝟙 A) (SSet.const v₀)) ≫ inv μ ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom) ≫ H
          = (L.map (lift (𝟙 A) (SSet.const v₀)) ≫ inv μ ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom)) ≫ H := by
            simp only [Category.assoc]
        _ = L.map k := by rw [hPre, hk]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq f g).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H₀
        (hAt coherentIso.x₀ coherentIso.x₀ (by apply ComposableArrows.ext₀; rfl) f h₀)
        (hAt coherentIso.x₁ coherentIso.x₁ (by apply ComposableArrows.ext₀; rfl) g h₁))
  · intro h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
    let H' : L.obj A ⊗ coherentIso.{u + 1} ⟶ L.obj B :=
      (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ ≫ L.map H
    have hAt (v₀ : coherentIso.{u} _⦋0⦌) (v₁ : coherentIso.{u + 1} _⦋0⦌)
        (hv : cIso.inv.app (op ⦋0⦌) v₁ = ULift.up v₀) (k : A ⟶ B)
        (hk : lift (𝟙 A) (SSet.const v₀) ≫ H = k) :
        lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H' = L.map k := by
      have hPre : lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ =
          L.map (lift (𝟙 A) (SSet.const v₀)) := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro a
        change μ.app d ⟨a, cIso.inv.app d ((SSet.const v₁).app d a)⟩ = _
        rw [HigherToposTheory.uliftTensor_app']
        apply ULift.ext
        apply Prod.ext
        · rfl
        · have hNat := ConcreteCategory.congr_hom
            (cIso.inv.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) v₁
          exact congrArg ULift.down (hNat.trans (congrArg ((L.obj coherentIso.{u}).map _) hv))
      calc lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H'
          = (lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ) ≫ L.map H := by
            simp only [H', Category.assoc]
        _ = L.map k := by rw [hPre, ← Functor.map_comp, hk]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H'
        (hAt coherentIso.x₀ coherentIso.x₀ (by apply ULift.ext; apply ComposableArrows.ext₀; rfl) f h₀)
        (hAt coherentIso.x₁ coherentIso.x₁ (by apply ULift.ext; apply ComposableArrows.ext₀; rfl) g h₁))

private theorem categoricalEquivalences_ulift_iff {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    SSet.categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u}).map f) ↔
      SSet.categoricalEquivalences f := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  constructor
  · intro hf
    obtain ⟨g', hA', hB'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hf
    let g : B ⟶ A := ff.preimage g'
    have hg : L.map g = g' := ff.map_preimage g'
    refine (SSet.categoricalEquivalences_iff_exists_inverse f).2 ⟨g, ?_, ?_⟩
    · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      apply areHomotopic_ulift_iff.1
      rw [L.map_comp, L.map_id, hg]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hA'
    · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      apply areHomotopic_ulift_iff.1
      rw [L.map_comp, L.map_id, hg]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hB'
  · intro hf
    obtain ⟨g, hA, hB⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
    refine (SSet.categoricalEquivalences_iff_exists_inverse (L.map f)).2 ⟨L.map g, ?_, ?_⟩
    · rw [← L.map_comp, ← L.map_id]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_ulift_iff.2 ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hA))
    · rw [← L.map_comp, ← L.map_id]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_ulift_iff.2 ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hB))

private theorem categoricalEquivalences_iff_of_homotopy_square {A B C D : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {f : A ⟶ B} {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}
    (hu : SSet.categoricalEquivalences u) (hv : SSet.categoricalEquivalences v)
    (h : AreHomotopic (f ≫ v) (u ≫ g)) :
    SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences g := by
  constructor
  · intro hf
    have hfv : SSet.categoricalEquivalences (f ≫ v) := SSet.categoricalEquivalences.comp_mem _ _ hf hv
    have hug : SSet.categoricalEquivalences (u ≫ g) := categoricalEquivalences_of_areHomotopic h hfv
    exact SSet.categoricalEquivalences.of_precomp _ _ hu hug
  · intro hg
    have hug : SSet.categoricalEquivalences (u ≫ g) := SSet.categoricalEquivalences.comp_mem _ _ hu hg
    have hfv : SSet.categoricalEquivalences (f ≫ v) := categoricalEquivalences_of_areHomotopic h.symm hug
    exact SSet.categoricalEquivalences.of_postcomp _ _ hv hfv

set_option backward.isDefEq.respectTransparency false in
/-- The marked pullback of `ambientMarkedUniversalProjection` along any map
`χ : S ⟶ ambientOppositeCatInfinity.{u}` is isomorphic in `MarkedSSetOver S` to the naturally
marked simplicial pullback `pullback.snd ambientUniversalProjection.{u}.hom χ`. -/
private def markedUniversalPullbackIsoNatural {S : SSet.{u + 1}}
    (χ : S ⟶ ambientOppositeCatInfinity.{u}) :
    let qPb := pullback.snd ambientUniversalProjection.{u}.hom χ
    let hqPb : IsCartesianFibration qPb :=
      isCartesianFibration_of_isPullback
        (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom χ)
        isCartesianFibration_ambientUniversalProjection.{u}
    (Over.pullback (MarkedSSet.sharp.map χ)).obj ambientMarkedUniversalProjection.{u} ≅
      MarkedSSetOver.mk (MarkedSSet.natural qPb hqPb) qPb := by
  intro qPb hqPb
  let qAmb := ambientUniversalProjection.{u}.hom
  let Mpb := (Over.pullback (MarkedSSet.sharp.map χ)).obj ambientMarkedUniversalProjection.{u}
  have hRlpPb : ∀ ⦃A B : MarkedSSet.{u + 1}⦄ (i : A ⟶ B),
      MarkedSSet.markedAnodyne i → HasLiftingProperty i Mpb.hom := by
    intro A B i hi
    have hAmb : HasLiftingProperty i ambientMarkedUniversalProjection.{u}.hom :=
      rlp_markedAnodyne_ambientMarkedUniversalProjection i hi
    constructor
    intro a b sq
    have hsq : CommSq (a ≫ pullback.fst ambientMarkedUniversalProjection.{u}.hom
          (MarkedSSet.sharp.map χ)) i ambientMarkedUniversalProjection.{u}.hom
        (b ≫ MarkedSSet.sharp.map χ) :=
      ⟨by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        exact (congrArg (· ≫ MarkedSSet.sharp.map χ) sq.w).trans (Category.assoc _ _ _)⟩
    obtain ⟨⟨l⟩⟩ := hAmb.sq_hasLift hsq
    let lPb : B ⟶ Mpb.left := pullback.lift l.l b l.fac_right
    refine CommSq.HasLift.mk' ⟨lPb, ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l.fac_left]
    · rw [Category.assoc, pullback.lift_snd]
      exact sq.w.symm
  let eForget := HigherToposTheory.forgetMarkedPullbackIso χ ambientMarkedUniversalProjection.{u}
  have hEqPb : IsPullback eForget.hom.left Mpb.hom.hom qPb (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w eForget.hom⟩
  have hEqPbInv : IsPullback eForget.inv.left qPb Mpb.hom.hom (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w eForget.inv⟩
  have hMarkIff : ∀ a : (Δ[1] : SSet.{u + 1}) ⟶ Mpb.left.obj,
      a ∈ Mpb.left.marked ↔ IsCartesianEdge Mpb.hom.hom a := by
    intro a
    obtain ⟨hMpbCart, hMpbMark⟩ :=
      (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Mpb.left Mpb.hom.hom).1 hRlpPb
    have hMem : ∀ {M N : MarkedSSet.{u + 1}} (h : M = N)
        {k : (Δ[1] : SSet.{u + 1}) ⟶ M.obj},
        k ∈ M.marked ↔ k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
      rintro M _ rfl k; simp only [eqToHom_refl, Category.comp_id]
    exact Iff.trans
      (by simpa only [eqToHom_refl, Category.comp_id] using hMem hMpbMark (k := a))
      (MarkedSSet.mem_natural_marked_iff hMpbCart a)
  refine Over.isoMk
    { hom := ⟨eForget.hom.left, fun {a} ha ↦
        isCartesianEdge_of_isPullback hEqPbInv (a ≫ eForget.hom.left) (by
          have hEq : (a ≫ eForget.hom.left) ≫ eForget.inv.left = a :=
            (Category.assoc _ _ _).trans
              ((congrArg (a ≫ ·) (congrArg Over.Hom.left eForget.hom_inv_id)).trans
                (Category.comp_id a))
          exact hEq.symm ▸ (hMarkIff a).1 ha)⟩
      inv := ⟨eForget.inv.left, fun {b} hb ↦
        (hMarkIff (b ≫ eForget.inv.left)).2
          (isCartesianEdge_of_isPullback hEqPb (b ≫ eForget.inv.left) (by
            have hEq : (b ≫ eForget.inv.left) ≫ eForget.hom.left = b :=
              (Category.assoc _ _ _).trans
                ((congrArg (b ≫ ·) (congrArg Over.Hom.left eForget.inv_hom_id)).trans
                  (Category.comp_id b))
            exact hEq.symm ▸ hb))⟩
      hom_inv_id := by
        apply MarkedSSet.hom_ext
        exact congrArg Over.Hom.left eForget.hom_inv_id
      inv_hom_id := by
        apply MarkedSSet.hom_ext
        exact congrArg Over.Hom.left eForget.inv_hom_id } ?_
  apply MarkedSSet.hom_ext
  exact Over.w eForget.hom

/-! ### Section 1: Dual classification predicates (HTT Definition 3.3.2.2, Warning 3.3.2.4, Hub #3655) -/

/-- A map of simplicial sets is a *biCartesian fibration* if it is simultaneously a Cartesian
fibration and a coCartesian fibration (HTT Warning 3.3.2.4). -/
@[expose] def IsBicartesianFibration {E S : SSet.{u}} (p : E ⟶ S) : Prop :=
  IsCartesianFibration p ∧ IsCocartesianFibration p

/-- **HTT Definition 3.3.2.2 (Cartesian clause).** A functor
`χ : S↑ ⟶ catInfinity.{u}.op` classifies a Cartesian fibration `p : E ⟶ S` if `p` is a Cartesian
fibration and `χ ≫ catInfinity.oppositeIso.hom : S↑ ⟶ ambientOppositeCatInfinity.{u}` classifies
`p` in the sense of `ClassifiesCartesianFibration`. -/
@[expose] def ClassifiesAsCartesian {E S : SSet.{u}} (p : E ⟶ S)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op) : Prop :=
  ClassifiesCartesianFibration p (χ ≫ catInfinity.oppositeIso.hom)

/-- **HTT Definition 3.3.2.2 (literal printed coCartesian clause).** A functor
`χ : S↑ ⟶ catInfinity.{u}` literally classifies a coCartesian fibration `p : E ⟶ S` if `p` is a
coCartesian fibration and `χ.op : (S.op)↑ ⟶ catInfinity.{u}.op` classifies the Cartesian fibration
`p.op : E.op ⟶ S.op`.

**Variance warning (Hub `#3655`):** Because the universal Cartesian fibration has fiber `C` over
`C`, this literal printed clause identifies `χ(s)` with the **opposite** fiber `X_sᵒᵖ`
(`ClassifiesAsCocartesian.exists_opposite_fiber_categoricalEquivalence`). For the corrected
covariant pushforward classification (where `χ(s) ≃ X_s` and edges represent `e_!`), see
`ClassifiesAsCocartesianVia` and `ClassifiesAsCocartesianDiagram`. -/
@[expose] def ClassifiesAsCocartesian {E S : SSet.{u}} (p : E ⟶ S)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}) : Prop :=
  IsCocartesianFibration p ∧
    ClassifiesAsCartesian (S := S.op) (SSet.opFunctor.map p) (SSet.opFunctor.map χ)

/-- **Corrected coCartesian classification (Hub `#3655`, parameterized by an objectwise-opposite
involution `opInv : catInfinity.{u} ⟶ catInfinity.{u}`).** A functor `χ : S↑ ⟶ catInfinity.{u}`
classifies a coCartesian fibration `p : E ⟶ S` via `opInv` if `(χ ≫ opInv).op` classifies `p.op`
as a Cartesian fibration. When `opInv` sends each quasicategory `C` to `Cᵒᵖ`, this corrects the
opposite-fiber mismatch of the literal printed HTT Definition 3.3.2.2 so that `χ(s) ≃ X_s`. -/
@[expose] def ClassifiesAsCocartesianVia {E S : SSet.{u}}
    (opInv : catInfinity.{u} ⟶ catInfinity.{u}) (p : E ⟶ S)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}) : Prop :=
  ClassifiesAsCocartesian p (χ ≫ opInv)

/-- Exact equivalence between `ClassifiesCartesianFibration` (`UniversalColimitsClassification`)
and `IsCartesianClassifiedBy` (`QuasicategoryRelativeNerveClassification`) on the universe lift
`L.map p`. -/
theorem classifiesCartesianFibration_iff_isCartesianClassifiedBy {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}} :
    ClassifiesCartesianFibration p χ ↔
      IsCartesianFibration p ∧
        IsCartesianClassifiedBy ((SSet.uliftFunctor.{u + 1, u}).map p) χ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let qAmb := ambientUniversalProjection.{u}.hom
  let qPb := pullback.snd qAmb χ
  have hqPb : IsCartesianFibration qPb :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb χ)
      isCartesianFibration_ambientUniversalProjection.{u}
  let eNat := markedUniversalPullbackIsoNatural χ
  constructor
  · rintro ⟨hp, f, hw, hfCart, hfCat⟩
    have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
    have hfMark : MarkedSSet.IsCartesianEquivalence
        ((MarkedSSet.naturalOverHomEquiv hpL hqPb).symm ⟨Over.homMk f hw, hfCart⟩) :=
      ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 1 3).1 hfCat
    refine ⟨hp, hpL,
      ((MarkedSSet.naturalOverHomEquiv hpL hqPb).symm ⟨Over.homMk f hw, hfCart⟩) ≫ eNat.inv, ?_⟩
    exact (MarkedSSet.cartesianEquivalences (L.obj S)).comp_mem _ _ hfMark
      (MarkedSSet.isCartesianEquivalence_of_isIso eNat.inv)
  · rintro ⟨hp, hpL, e, he⟩
    let u := e ≫ eNat.hom
    have hu : MarkedSSet.IsCartesianEquivalence u :=
      (MarkedSSet.cartesianEquivalences (L.obj S)).comp_mem _ _ he
        (MarkedSSet.isCartesianEquivalence_of_isIso eNat.hom)
    let f : L.obj E ⟶ pullback qAmb χ := u.left.hom
    have hw : f ≫ qPb = L.map p := congrArg MarkedSSet.Hom.hom (Over.w u)
    have hfCart : ∀ a : (Δ[1] : SSet.{u + 1}) ⟶ L.obj E,
        IsCartesianEdge (L.map p) a → IsCartesianEdge qPb (a ≫ f) :=
      fun a ha ↦ u.left.map_mem ha
    have hfCat : SimplicialMap.IsCategoricalEquivalence f :=
      ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 3 1).1 (by
        convert hu using 1
        apply CommaMorphism.ext
        · apply MarkedSSet.hom_ext; rfl
        · exact Subsingleton.elim _ _)
    exact ⟨hp, f, hw, hfCart, hfCat⟩

/-- **Corrected coCartesian classification for strict quasicategory diagrams (HTT Proposition
3.2.5.21(3) / Hub `#3655`).** A strict diagram `F : C ⥤ SSet.{u}` of quasicategories classifies a
coCartesian fibration `p : E ⟶ nerve C` under the corrected convention when `pᵒᵖ` is classified
as a Cartesian fibration by `strictQuasicategoryDiagramOppositeNerve F hF` (the opposite of the
nerve of the objectwise-opposite diagram `F ⋙ SSet.opFunctor`). -/
@[expose] def ClassifiesAsCocartesianDiagram {C : Type u} [SmallCategory C] {E : SSet.{u}}
    (p : E ⟶ nerve C) (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) : Prop :=
  IsCocartesianFibration p ∧
    ClassifiesCartesianFibration (SSet.opFunctor.map p)
      (RelativeNerve.strictQuasicategoryDiagramOppositeNerve F hF)

/-- **Exact variance bridge (Hub `#3655`).** A strict diagram `F : C ⥤ SSet.{u}` classifies
`p : E ⟶ nerve C` under the corrected coCartesian convention `ClassifiesAsCocartesianDiagram` if
and only if the nerve of its **objectwise-opposite** diagram `F ⋙ SSet.opFunctor` classifies `p`
under the literal printed HTT Definition 3.3.2.2 predicate `ClassifiesAsCocartesian`. -/
theorem classifiesAsCocartesianDiagram_iff_literal_opDiagram {C : Type u} [SmallCategory C]
    {E : SSet.{u}} (p : E ⟶ nerve C) (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    ClassifiesAsCocartesianDiagram p F hF ↔
      ClassifiesAsCocartesian p
        (RelativeNerve.strictQuasicategoryDiagramNerve (F ⋙ SSet.opFunctor)
          (fun c ↦ letI := hF c; quasicategory_op)) :=
  Iff.rfl

/-- **HTT Proposition 3.2.5.21(3) in `ClassifiesAsCocartesianDiagram` form.** For every strict
quasicategory diagram `F : C ⥤ SSet.{u}`, the relative nerve projection `relativeNerveProjection F`
is classified by `F` under the corrected coCartesian convention. -/
theorem classifiesAsCocartesianDiagram_relativeNerveProjection {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    ClassifiesAsCocartesianDiagram (relativeNerveProjection F) F hF := by
  have h := RelativeNerve.relativeNerve_quasicategoryDiagram F hF
  refine ⟨h.1, (classifiesCartesianFibration_iff_isCartesianClassifiedBy).2 ⟨h.1, h.2.2⟩⟩

/-- Transport of `ClassifiesCartesianFibration` along an isomorphism of total spaces over `S`. -/
theorem classifiesCartesianFibration_of_iso_over {E E' S : SSet.{u}} {p : E ⟶ S} {p' : E' ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}}
    (e : E ≅ E') (he : e.hom ≫ p' = p) (hχ : ClassifiesCartesianFibration p' χ) :
    ClassifiesCartesianFibration p χ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  obtain ⟨hp', f, hw, hfCart, hfCat⟩ := hχ
  have hPb : IsPullback e.hom p p' (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have hp : IsCartesianFibration p := isCartesianFibration_of_isPullback hPb hp'
  refine ⟨hp, L.map e.hom ≫ f, ?_, ?_, ?_⟩
  · rw [Category.assoc, hw, ← L.map_comp, he]
  · intro a ha
    have hPbL : IsPullback (L.map e.inv) (L.map p') (L.map p) (𝟙 (L.obj S)) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.comp_id, ← L.map_comp, ← he, Iso.inv_hom_id_assoc]⟩
    have ha' : IsCartesianEdge (L.map p') (a ≫ L.map e.hom) :=
      isCartesianEdge_of_isPullback hPbL _ (by
        rw [Category.assoc, ← L.map_comp, Iso.hom_inv_id, L.map_id, Category.comp_id]
        exact ha)
    simpa only [Category.assoc] using hfCart (a ≫ L.map e.hom) ha'
  · exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) hfCat.categoricalEquivalences)

/-- Transport of `ClassifiesAsCartesian` along an isomorphism of total spaces over `S`. -/
theorem ClassifiesAsCartesian.of_iso_over {E E' S : SSet.{u}} {p : E ⟶ S} {p' : E' ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    (e : E ≅ E') (he : e.hom ≫ p' = p) (hχ : ClassifiesAsCartesian p' χ) :
    ClassifiesAsCartesian p χ :=
  classifiesCartesianFibration_of_iso_over e he hχ

/-- Transport of `ClassifiesAsCocartesian` along an isomorphism of total spaces over `S`. -/
theorem ClassifiesAsCocartesian.of_iso_over {E E' S : SSet.{u}} {p : E ⟶ S} {p' : E' ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (e : E ≅ E') (he : e.hom ≫ p' = p) (hχ : ClassifiesAsCocartesian p' χ) :
    ClassifiesAsCocartesian p χ := by
  have hOp : ClassifiesAsCartesian (S := S.op) (SSet.opFunctor.map p) (SSet.opFunctor.map χ) :=
    hχ.2.of_iso_over (SSet.opFunctor.mapIso e) (by
      change SSet.opFunctor.map e.hom ≫ SSet.opFunctor.map p' = SSet.opFunctor.map p
      rw [← Functor.map_comp, he])
  exact ⟨hOp.1, hOp⟩

/-- Transport of `ClassifiesAsCocartesianDiagram` along an isomorphism of total spaces over
`nerve C`. -/
theorem ClassifiesAsCocartesianDiagram.of_iso_over {C : Type u} [SmallCategory C]
    {E E' : SSet.{u}} {p : E ⟶ nerve C} {p' : E' ⟶ nerve C}
    {F : C ⥤ SSet.{u}} {hF : ∀ c, (F.obj c).Quasicategory}
    (e : E ≅ E') (he : e.hom ≫ p' = p) (hχ : ClassifiesAsCocartesianDiagram p' F hF) :
    ClassifiesAsCocartesianDiagram p F hF :=
  (classifiesAsCocartesianDiagram_iff_literal_opDiagram p F hF).2
    (((classifiesAsCocartesianDiagram_iff_literal_opDiagram p' F hF).1 hχ).of_iso_over e he)

theorem ClassifiesAsCartesian.isCartesianFibration {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    (hχ : ClassifiesAsCartesian p χ) : IsCartesianFibration p :=
  hχ.1

theorem ClassifiesAsCocartesian.isCocartesianFibration {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesAsCocartesian p χ) : IsCocartesianFibration p :=
  hχ.1

/-- The small quasicategory represented by a Cartesian classifying map
`χ : S↑ ⟶ catInfinity.{u}.op` at a vertex `s : Δ⁰ ⟶ S`. -/
@[expose] def cartesianVertex {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op)
    (s : (Δ[0] : SSet.{u}) ⟶ S) : SmallQuasicategory.{u} :=
  ambientOppositeVertex
    ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map s ≫
      χ ≫ catInfinity.oppositeIso.hom)

/-- The small quasicategory represented by a coCartesian classifying map
`χ : S↑ ⟶ catInfinity.{u}` at a vertex `s : Δ⁰ ⟶ S`. -/
@[expose] def cocartesianVertex {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u})
    (s : (Δ[0] : SSet.{u}) ⟶ S) : SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv
    (SSet.yonedaEquiv
      ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map s ≫ χ))

set_option backward.isDefEq.respectTransparency false in
/-- For a Cartesian fibration `p : E ⟶ S` classified by `χ : S↑ ⟶ catInfinity.{u}.op`, every
strict vertex fiber `X_s` is categorically equivalent to `cartesianVertex χ s`. -/
theorem ClassifiesAsCartesian.exists_fiber_categoricalEquivalence {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    (hχ : ClassifiesAsCartesian p χ) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ u : pullback p s ⟶ (cartesianVertex χ s).1, SSet.categoricalEquivalences u := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let qAmb := ambientUniversalProjection.{u}.hom
  let χAmb := χ ≫ catInfinity.oppositeIso.hom
  let s' : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S := (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map s
  obtain ⟨hp, f, hw, hfCart, hfCat⟩ := hχ
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{u}
  have hqPb : IsCartesianFibration (pullback.snd qAmb χAmb) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb χAmb) hqAmb
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration (L.map p) := hpL.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (pullback p s).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p s)
  let : (L.obj (pullback p s)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (pullback (L.map p) s').Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) s')
  let : (pullback qAmb (s' ≫ χAmb)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb (s' ≫ χAmb))
  let C := cartesianVertex χ s
  let : C.1.Quasicategory := C.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue
      (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (s' ≫ χAmb)))).obj.Quasicategory :=
    (quasicategory_ulift_iff C.1).2 C.2
  have hFibAll : ∀ t : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
    ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 1 2).1 hfCat
  have hFibCat : SSet.categoricalEquivalences (baseChangeMap hw s') :=
    (hFibAll s').categoricalEquivalences
  let pasteIso : pullback (pullback.snd qAmb χAmb) s' ≅ pullback qAmb (s' ≫ χAmb) :=
    ((IsPullback.of_hasPullback (pullback.snd qAmb χAmb) s').flip.paste_vert
      (IsPullback.of_hasPullback qAmb χAmb).flip).flip.isoPullback
  have hComp : SSet.categoricalEquivalences (ambientUniversalFiberComparison (s' ≫ χAmb)) :=
    categoricalEquivalences_ambientUniversalFiberComparison (s' ≫ χAmb)
  obtain ⟨vInv, hL, hR⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hComp
  have hvInv : SSet.categoricalEquivalences vInv :=
    (SSet.categoricalEquivalences_iff_exists_inverse vInv).2
      ⟨ambientUniversalFiberComparison (s' ≫ χAmb), hR, hL⟩
  let uL : L.obj (pullback p s) ⟶ L.obj C.1 :=
    (HigherToposTheory.uliftFiberIso p s).hom ≫ baseChangeMap hw s' ≫ pasteIso.hom ≫ vInv
  have huL : SSet.categoricalEquivalences uL :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hFibCat
        (SSet.categoricalEquivalences.comp_mem _ _
          (SSet.categoricalEquivalences.of_isIso _) hvInv))
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  let u : pullback p s ⟶ C.1 := ff.preimage uL
  refine ⟨u, (categoricalEquivalences_ulift_iff u).1 ?_⟩
  simpa only [u, ff.map_preimage] using huL

set_option backward.isDefEq.respectTransparency false in
/-- **Hub `#3655` opposite-fiber theorem.** For a coCartesian fibration `p : E ⟶ S` classified
under the **literal printed** HTT Definition 3.3.2.2 predicate `ClassifiesAsCocartesian p χ`,
every vertex `cocartesianVertex χ s` is categorically equivalent to the **opposite** strict fiber
`(pullback p s).op` (rather than `pullback p s`). -/
theorem ClassifiesAsCocartesian.exists_opposite_fiber_categoricalEquivalence
    {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesAsCocartesian p χ) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ u : (pullback p s).op ⟶ (cocartesianVertex χ s).1, SSet.categoricalEquivalences u := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let sOp : (Δ[0] : SSet.{u}) ⟶ S.op := (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s
  obtain ⟨u₀, hu₀⟩ := hχ.2.exists_fiber_categoricalEquivalence sOp
  let fibOpPb : IsPullback
      (SSet.opFunctor.map (pullback.fst p s))
      (SSet.opFunctor.map (pullback.snd p s) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map p) sOp :=
    ((IsPullback.of_hasPullback p s).map SSet.opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [sOp])
  let fibOpIso : (pullback p s).op ≅ pullback (SSet.opFunctor.map p) sOp := fibOpPb.isoPullback
  have hVert : cartesianVertex (S := S.op) (SSet.opFunctor.map χ) sOp = cocartesianVertex χ s := by
    let x : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map s ≫ χ
    have hMap : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map sOp ≫
          SSet.opFunctor.map χ ≫ catInfinity.oppositeIso.hom =
        (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x ≫ catInfinity.oppositeIso.hom := by
      have h0 : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.opIso ⦋0⦌).inv =
          (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (uliftStdIso.{u, u + 1} ⦋0⦌).inv := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
        apply ULift.ext; apply opObjEquiv.injective; apply stdSimplex.ext; intro j
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      dsimp only [sOp, x]
      rw [Functor.map_comp, ← Category.assoc (uliftStdIso.{u, u + 1} ⦋0⦌).inv,
        ← Category.assoc (uliftStdIso.{u, u + 1} ⦋0⦌).inv, h0]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    change ambientOppositeVertex
      ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map sOp ≫
        SSet.opFunctor.map χ ≫ catInfinity.oppositeIso.hom) = catInfinityVertex x
    rw [hMap]
    exact HigherToposTheory.oppositeIso_vertex_eq x
  refine ⟨fibOpIso.hom ≫ u₀ ≫ eqToHom (congrArg Subtype.val hVert), ?_⟩
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hu₀ (SSet.categoricalEquivalences.of_isIso _))

/-- **Non-self-dual obstruction to literal coCartesian classification (Hub `#3655`).** If at some
vertex `s : Δ⁰ ⟶ S` the value `cocartesianVertex χ s` is categorically equivalent to the actual
strict fiber `pullback p s`, yet `pullback p s` is not categorically equivalent to its opposite
`(pullback p s).op`, then `χ` cannot classify `p` under the literal printed HTT Definition 3.3.2.2
predicate `ClassifiesAsCocartesian`. -/
theorem ClassifiesAsCocartesian.not_of_nonSelfDual_vertex {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (s : (Δ[0] : SSet.{u}) ⟶ S)
    (hfib : ∃ v : pullback p s ⟶ (cocartesianVertex χ s).1, SSet.categoricalEquivalences v)
    (hNonSelfDual : ∀ w : (pullback p s).op ⟶ pullback p s, ¬ SSet.categoricalEquivalences w) :
    ¬ ClassifiesAsCocartesian p χ := by
  intro hχ
  let : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  let : (pullback p s).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p s)
  let : (cocartesianVertex χ s).1.Quasicategory := (cocartesianVertex χ s).2
  obtain ⟨u, hu⟩ := hχ.exists_opposite_fiber_categoricalEquivalence s
  obtain ⟨v, hv⟩ := hfib
  obtain ⟨vInv, hL, hR⟩ := (SSet.categoricalEquivalences_iff_exists_inverse v).1 hv
  have hvInv : SSet.categoricalEquivalences vInv :=
    (SSet.categoricalEquivalences_iff_exists_inverse vInv).2 ⟨v, hR, hL⟩
  exact hNonSelfDual (u ≫ vInv) (SSet.categoricalEquivalences.comp_mem _ _ hu hvInv)

/-- The contravariant edge functor represented by a Cartesian classifying map
`χ : S↑ ⟶ catInfinity.{u}.op` along an edge `e : Δ¹ ⟶ S`. -/
@[expose] def cartesianEdgeFunctor {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :=
  ambientOppositeEdgeFunctor
    ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e ≫
      χ ≫ catInfinity.oppositeIso.hom)

/-- The opposite edge `(stdSimplex.opIso ⦋1⦌).inv ≫ e.op : Δ¹ ⟶ S.op` associated to an edge
`e : Δ¹ ⟶ S`. -/
abbrev oppositeEdge {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (Δ[1] : SSet.{u}) ⟶ S.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e

/-- The covariant edge functor represented by a coCartesian classifying map
`χ : S↑ ⟶ catInfinity.{u}` along an edge `e : Δ¹ ⟶ S` (read via `χ.op` on the reversed edge
`oppositeEdge e`). -/
@[expose] def cocartesianEdgeFunctor {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ S) :=
  cartesianEdgeFunctor (S := S.op) (SSet.opFunctor.map χ) (oppositeEdge e)

/-! ### Section 2: Edge-level biCartesian adjunctions over an arbitrary base -/

/-- Base change of a biCartesian fibration along any edge `e : Δ¹ ⟶ S` is biCartesian. -/
theorem IsBicartesianFibration.pullback_edge {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsBicartesianFibration (pullback.snd p e) :=
  ⟨isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp.1,
    (hp.1.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback.1 hp.2) e⟩

/-- The strict edge correspondence `IntervalCorrespondence.ofEdge p e` of a biCartesian fibration
underlies a quasicategory adjunction (HTT Definition 5.2.2.1 / Corollary 5.2.2.5). -/
@[expose] def IsBicartesianFibration.edgeAdjunction {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    QuasicategoryAdjunction
      (pullback p (edgeEndpointPoint e 0))
      (pullback p (edgeEndpointPoint e 1)) :=
  edgePullbackAdjunction hp.1 e (hp.pullback_edge e).2

/-- For any biCartesian fibration `p : E ⟶ S` and any edge `e : Δ¹ ⟶ S`, every coCartesian
pushforward `e_!` associated to `IntervalCorrespondence.ofEdge p e` is left adjoint to every
Cartesian pullback `e^*` associated to the same correspondence. -/
theorem IsBicartesianFibration.isQuasicategoryLeftAdjoint_of_associated
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    {e_star : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star) :
    IsQuasicategoryLeftAdjoint e_shriek e_star :=
  ⟨hp.edgeAdjunction e, hl, hr⟩

/-- For any biCartesian fibration `p : E ⟶ S` over an arbitrary simplicial set `S` and any edge
`e : Δ¹ ⟶ S`, there exist both a coCartesian pushforward `e_! : X_{e(0)} ⟶ X_{e(1)}` and a
Cartesian pullback `e^* : X_{e(1)} ⟶ X_{e(0)}` with `e_! ⊣ e^*`. -/
theorem IsBicartesianFibration.exists_adjoint_edge_transitions
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    ∃ (e_shriek : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1))
      (e_star : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)),
      (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star := by
  let M := IntervalCorrespondence.ofEdge p e
  have hPb := hp.pullback_edge e
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory := inferInstance
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory := inferInstance
  obtain ⟨e_shriek, hl⟩ := M.exists_isAssociatedLeft hPb.2
  obtain ⟨e_star, hr⟩ := M.exists_isAssociatedRight hPb.1
  exact ⟨e_shriek, e_star, hl, hr, hp.isQuasicategoryLeftAdjoint_of_associated e hl hr⟩

/-- Any two Cartesian pullbacks associated to the same edge of a biCartesian fibration are
homotopic. -/
theorem IsBicartesianFibration.areHomotopic_associatedRight
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g g' : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    (hg' : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g') :
    AreHomotopic g g' := by
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory := inferInstance
  exact (IntervalCorrespondence.ofEdge p e).areHomotopic_of_isAssociatedRight
    (hp.pullback_edge e).1 hg hg'

/-- Any two coCartesian pushforwards associated to the same edge of a biCartesian fibration are
homotopic. -/
theorem IsBicartesianFibration.areHomotopic_associatedLeft
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {f f' : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hf : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f)
    (hf' : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f') :
    AreHomotopic f f' := by
  let M := IntervalCorrespondence.ofEdge p e
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory := inferInstance
  let : (pullback p (edgeEndpointPoint e 1)).op.Quasicategory := quasicategory_op
  have hOp : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map f') :=
    M.opposite.areHomotopic_of_isAssociatedRight
      (M.isCartesianFibration_opposite_iff.2 (hp.pullback_edge e).2)
      ((M.isAssociatedRight_opposite_iff f).2 hf)
      ((M.isAssociatedRight_opposite_iff f').2 hf')
  exact areHomotopic_of_opFunctor_map_univ hOp

/-- For any adjunction `f ⊣ g` between quasicategories, the left adjoint `f` is a categorical
equivalence if and only if the right adjoint `g` is a categorical equivalence. -/
theorem categoricalEquivalences_left_iff_right {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences g := by
  have hFwd : ∀ {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {u : A ⟶ B} {v : B ⟶ A},
      IsQuasicategoryLeftAdjoint u v → SSet.categoricalEquivalences u →
        SSet.categoricalEquivalences v := by
    intro A B _ _ u v huv hu
    obtain ⟨v', hA, hB⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u).1 hu
    have huv' : IsQuasicategoryLeftAdjoint u v' :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hA)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hB)
    have hvv' : AreHomotopic v v' := huv.areHomotopic_rightAdjoint huv'
    have hv' : SSet.categoricalEquivalences v' :=
      (SSet.categoricalEquivalences_iff_exists_inverse v').2 ⟨u, hB, hA⟩
    exact categoricalEquivalences_of_areHomotopic hvv'.symm hv'
  refine ⟨hFwd h, fun hg ↦ ?_⟩
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hop : SSet.categoricalEquivalences (SSet.opFunctor.map f) :=
    hFwd h.op ((SSet.categoricalEquivalences_op_iff g).2 hg)
  exact (SSet.categoricalEquivalences_op_iff f).1 hop

/-- On any edge of a biCartesian fibration, the coCartesian pushforward `e_!` is a categorical
equivalence if and only if the Cartesian pullback `e^*` is a categorical equivalence. -/
theorem IsBicartesianFibration.categoricalEquivalences_associatedLeft_iff_associatedRight
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    {e_star : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star) :
    SSet.categoricalEquivalences e_shriek ↔ SSet.categoricalEquivalences e_star := by
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory := inferInstance
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory := inferInstance
  exact categoricalEquivalences_left_iff_right (hp.isQuasicategoryLeftAdjoint_of_associated e hl hr)

/-! ### Section 3: Arbitrary-base dual classification (via HTT Remark 3.3.2.3) & edge-functor transport -/

/-- **HTT Definition 3.3.2.2 / Remark 3.3.2.3 over an arbitrary small base (Cartesian).** Every
Cartesian fibration `p : E ⟶ S` in `SSet.{u}` admits a literal classifying functor
`χ : S↑ ⟶ catInfinity.{u}.op` (derived directly from `exists_classifiesCartesianFibration`). -/
theorem exists_classifiesAsCartesian {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian p χ := by
  obtain ⟨χAmb, hχAmb⟩ := exists_classifiesCartesianFibration hp
  refine ⟨χAmb ≫ catInfinity.oppositeIso.inv, ?_⟩
  unfold ClassifiesAsCartesian
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hχAmb

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Definition 3.3.2.2 / Remark 3.3.2.3 over an arbitrary small base (literal coCartesian).**
Every coCartesian fibration `p : E ⟶ S` in `SSet.{u}` admits a literal classifying functor
`χ : S↑ ⟶ catInfinity.{u}` (sending `s ↦ X_sᵒᵖ`; see Hub `#3655`). -/
theorem exists_classifiesAsCocartesian {E S : SSet.{u}} {p : E ⟶ S}
    (hc : IsCocartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u},
      ClassifiesAsCocartesian p χ := by
  obtain ⟨χOp, hχOp⟩ := exists_classifiesAsCartesian (S := S.op) (p := SSet.opFunctor.map p) hc
  let ff := SSet.opEquivalence.{u + 1}.fullyFaithfulFunctor
  let χOp' : ((SSet.uliftFunctor.{u + 1, u}).obj S).op ⟶ catInfinity.{u}.op := χOp
  let χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u} := ff.preimage χOp'
  have hMap : SSet.opFunctor.map χ = χOp := ff.map_preimage χOp'
  exact ⟨χ, hc, hMap.symm ▸ hχOp⟩

/-- **HTT Warning 3.3.2.4 over an arbitrary small base (literal conventions).** Every biCartesian
fibration `p : E ⟶ S` in `SSet.{u}` is simultaneously classified by a contravariant functor
`χCart : S↑ ⟶ catInfinity.{u}.op` (as a Cartesian fibration) and by a covariant functor
`χCocart : S↑ ⟶ catInfinity.{u}` (under the literal HTT Definition 3.3.2.2 coCartesian clause). -/
theorem exists_dualClassifications {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p) :
    (∃ χCart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian p χCart) ∧
    (∃ χCocart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u},
      ClassifiesAsCocartesian p χCocart) :=
  ⟨exists_classifiesAsCartesian hp.1, exists_classifiesAsCocartesian hp.2⟩

/-- Specialization of `exists_classifiesAsCartesian` to `S = Δ[1]`. -/
theorem exists_classifiesAsCartesian_of_interval {E : SSet.{u}}
    {p : E ⟶ (Δ[1] : SSet.{u})} (hp : IsCartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian p χ :=
  exists_classifiesAsCartesian hp

/-- Specialization of `exists_classifiesAsCocartesian` to `S = Δ[1]`. -/
theorem exists_classifiesAsCocartesian_of_interval {E : SSet.{u}}
    {p : E ⟶ (Δ[1] : SSet.{u})} (hc : IsCocartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian p χ :=
  exists_classifiesAsCocartesian hc

/-- Specialization of `exists_dualClassifications` to `S = Δ[1]`. -/
theorem exists_dualClassifications_of_interval {E : SSet.{u}}
    {p : E ⟶ (Δ[1] : SSet.{u})} (hp : IsBicartesianFibration p) :
    (∃ χCart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian p χCart) ∧
    (∃ χCocart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian p χCocart) :=
  exists_dualClassifications hp

set_option backward.isDefEq.respectTransparency false in
/-- For any Cartesian fibration `p : E ⟶ S` classified by `χ : S↑ ⟶ catInfinity.{u}.op` and any
edge `e : Δ¹ ⟶ S`, the Cartesian pullback functor `g` associated to `e` is a categorical
equivalence if and only if the edge functor `cartesianEdgeFunctor χ e` represented by `χ` is a
categorical equivalence. -/
theorem ClassifiesAsCartesian.categoricalEquivalences_edgeFunctor_iff {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    (hχ : ClassifiesAsCartesian p χ) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    SSet.categoricalEquivalences g ↔
      SSet.categoricalEquivalences (cartesianEdgeFunctor χ e) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let χAmb := χ ≫ catInfinity.oppositeIso.hom
  let qAmb := ambientUniversalProjection.{u}.hom
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ L.obj S := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e
  obtain ⟨hp, f, hw, hfCart, hfCat⟩ := hχ
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{u}
  have hqPb : IsCartesianFibration (pullback.snd qAmb χAmb) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb χAmb) hqAmb
  have hqEdge : IsCartesianFibration (pullback.snd qAmb (e' ≫ χAmb)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb (e' ≫ χAmb)) hqAmb
  have hpEdge : IsCartesianFibration (pullback.snd (L.map p) e') :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (L.map p) e') hpL
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration (L.map p) := hpL.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (L.obj (pullback p (edgeEndpointPoint e 1))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (L.obj (pullback p (edgeEndpointPoint e 0))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (pullback (L.map p) (edgeEndpointPoint e' 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let : (pullback (L.map p) (edgeEndpointPoint e' 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let : (pullback qAmb (edgeEndpointPoint (e' ≫ χAmb) 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (edgeEndpointPoint (e' ≫ χAmb) 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let C := ambientOppositeEdgeSource (e' ≫ χAmb)
  let D := ambientOppositeEdgeTarget (e' ≫ χAmb)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  obtain ⟨gUniv, hgUniv⟩ :=
    (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).exists_isAssociatedRight hqEdge
  obtain ⟨u₁, u₀, hu₁, hu₀, hHomU⟩ :=
    ambientUniversalEdgePullback_areHomotopic (e' ≫ χAmb) gUniv hgUniv
  have hUnivIff : SSet.categoricalEquivalences (cartesianEdgeFunctor χ e) ↔
      SSet.categoricalEquivalences gUniv := by
    have hLift : SSet.categoricalEquivalences (cartesianEdgeFunctor χ e) ↔
        SSet.categoricalEquivalences (L.map (ambientOppositeEdgeFunctor (e' ≫ χAmb))) := by
      change SSet.categoricalEquivalences (ambientOppositeEdgeFunctor (e' ≫ χAmb)) ↔ _
      exact (categoricalEquivalences_ulift_iff _).symm
    exact hLift.trans (categoricalEquivalences_iff_of_homotopy_square hu₁ hu₀ hHomU.symm)
  let φ (i : Fin 2) : L.obj (pullback p (edgeEndpointPoint e i)) ≅
      pullback (L.map p) (edgeEndpointPoint e' i) :=
    HigherToposTheory.uliftFiberIso p (edgeEndpointPoint e i) ≪≫
      eqToIso (congrArg (fun t ↦ pullback (L.map p) t)
        (HigherToposTheory.ulift_edgeEndpointPoint e i))
  let g' : pullback (L.map p) (edgeEndpointPoint e' 1) ⟶
      pullback (L.map p) (edgeEndpointPoint e' 0) :=
    (φ 1).inv ≫ L.map g ≫ (φ 0).hom
  have hg' : (IntervalCorrespondence.ofEdge (L.map p) e').IsAssociatedRight g' :=
    HigherToposTheory.ulift_isAssociatedRight e g hg
  have hLiftIff : SSet.categoricalEquivalences g ↔ SSet.categoricalEquivalences g' := by
    refine (categoricalEquivalences_ulift_iff g).symm.trans ?_
    refine categoricalEquivalences_iff_of_homotopy_square
      (SSet.categoricalEquivalences.of_isIso (φ 1).hom)
      (SSet.categoricalEquivalences.of_isIso (φ 0).hom) ?_
    have hEq : L.map g ≫ (φ 0).hom = (φ 1).hom ≫ g' := by
      simp only [g', Iso.hom_inv_id_assoc]
    exact hEq ▸ AreHomotopic.refl _
  let pasteEdgePb := (IsPullback.of_hasPullback (pullback.snd qAmb χAmb) e').flip.paste_vert
    (IsPullback.of_hasPullback qAmb χAmb).flip |>.flip
  let pasteEdge : pullback (pullback.snd qAmb χAmb) e' ≅ pullback qAmb (e' ≫ χAmb) :=
    pasteEdgePb.isoPullback
  let fEdge : pullback (L.map p) e' ⟶ pullback qAmb (e' ≫ χAmb) :=
    baseChangeMap hw e' ≫ pasteEdge.hom
  have hfEdge_snd : fEdge ≫ pullback.snd qAmb (e' ≫ χAmb) = pullback.snd (L.map p) e' := by
    dsimp only [fEdge]
    rw [Category.assoc, pasteEdgePb.isoPullback_hom_snd]
    exact pullback.lift_snd _ _ _
  have hfEdge_fst : fEdge ≫ pullback.fst qAmb (e' ≫ χAmb) =
      pullback.fst (L.map p) e' ≫ f ≫ pullback.fst qAmb χAmb := by
    dsimp only [fEdge]
    rw [Category.assoc, pasteEdgePb.isoPullback_hom_fst, ← Category.assoc]
    dsimp only [baseChangeMap]
    rw [pullback.lift_fst, Category.assoc]
  have hPtComp (i : Fin 2) : edgeEndpointPoint e' i ≫ χAmb = edgeEndpointPoint (e' ≫ χAmb) i := by
    rw [SSet.const_comp]; rfl
  let fFib (i : Fin 2) :
      pullback (L.map p) (edgeEndpointPoint e' i) ⟶
        pullback qAmb (edgeEndpointPoint (e' ≫ χAmb) i) :=
    baseChangeMap hw (edgeEndpointPoint e' i) ≫
      (((IsPullback.of_hasPullback (pullback.snd qAmb χAmb) (edgeEndpointPoint e' i)).flip.paste_vert
        (IsPullback.of_hasPullback qAmb χAmb).flip).flip.isoPullback).hom ≫
      eqToHom (congrArg (fun t ↦ pullback qAmb t) (hPtComp i))
  have hFibAll : ∀ t : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
    ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 1 2).1 hfCat
  have hfFib_cat (i : Fin 2) : SSet.categoricalEquivalences (fFib i) :=
    SSet.categoricalEquivalences.comp_mem _ _
      (hFibAll (edgeEndpointPoint e' i)).categoricalEquivalences
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.of_isIso _))
  have hfEdge_cart : ∀ a : (Δ[1] : SSet.{u + 1}) ⟶ pullback (L.map p) e',
      IsCartesianEdge (pullback.snd (L.map p) e') a →
        IsCartesianEdge (pullback.snd qAmb (e' ≫ χAmb)) (a ≫ fEdge) := by
    intro a ha
    have ha1 : IsCartesianEdge (L.map p) (a ≫ pullback.fst (L.map p) e') :=
      (hpL.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (L.map p) e') a).1 ha
    have ha2 : IsCartesianEdge (pullback.snd qAmb χAmb) ((a ≫ pullback.fst (L.map p) e') ≫ f) :=
      hfCart _ ha1
    have ha3 : IsCartesianEdge qAmb (((a ≫ pullback.fst (L.map p) e') ≫ f) ≫ pullback.fst qAmb χAmb) :=
      (hqAmb.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback qAmb χAmb) _).1 ha2
    have hEq : (a ≫ fEdge) ≫ pullback.fst qAmb (e' ≫ χAmb) =
        ((a ≫ pullback.fst (L.map p) e') ≫ f) ≫ pullback.fst qAmb χAmb := by
      rw [Category.assoc, hfEdge_fst, Category.assoc, Category.assoc]
    exact isCartesianEdge_of_isPullback (IsPullback.of_hasPullback qAmb (e' ≫ χAmb)) _
      (hEq.symm ▸ ha3)
  have hfEdge_cat : SSet.categoricalEquivalences fEdge := by
    have hFib : ∀ s : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1],
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hfEdge_snd s) := by
      intro s
      let pbL_s := (IsPullback.of_hasPullback (pullback.snd (L.map p) e') s).flip.paste_vert
        (IsPullback.of_hasPullback (L.map p) e').flip |>.flip
      let isoL : pullback (pullback.snd (L.map p) e') s ≅ pullback (L.map p) (s ≫ e') :=
        pbL_s.isoPullback
      have hPasteSnd : pasteEdge.hom ≫ pullback.snd qAmb (e' ≫ χAmb) =
          pullback.snd (pullback.snd qAmb χAmb) e' := pasteEdgePb.isoPullback_hom_snd
      let pbR : IsPullback (pasteEdge.inv ≫ pullback.fst (pullback.snd qAmb χAmb) e')
          (pullback.snd qAmb (e' ≫ χAmb)) (pullback.snd qAmb χAmb) e' :=
        (IsPullback.of_hasPullback (pullback.snd qAmb χAmb) e').of_iso pasteEdge
          (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp) (by simp [hPasteSnd]) (by simp) (by simp)
      let pbR_s := (IsPullback.of_hasPullback (pullback.snd qAmb (e' ≫ χAmb)) s).flip.paste_vert
        pbR.flip |>.flip
      let isoR : pullback (pullback.snd qAmb (e' ≫ χAmb)) s ≅
          pullback (pullback.snd qAmb χAmb) (s ≫ e') :=
        pbR_s.isoPullback
      have hComm : baseChangeMap hfEdge_snd s ≫ isoR.hom =
          isoL.hom ≫ baseChangeMap hw (s ≫ e') := by
        apply pullback.hom_ext
        · calc (baseChangeMap hfEdge_snd s ≫ isoR.hom) ≫ pullback.fst (pullback.snd qAmb χAmb) (s ≫ e')
              = baseChangeMap hfEdge_snd s ≫
                  (pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) s ≫
                    pasteEdge.inv ≫ pullback.fst (pullback.snd qAmb χAmb) e') := by
                rw [Category.assoc, pbR_s.isoPullback_hom_fst]
            _ = (baseChangeMap hfEdge_snd s ≫ pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) s) ≫
                  pasteEdge.inv ≫ pullback.fst (pullback.snd qAmb χAmb) e' := by
                rw [← Category.assoc]
            _ = pullback.fst (pullback.snd (L.map p) e') s ≫
                  (baseChangeMap hw e' ≫ (pasteEdge.hom ≫ pasteEdge.inv)) ≫
                  pullback.fst (pullback.snd qAmb χAmb) e' := by
                rw [baseChangeMap_fst]; simp only [fEdge, Category.assoc]
            _ = pullback.fst (pullback.snd (L.map p) e') s ≫
                  (baseChangeMap hw e' ≫ pullback.fst (pullback.snd qAmb χAmb) e') := by
                rw [Iso.hom_inv_id, Category.comp_id]
            _ = (pullback.fst (pullback.snd (L.map p) e') s ≫ pullback.fst (L.map p) e') ≫ f := by
                rw [baseChangeMap_fst, ← Category.assoc]
            _ = (isoL.hom ≫ baseChangeMap hw (s ≫ e')) ≫
                  pullback.fst (pullback.snd qAmb χAmb) (s ≫ e') := by
                have hBase : baseChangeMap hw (s ≫ e') ≫ pullback.fst (pullback.snd qAmb χAmb) (s ≫ e') =
                    pullback.fst (L.map p) (s ≫ e') ≫ f := baseChangeMap_fst _ _
                have hL' : isoL.hom ≫ pullback.fst (L.map p) (s ≫ e') =
                    pullback.fst (pullback.snd (L.map p) e') s ≫ pullback.fst (L.map p) e' :=
                  pbL_s.isoPullback_hom_fst
                symm
                rw [Category.assoc, hBase, ← Category.assoc, hL']
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
      have hEq : baseChangeMap hfEdge_snd s = isoL.hom ≫ baseChangeMap hw (s ≫ e') ≫ isoR.inv :=
        calc baseChangeMap hfEdge_snd s
            = (baseChangeMap hfEdge_snd s ≫ isoR.hom) ≫ isoR.inv :=
                (Category.comp_id _).symm.trans
                  ((congrArg (baseChangeMap hfEdge_snd s ≫ ·) isoR.hom_inv_id.symm).trans
                    (Category.assoc _ _ _).symm)
          _ = (isoL.hom ≫ baseChangeMap hw (s ≫ e')) ≫ isoR.inv := congrArg (· ≫ isoR.inv) hComm
          _ = isoL.hom ≫ baseChangeMap hw (s ≫ e') ≫ isoR.inv := Category.assoc _ _ _
      rw [hEq]
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          (hFibAll (s ≫ e')).categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _))
    have hEdgeEquiv : SimplicialMap.IsCategoricalEquivalence fEdge :=
      ((cartesianFibrationEquivalence_tfae hpEdge hqEdge fEdge hfEdge_snd hfEdge_cart).out 2 1).1 hFib
    exact hEdgeEquiv.categoricalEquivalences
  have hIncl (i : Fin 2) :
      ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _) ≫ fEdge =
        fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
          pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _) := by
    apply pullback.hom_ext
    · have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' =
          pullback.fst (L.map p) (edgeEndpointPoint e' i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (L.map p) e' i).symm).trans
            (Iso.inv_hom_id_assoc _ _))
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
            pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _) ≫ pullback.fst qAmb (e' ≫ χAmb) =
          pullback.fst qAmb (edgeEndpointPoint (e' ≫ χAmb) i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb (e' ≫ χAmb) i).symm).trans
            (Iso.inv_hom_id_assoc _ _))
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
          (h : t₁ = t₂),
          eqToHom (congrArg (fun t ↦ pullback qAmb t) h) ≫ pullback.fst qAmb t₂ =
            pullback.fst qAmb t₁ := by
        rintro _ _ rfl; exact Category.id_comp _
      have hPaste : (((IsPullback.of_hasPullback (pullback.snd qAmb χAmb)
          (edgeEndpointPoint e' i)).flip.paste_vert
          (IsPullback.of_hasPullback qAmb χAmb).flip).flip.isoPullback).hom ≫
          pullback.fst qAmb (edgeEndpointPoint e' i ≫ χAmb) =
          pullback.fst (pullback.snd qAmb χAmb) (edgeEndpointPoint e' i) ≫ pullback.fst qAmb χAmb :=
        IsPullback.isoPullback_hom_fst _
      have hBase : baseChangeMap hw (edgeEndpointPoint e' i) ≫
          pullback.fst (pullback.snd qAmb χAmb) (edgeEndpointPoint e' i) =
          pullback.fst (L.map p) (edgeEndpointPoint e' i) ≫ f :=
        baseChangeMap_fst hw (edgeEndpointPoint e' i)
      calc
        (((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ fEdge) ≫ pullback.fst qAmb (e' ≫ χAmb)
          = (((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e') ≫
              f ≫ pullback.fst qAmb χAmb :=
                (Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) hfEdge_fst).trans (Category.assoc _ _ _).symm)
        _ = (pullback.fst (L.map p) (edgeEndpointPoint e' i) ≫ f) ≫ pullback.fst qAmb χAmb :=
              (congrArg (· ≫ _) hL).trans (Category.assoc _ _ _).symm
        _ = fFib i ≫ pullback.fst qAmb (edgeEndpointPoint (e' ≫ χAmb) i) := by
              dsimp only [fFib]
              symm
              rw [Category.assoc, Category.assoc, hEq (hPtComp i), hPaste, ← Category.assoc, hBase]
        _ = (fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
              pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _)) ≫ pullback.fst qAmb (e' ≫ χAmb) :=
              (congrArg (fFib i ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm
    · have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.snd (L.map p) e' =
          SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd (L.map p) e')
            (g := SSet.const (stdSimplex.obj₀Equiv.symm i)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
            pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _) ≫ pullback.snd qAmb (e' ≫ χAmb) =
          SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd qAmb (e' ≫ χAmb))
            (g := SSet.const (stdSimplex.obj₀Equiv.symm i)))).trans
            ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)))
      calc (((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ fEdge) ≫ pullback.snd qAmb (e' ≫ χAmb)
          = ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.snd (L.map p) e' :=
              (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfEdge_snd)
        _ = SSet.const (stdSimplex.obj₀Equiv.symm i) := hL
        _ = (fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
              pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _)) ≫ pullback.snd qAmb (e' ≫ χAmb) :=
              (SSet.comp_const (fFib i) _).symm.trans
                ((congrArg (fFib i ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm)
  let M₁ := ((IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).withTarget
    (fFib 1 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).target)
    (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 1)
      (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).targetEquivalence)).withSource
    (fFib 0 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).source)
    (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 0)
      (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).sourceEquivalence)
  have hM₁ : M₁.IsAssociatedRight g' :=
    (CartesianIntervalCorrespondence.isAssociatedRight_iff_of_equivalence
      (IntervalCorrespondence.ofEdge (L.map p) e') M₁ fEdge g' hfEdge_snd
      (by simpa only [M₁, IntervalCorrespondence.withSource, IntervalCorrespondence.withTarget,
        IntervalCorrespondence.sourceInclusion, IntervalCorrespondence.ofEdge, Category.assoc]
        using hIncl 0)
      (by simpa only [M₁, IntervalCorrespondence.withSource, IntervalCorrespondence.withTarget,
        IntervalCorrespondence.targetInclusion, IntervalCorrespondence.ofEdge, Category.assoc]
        using hIncl 1)
      hfEdge_cat hpEdge hqEdge).1 hg'
  have hHomG : AreHomotopic (g' ≫ fFib 0) (fFib 1 ≫ gUniv) := by
    have h1 := ((IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).withTarget
      (fFib 1 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).target)
      (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 1)
        (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).targetEquivalence)).isAssociatedRight_withSource_comp_iff
      (fFib 0) (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 0)
        (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).sourceEquivalence) g'
    have h2 := IntervalCorrespondence.isAssociatedRight_withTarget_comp_iff
      (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)) hqEdge (fFib 1)
      (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 1)
        (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).targetEquivalence) hgUniv (g' ≫ fFib 0)
    exact h2.1 (h1.1 hM₁)
  have hCompIff : SSet.categoricalEquivalences g' ↔ SSet.categoricalEquivalences gUniv :=
    categoricalEquivalences_iff_of_homotopy_square (hfFib_cat 1) (hfFib_cat 0) hHomG
  exact hLiftIff.trans (hCompIff.trans hUnivIff.symm)

set_option backward.isDefEq.respectTransparency false in
/-- For any coCartesian fibration `p : E ⟶ S` classified by `χ : S↑ ⟶ catInfinity.{u}` and any
edge `e : Δ¹ ⟶ S`, the coCartesian pushforward functor `f` associated to `e` is a categorical
equivalence if and only if the edge functor `cocartesianEdgeFunctor χ e` represented by `χ` is a
categorical equivalence. -/
theorem ClassifiesAsCocartesian.categoricalEquivalences_edgeFunctor_iff {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesAsCocartesian p χ) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {f : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hf : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f) :
    SSet.categoricalEquivalences f ↔
      SSet.categoricalEquivalences (cocartesianEdgeFunctor χ e) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := hχ.2.isCartesianFibration
  let : InnerFibration (SSet.opFunctor.map p) := hpOp.innerFibration
  let : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  let eOp := oppositeEdge e
  have hPt (i : Fin 2) :
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (edgeEndpointPoint e i) =
        edgeEndpointPoint eOp i.rev := by
    have h1 : edgeEndpointPoint e i = stdSimplex.δ i.rev ≫ e := by
      fin_cases i
      · exact edgeEndpointPoint_zero e
      · exact edgeEndpointPoint_one e
    have h2 : edgeEndpointPoint eOp i.rev = stdSimplex.δ i ≫ eOp := by
      fin_cases i
      · exact edgeEndpointPoint_one eOp
      · exact edgeEndpointPoint_zero eOp
    rw [h1, h2, SSet.opFunctor.map_comp]
    have hnat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
      (SimplexCategory.δ i)
    rw [SimplexCategory.rev_map_δ] at hnat
    change stdSimplex.δ i ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ i.rev) at hnat
    dsimp only [eOp, oppositeEdge]
    rw [← Category.assoc, ← hnat, Category.assoc]
  let fibOpPb (i : Fin 2) : IsPullback
      (SSet.opFunctor.map (pullback.fst p (edgeEndpointPoint e i)))
      (SSet.opFunctor.map (pullback.snd p (edgeEndpointPoint e i)) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map p) (edgeEndpointPoint eOp i.rev) :=
    ((IsPullback.of_hasPullback p (edgeEndpointPoint e i)).map SSet.opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by simp [← hPt i])
  let fibOpIso (i : Fin 2) :
      (pullback p (edgeEndpointPoint e i)).op ≅
        pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp i.rev) :=
    (fibOpPb i).isoPullback
  let edgeOpPb : IsPullback
      (SSet.opFunctor.map (pullback.fst p e))
      (SSet.opFunctor.map (pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
      (SSet.opFunctor.map p) eOp :=
    ((IsPullback.of_hasPullback p e).map SSet.opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [eOp, oppositeEdge])
  let edgeOpIso : (pullback p e).op ≅ pullback (SSet.opFunctor.map p) eOp :=
    edgeOpPb.isoPullback
  have hEdge_fst : edgeOpIso.hom ≫ pullback.fst (SSet.opFunctor.map p) eOp =
      SSet.opFunctor.map (pullback.fst p e) := edgeOpPb.isoPullback_hom_fst
  have hEdge_snd : edgeOpIso.hom ≫ pullback.snd (SSet.opFunctor.map p) eOp =
      (IntervalCorrespondence.ofEdge p e).opposite.projection := edgeOpPb.isoPullback_hom_snd
  have hFib_fst (i : Fin 2) :
      (fibOpIso i).hom ≫ pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp i.rev) =
        SSet.opFunctor.map (pullback.fst p (edgeEndpointPoint e i)) :=
    (fibOpPb i).isoPullback_hom_fst
  let Mop := (IntervalCorrespondence.ofEdge p e).opposite
  let Mtarget := IntervalCorrespondence.ofEdge (SSet.opFunctor.map p) eOp
  have hSrc : Mop.sourceInclusion ≫ edgeOpIso.hom =
      (fibOpIso 1).hom ≫ Mtarget.sourceInclusion := by
    apply pullback.hom_ext
    · have hL : (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : Mtarget.sourceInclusion ≫ pullback.fst (SSet.opFunctor.map p) eOp =
          pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (SSet.opFunctor.map p) eOp 0).inv ≫
          pullback.fst (pullback.snd (SSet.opFunctor.map p) eOp) _) ≫
          pullback.fst (SSet.opFunctor.map p) eOp = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      calc (Mop.sourceInclusion ≫ edgeOpIso.hom) ≫ pullback.fst (SSet.opFunctor.map p) eOp
          = Mop.sourceInclusion ≫ SSet.opFunctor.map (pullback.fst p e) := by
              rw [Category.assoc, hEdge_fst]
        _ = SSet.opFunctor.map ((IntervalCorrespondence.ofEdge p e).targetInclusion ≫
              pullback.fst p e) := by
              rw [IntervalCorrespondence.opposite_sourceInclusion, ← Functor.map_comp]
        _ = (fibOpIso 1).hom ≫ pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 0) := by
              rw [hL]; exact (hFib_fst 1).symm
        _ = ((fibOpIso 1).hom ≫ Mtarget.sourceInclusion) ≫
              pullback.fst (SSet.opFunctor.map p) eOp := by
              rw [Category.assoc, hR]
    · have hL : Mop.sourceInclusion ≫ Mop.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (Mop.source ≫ pullback.fst Mop.projection _) ≫ Mop.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      have hR : Mtarget.sourceInclusion ≫ Mtarget.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (Mtarget.source ≫ pullback.fst Mtarget.projection _) ≫ Mtarget.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      calc (Mop.sourceInclusion ≫ edgeOpIso.hom) ≫ pullback.snd (SSet.opFunctor.map p) eOp
          = Mop.sourceInclusion ≫ Mop.projection := by rw [Category.assoc, hEdge_snd]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := hL
        _ = (fibOpIso 1).hom ≫ (Mtarget.sourceInclusion ≫ Mtarget.projection) := by
              rw [hR, SSet.comp_const]
        _ = ((fibOpIso 1).hom ≫ Mtarget.sourceInclusion) ≫
              pullback.snd (SSet.opFunctor.map p) eOp := by
              change (fibOpIso 1).hom ≫ (Mtarget.sourceInclusion ≫ pullback.snd (SSet.opFunctor.map p) eOp) = _
              rw [← Category.assoc]
  have hTgt : Mop.targetInclusion ≫ edgeOpIso.hom =
      (fibOpIso 0).hom ≫ Mtarget.targetInclusion := by
    apply pullback.hom_ext
    · have hL : (IntervalCorrespondence.ofEdge p e).sourceInclusion ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : Mtarget.targetInclusion ≫ pullback.fst (SSet.opFunctor.map p) eOp =
          pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (SSet.opFunctor.map p) eOp 1).inv ≫
          pullback.fst (pullback.snd (SSet.opFunctor.map p) eOp) _) ≫
          pullback.fst (SSet.opFunctor.map p) eOp = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      calc (Mop.targetInclusion ≫ edgeOpIso.hom) ≫ pullback.fst (SSet.opFunctor.map p) eOp
          = Mop.targetInclusion ≫ SSet.opFunctor.map (pullback.fst p e) := by
              rw [Category.assoc, hEdge_fst]
        _ = SSet.opFunctor.map ((IntervalCorrespondence.ofEdge p e).sourceInclusion ≫
              pullback.fst p e) := by
              rw [IntervalCorrespondence.opposite_targetInclusion, ← Functor.map_comp]
        _ = (fibOpIso 0).hom ≫ pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) := by
              rw [hL]; exact (hFib_fst 0).symm
        _ = ((fibOpIso 0).hom ≫ Mtarget.targetInclusion) ≫
              pullback.fst (SSet.opFunctor.map p) eOp := by
              rw [Category.assoc, hR]
    · have hL : Mop.targetInclusion ≫ Mop.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (Mop.target ≫ pullback.fst Mop.projection _) ≫ Mop.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      have hR : Mtarget.targetInclusion ≫ Mtarget.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (Mtarget.target ≫ pullback.fst Mtarget.projection _) ≫ Mtarget.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      calc (Mop.targetInclusion ≫ edgeOpIso.hom) ≫ pullback.snd (SSet.opFunctor.map p) eOp
          = Mop.targetInclusion ≫ Mop.projection := by rw [Category.assoc, hEdge_snd]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := hL
        _ = (fibOpIso 0).hom ≫ (Mtarget.targetInclusion ≫ Mtarget.projection) := by
              rw [hR, SSet.comp_const]
        _ = ((fibOpIso 0).hom ≫ Mtarget.targetInclusion) ≫
              pullback.snd (SSet.opFunctor.map p) eOp := by
              change (fibOpIso 0).hom ≫ (Mtarget.targetInclusion ≫ pullback.snd (SSet.opFunctor.map p) eOp) = _
              rw [← Category.assoc]
  have hfOp : Mop.IsAssociatedRight (SSet.opFunctor.map f) :=
    ((IntervalCorrespondence.ofEdge p e).isAssociatedRight_opposite_iff f).2 hf
  let gOp : pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) ⟶
      pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 0) :=
    (fibOpIso 0).inv ≫ SSet.opFunctor.map f ≫ (fibOpIso 1).hom
  have hgOp : Mtarget.IsAssociatedRight gOp := by
    obtain ⟨G, hG⟩ := hfOp
    let H : pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) ⊗ (Δ[1] : SSet.{u}) ⟶
        pullback (SSet.opFunctor.map p) eOp :=
      ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) ≫ G.hom ≫ edgeOpIso.hom
    have hFaceW (i : Fin 2) :
        IntervalCorrespondence.intervalFace (pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1)) i ≫
            ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) =
          (fibOpIso 0).inv ≫ IntervalCorrespondence.intervalFace _ i := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
    have hEdgeW (y : (pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1)) _⦋0⦌) :
        IntervalCorrespondence.intervalEdge y ≫ ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) =
          IntervalCorrespondence.intervalEdge (((fibOpIso 0).inv).app (op ⦋0⦌) y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    refine ⟨⟨H, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · calc H ≫ Mtarget.projection
          = ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) ≫ G.hom ≫ Mop.projection := by
              dsimp only [H, Mtarget, IntervalCorrespondence.ofEdge]
              rw [Category.assoc, Category.assoc, hEdge_snd]
        _ = snd _ Δ[1] := by rw [G.over, whiskerRight_snd]
    · calc IntervalCorrespondence.intervalFace _ 0 ≫ H
          = (fibOpIso 0).inv ≫ (IntervalCorrespondence.intervalFace _ 0 ≫ G.hom) ≫ edgeOpIso.hom := by
              dsimp only [H]
              rw [← Category.assoc, hFaceW 0, Category.assoc, Category.assoc]
        _ = (fibOpIso 0).inv ≫ SSet.opFunctor.map f ≫ (Mop.sourceInclusion ≫ edgeOpIso.hom) := by
              rw [G.atSource]; simp only [Category.assoc]
        _ = gOp ≫ Mtarget.sourceInclusion := by
              rw [hSrc]; simp only [gOp, Category.assoc]
    · calc IntervalCorrespondence.intervalFace _ 1 ≫ H
          = (fibOpIso 0).inv ≫ (IntervalCorrespondence.intervalFace _ 1 ≫ G.hom) ≫ edgeOpIso.hom := by
              dsimp only [H]
              rw [← Category.assoc, hFaceW 1, Category.assoc, Category.assoc]
        _ = (fibOpIso 0).inv ≫ (Mop.targetInclusion ≫ edgeOpIso.hom) := by
              rw [G.atTarget]
        _ = Mtarget.targetInclusion := by
              rw [hTgt, Iso.inv_hom_id_assoc]
    · have hPb : IsPullback edgeOpIso.inv (pullback.snd (SSet.opFunctor.map p) eOp)
          Mop.projection (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hEdge_snd]⟩
      have hEq : (IntervalCorrespondence.intervalEdge y ≫ H) ≫ edgeOpIso.inv =
          IntervalCorrespondence.intervalEdge (((fibOpIso 0).inv).app (op ⦋0⦌) y) ≫ G.hom := by
        calc (IntervalCorrespondence.intervalEdge y ≫ H) ≫ edgeOpIso.inv
            = (IntervalCorrespondence.intervalEdge y ≫ ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u}))) ≫
                G.hom ≫ (edgeOpIso.hom ≫ edgeOpIso.inv) := by
              simp only [H, Category.assoc]
          _ = IntervalCorrespondence.intervalEdge (((fibOpIso 0).inv).app (op ⦋0⦌) y) ≫ G.hom := by
              rw [hEdgeW y, Iso.hom_inv_id, Category.comp_id]
      exact isCartesianEdge_of_isPullback hPb _ (hEq.symm ▸ hG _)
  have hCartIff := hχ.2.categoricalEquivalences_edgeFunctor_iff eOp hgOp
  have hOpIff : SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences gOp := by
    refine (SSet.categoricalEquivalences_op_iff f).symm.trans ?_
    constructor
    · intro h
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))
    · intro h
      have hEq : SSet.opFunctor.map f = (fibOpIso 0).hom ≫ gOp ≫ (fibOpIso 1).inv := by
        simp only [gOp, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hEq]
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))
  exact hOpIff.trans hCartIff

set_option backward.isDefEq.respectTransparency false in
/-- For a strict diagram `F : C ⥤ SSet.{u}` classifying `p : E ⟶ nerve C` under the corrected
coCartesian convention `ClassifiesAsCocartesianDiagram`, along any morphism `α : a ⟶ b` of `C`,
an associated coCartesian pushforward `e_!` is a categorical equivalence if and only if the actual
diagram functor `F.map α` is a categorical equivalence. -/
theorem ClassifiesAsCocartesianDiagram.categoricalEquivalences_edgeFunctor_iff
    {C : Type u} [SmallCategory C] {E : SSet.{u}} {p : E ⟶ nerve C}
    {F : C ⥤ SSet.{u}} {hF : ∀ c, (F.obj c).Quasicategory}
    (hχ : ClassifiesAsCocartesianDiagram p F hF) {a b : C} (α : a ⟶ b)
    {e_shriek : pullback p (edgeEndpointPoint (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)) 0) ⟶
      pullback p (edgeEndpointPoint (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)) 1)}
    (hl : (IntervalCorrespondence.ofEdge p
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α))).IsAssociatedLeft e_shriek) :
    SSet.categoricalEquivalences e_shriek ↔ SSet.categoricalEquivalences (F.map α) := by
  let e : (Δ[1] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)
  let Fop := F ⋙ SSet.opFunctor
  let hFop : ∀ c, (Fop.obj c).Quasicategory := fun c ↦ letI := hF c; quasicategory_op
  let χOp := RelativeNerve.strictQuasicategoryDiagramNerve Fop hFop
  have hLit : ClassifiesAsCocartesian p χOp :=
    (classifiesAsCocartesianDiagram_iff_literal_opDiagram p F hF).1 hχ
  have h1 := hLit.categoricalEquivalences_edgeFunctor_iff e hl
  let eCat : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e ≫ χOp
  have hEdgeMap : (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (oppositeEdge e) ≫
        SSet.opFunctor.map χOp ≫ catInfinity.oppositeIso.hom =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map eCat ≫ catInfinity.oppositeIso.hom := by
    have h1' : (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.opIso ⦋1⦌).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (uliftStdIso.{u, u + 1} ⦋1⦌).inv := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
      apply ULift.ext; apply opObjEquiv.injective; apply stdSimplex.ext; intro j
      rfl
    dsimp only [oppositeEdge, eCat]
    rw [Functor.map_comp, ← Category.assoc (uliftStdIso.{u, u + 1} ⦋1⦌).inv,
      ← Category.assoc (uliftStdIso.{u, u + 1} ⦋1⦌).inv, h1']
    simp only [Functor.map_comp, Category.assoc]
    rfl
  obtain ⟨hSrc, hTgt, hAmbEq⟩ := HigherToposTheory.oppositeIso_edge_eq eCat
  have hEdgeVal : eCat = (RelativeNerve.strictQuasicategoryDiagramNerveEdge Fop hFop α).val := by
    dsimp only [eCat, RelativeNerve.strictQuasicategoryDiagramNerveEdge]
    rw [← Category.assoc]
    rfl
  have hFunEq :
      ∃ (hS : catInfinityEdgeSource eCat = ⟨Fop.obj a, hFop a⟩)
        (hT : catInfinityEdgeTarget eCat = ⟨Fop.obj b, hFop b⟩),
        catInfinityEdgeFunctor eCat =
          eqToHom (congrArg Subtype.val hS) ≫
            Fop.map α ≫
            eqToHom (congrArg Subtype.val hT.symm) := by
    let eN := RelativeNerve.strictQuasicategoryDiagramNerveEdge Fop hFop α
    have hS : catInfinityEdgeSource eCat = ⟨Fop.obj a, hFop a⟩ := by
      have h := eN.property.1
      rw [← hEdgeVal] at h
      unfold catInfinityEdgeSource catInfinityVertex
      rw [edgeEndpointPoint_zero]
      exact h
    have hT : catInfinityEdgeTarget eCat = ⟨Fop.obj b, hFop b⟩ := by
      have h := eN.property.2
      rw [← hEdgeVal] at h
      unfold catInfinityEdgeTarget catInfinityVertex
      rw [edgeEndpointPoint_one]
      exact h
    refine ⟨hS, hT, ?_⟩
    have hAux : ∀ (X Y : SmallQuasicategory.{u}) (hX : X = ⟨Fop.obj a, hFop a⟩)
        (hY : Y = ⟨Fop.obj b, hFop b⟩)
        (g : CoherentNerveEdge (show catInfinitySimplicial.{u} from X) Y),
        g.val = eN.val →
        catInfinity.homVertexEquiv X Y
            (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u}) X Y g) =
          eqToHom (congrArg Subtype.val hX) ≫ Fop.map α ≫ eqToHom (congrArg Subtype.val hY.symm) := by
      rintro _ _ rfl rfl g hg
      have hg' : g = eN := Subtype.ext hg
      subst hg'
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact RelativeNerve.strictQuasicategoryDiagramNerve_edge Fop hFop α
    exact hAux _ _ hS hT (catInfinityEdgeAsNerveEdge eCat) hEdgeVal
  obtain ⟨hS, hT, hCatEq⟩ := hFunEq
  have hCocartIff : SSet.categoricalEquivalences (cocartesianEdgeFunctor χOp e) ↔
      SSet.categoricalEquivalences (Fop.map α) := by
    have hEqEdge :
        SSet.categoricalEquivalences (cocartesianEdgeFunctor χOp e) ↔
          SSet.categoricalEquivalences
            (ambientOppositeEdgeFunctor ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map eCat ≫
              catInfinity.oppositeIso.hom)) := by
      change SSet.categoricalEquivalences (ambientOppositeEdgeFunctor _) ↔ _
      rw [hEdgeMap]
    rw [hEqEdge, hAmbEq, hCatEq]
    constructor
    · intro h
      have hIso : Fop.map α =
          eqToHom (congrArg Subtype.val hS.symm) ≫
            eqToHom (congrArg Subtype.val hSrc.symm) ≫
            (eqToHom (congrArg Subtype.val hSrc) ≫
              (eqToHom (congrArg Subtype.val hS) ≫ Fop.map α ≫
                eqToHom (congrArg Subtype.val hT.symm)) ≫
              eqToHom (congrArg Subtype.val hTgt.symm)) ≫
            eqToHom (congrArg Subtype.val hTgt) ≫
            eqToHom (congrArg Subtype.val hT) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      rw [hIso]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.comp_mem _ _ h
            (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
              (SSet.categoricalEquivalences.of_isIso _))))
    · intro h
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
            (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _)))
          (SSet.categoricalEquivalences.of_isIso _))
  exact h1.trans (hCocartIff.trans (SSet.categoricalEquivalences_op_iff (F.map α)))

/-- **HTT Warning 3.3.2.4 (arbitrary base compatibility, literal predicates).** Given a
biCartesian fibration `p : E ⟶ S` equipped with a Cartesian classifying functor
`χCart : S↑ ⟶ catInfinity.{u}.op` and a literal coCartesian classifying functor
`χCocart : S↑ ⟶ catInfinity.{u}`, for every edge `e : Δ¹ ⟶ S`, any coCartesian pushforward `e_!`
and Cartesian pullback `e^*` satisfy `e_! ⊣ e^*`, and all four associated functors (`e_!`, `e^*`,
`cartesianEdgeFunctor χCart e`, `cocartesianEdgeFunctor χCocart e`) are simultaneously categorical
equivalences or non-equivalences. -/
theorem dualClassifications_edge_equivalences_tfae {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p)
    {χCart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    {χCocart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hCart : ClassifiesAsCartesian p χCart) (hCocart : ClassifiesAsCocartesian p χCocart)
    (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    {e_star : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star) :
    IsQuasicategoryLeftAdjoint e_shriek e_star ∧
    List.TFAE
      [SSet.categoricalEquivalences e_shriek,
        SSet.categoricalEquivalences e_star,
        SSet.categoricalEquivalences (cartesianEdgeFunctor χCart e),
        SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart e)] := by
  refine ⟨hp.isQuasicategoryLeftAdjoint_of_associated e hl hr, ?_⟩
  have h12 := hp.categoricalEquivalences_associatedLeft_iff_associatedRight e hl hr
  have h23 := hCart.categoricalEquivalences_edgeFunctor_iff e hr
  have h14 := hCocart.categoricalEquivalences_edgeFunctor_iff e hl
  tfae_finish

/-- **HTT Warning 3.3.2.4 (corrected strict-diagram coCartesian compatibility).** Given a
biCartesian fibration `p : E ⟶ nerve C` classified as a Cartesian fibration by
`χCart : (nerve C)↑ ⟶ catInfinity.{u}.op` and under the corrected Hub `#3655` coCartesian
convention by a strict diagram `F : C ⥤ SSet.{u}`, along every morphism `α : a ⟶ b` of `C`,
`e_! ⊣ e^*` and categorical equivalence of `e_!`, `e^*`, `cartesianEdgeFunctor χCart e`, and the
actual covariant pushforward `F.map α` all coincide. -/
theorem dualClassifications_diagram_edge_equivalences_tfae {C : Type u} [SmallCategory C]
    {E : SSet.{u}} {p : E ⟶ nerve C} (hp : IsBicartesianFibration p)
    {χCart : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ catInfinity.{u}.op}
    {F : C ⥤ SSet.{u}} {hF : ∀ c, (F.obj c).Quasicategory}
    (hCart : ClassifiesAsCartesian p χCart) (hCocart : ClassifiesAsCocartesianDiagram p F hF)
    {a b : C} (α : a ⟶ b)
    {e_shriek : pullback p (edgeEndpointPoint (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)) 0) ⟶
      pullback p (edgeEndpointPoint (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)) 1)}
    {e_star : pullback p (edgeEndpointPoint (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)) 1) ⟶
      pullback p (edgeEndpointPoint (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)) 0)}
    (hl : (IntervalCorrespondence.ofEdge p
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α))).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α))).IsAssociatedRight e_star) :
    IsQuasicategoryLeftAdjoint e_shriek e_star ∧
    List.TFAE
      [SSet.categoricalEquivalences e_shriek,
        SSet.categoricalEquivalences e_star,
        SSet.categoricalEquivalences
          (cartesianEdgeFunctor χCart (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α))),
        SSet.categoricalEquivalences (F.map α)] := by
  let e : (Δ[1] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α)
  refine ⟨hp.isQuasicategoryLeftAdjoint_of_associated e hl hr, ?_⟩
  have h12 := hp.categoricalEquivalences_associatedLeft_iff_associatedRight e hl hr
  have h23 := hCart.categoricalEquivalences_edgeFunctor_iff e hr
  have h14 := hCocart.categoricalEquivalences_edgeFunctor_iff α hl
  tfae_finish

/-! ### Section 3b: General-base corrected coCartesian classification (`ClassifiesCocartesianFibration`) -/

/-- **Corrected coCartesian classification bridge (Hub `#3655`).** Mounted
`ClassifiesCocartesianFibration` (`Chapter5/PresentableFibrationClassifiers.lean`) is
definitionally `ClassifiesAsCocartesianVia catInfinityOpposite`. -/
theorem classifiesCocartesianFibration_iff_classifiesAsCocartesianVia {E S : SSet.{u}}
    (p : E ⟶ S) (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}) :
    ClassifiesCocartesianFibration p χ ↔
      ClassifiesAsCocartesianVia catInfinityOpposite p χ :=
  Iff.rfl

/-- **HTT Warning 3.3.2.4 (arbitrary base existence, corrected coCartesian convention).** Every
biCartesian fibration `p : E ⟶ S` between small simplicial sets simultaneously admits a
contravariant Cartesian classifying functor `χCart : S↑ ⟶ catInfinity.{u}.op` and a corrected
covariant coCartesian classifying functor `χCocart : S↑ ⟶ catInfinity.{u}` (sending vertices to
actual fibers `X_s` and edges to actual pushforwards `e_!`). -/
theorem exists_dualClassifications_corrected {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p) :
    ∃ (χCart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op)
      (χCocart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}),
      ClassifiesAsCartesian p χCart ∧ ClassifiesCocartesianFibration p χCocart := by
  obtain ⟨χCart, hCart⟩ := exists_classifiesAsCartesian hp.1
  obtain ⟨χCocart, hCocart⟩ := exists_classifiesCocartesianFibration hp.2
  exact ⟨χCart, χCocart, hCart, hCocart⟩

/-- If `χ` classifies a coCartesian fibration `p` under the corrected convention
(`ClassifiesCocartesianFibration`) and `F` is the functor represented by `classifierEdge χ e`,
then `F` is a categorical equivalence if and only if any associated coCartesian pushforward `g`
along `e` is a categorical equivalence. -/
theorem categoricalEquivalences_correctedEdgeFunctor_iff {E S : SSet.{u}}
    {p : E ⟶ S} {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration p χ) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g)
    {C D : SmallQuasicategory.{u}} {F : C.1 ⟶ D.1}
    (hF : classifierEdge χ e = catInfinityEdgeOf F) :
    SSet.categoricalEquivalences g ↔ SSet.categoricalEquivalences F := by
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  have : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  have := C.2
  have := D.2
  obtain ⟨u, v, hu, hv, hsq⟩ := hχ.areEquivalentFunctors e hg hF
  exact categoricalEquivalences_iff_of_homotopy_square hu hv hsq

/-- **HTT Warning 3.3.2.4 (arbitrary base compatibility, corrected coCartesian convention).**
Given a biCartesian fibration `p : E ⟶ S` classified as a Cartesian fibration by
`χCart : S↑ ⟶ catInfinity.{u}.op` and under the corrected coCartesian convention by
`χCocart : S↑ ⟶ catInfinity.{u}`, along every edge `e : Δ¹ ⟶ S`, for any functor
`F : C.1 ⟶ D.1` representing `classifierEdge χCocart e`, any associated pushforward `e_!` and
pullback `e^*` satisfy `e_! ⊣ e^*`, and categorical equivalence of `e_!`, `e^*`,
`cartesianEdgeFunctor χCart e`, and the actual pushforward `F` all coincide. -/
theorem dualClassifications_corrected_edge_equivalences_tfae {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p)
    {χCart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    {χCocart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hCart : ClassifiesAsCartesian p χCart) (hCocart : ClassifiesCocartesianFibration p χCocart)
    (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    {e_star : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star)
    {C D : SmallQuasicategory.{u}} {F : C.1 ⟶ D.1}
    (hF : classifierEdge χCocart e = catInfinityEdgeOf F) :
    IsQuasicategoryLeftAdjoint e_shriek e_star ∧
    List.TFAE
      [SSet.categoricalEquivalences e_shriek,
        SSet.categoricalEquivalences e_star,
        SSet.categoricalEquivalences (cartesianEdgeFunctor χCart e),
        SSet.categoricalEquivalences F] := by
  refine ⟨hp.isQuasicategoryLeftAdjoint_of_associated e hl hr, ?_⟩
  have h12 := hp.categoricalEquivalences_associatedLeft_iff_associatedRight e hl hr
  have h23 := hCart.categoricalEquivalences_edgeFunctor_iff e hr
  have h14 := categoricalEquivalences_correctedEdgeFunctor_iff hCocart e hl hF
  tfae_finish

/-- Existential form of `dualClassifications_corrected_edge_equivalences_tfae`: automatically
extracts the functor `F : C.1 ⟶ D.1` representing `classifierEdge χCocart e` via
`exists_eq_catInfinityEdgeOf` and pairs it with the full equivalence square
`AreEquivalentFunctors e_shriek F`. -/
theorem dualClassifications_corrected_exists_edgeFunctor_tfae {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p)
    {χCart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    {χCocart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hCart : ClassifiesAsCartesian p χCart) (hCocart : ClassifiesCocartesianFibration p χCocart)
    (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    {e_star : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star) :
    ∃ (C D : SmallQuasicategory.{u}) (F : C.1 ⟶ D.1),
      classifierEdge χCocart e = catInfinityEdgeOf F ∧
      AreEquivalentFunctors e_shriek F ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      List.TFAE
        [SSet.categoricalEquivalences e_shriek,
          SSet.categoricalEquivalences e_star,
          SSet.categoricalEquivalences (cartesianEdgeFunctor χCart e),
          SSet.categoricalEquivalences F] := by
  let C := catInfinity.vertexEquiv
    (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ classifierEdge χCocart e))
  let D := catInfinity.vertexEquiv
    (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ classifierEdge χCocart e))
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf (classifierEdge χCocart e) (C := C) (D := D) rfl rfl
  have hTfae := dualClassifications_corrected_edge_equivalences_tfae hp hCart hCocart e hl hr hF
  exact ⟨C, D, F, hF, hCocart.areEquivalentFunctors e hl hF, hTfae.1, hTfae.2⟩

/-! ### Section 4: Explicit asymmetric biCartesian witness (`σ₁ : Δ² ⟶ Δ¹`) -/

/-- The concrete asymmetric biCartesian fibration `σ₁ : Δ[2] ⟶ Δ[1]`, sending `0 ↦ 0` and
`1, 2 ↦ 1`. Its strict fibers are `Δ⁰` (over `0`) and `Δ¹` (over `1`). -/
abbrev asymmetricProjection : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.σ (1 : Fin 2)

private def uliftSigmaOrderHom (k : Fin 2) : ULift.{u} (Fin 3) →o ULift.{u} (Fin 2) where
  toFun x := ULift.up ((SimplexCategory.σ k).toOrderHom x.down)
  monotone' _ _ h := (SimplexCategory.σ k).toOrderHom.monotone h

private theorem stdSimplex_σ_eq_nerveMap (k : Fin 2) :
    (stdSimplex.σ k : (Δ[2] : SSet.{u}) ⟶ Δ[1]) =
      (stdSimplex.isoNerve 2).hom ≫
        nerveMap (uliftSigmaOrderHom.{u} k).monotone.functor ≫
        (stdSimplex.isoNerve 1).inv := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  rfl

private theorem isCartesianFibration_stdSimplex_σ_one :
    IsCartesianFibration (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) := by
  have hFib : (uliftSigmaOrderHom.{u} 1).monotone.functor.IsFibered := by
    apply isFibered_orderHom_of_exists_greatest
    intro ⟨b⟩ ⟨k⟩ hk
    have hk' : k ≤ (SimplexCategory.σ (1 : Fin 2)).toOrderHom b := hk
    by_cases h : k = (SimplexCategory.σ (1 : Fin 2)).toOrderHom b
    · exact ⟨⟨b⟩, le_rfl, congrArg ULift.up h.symm, fun _ hx _ ↦ hx⟩
    · refine ⟨⟨0⟩, Fin.zero_le b, ?_, ?_⟩
      · apply congrArg ULift.up
        fin_cases b <;> fin_cases k <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      · rintro ⟨x⟩ _ hx
        have hx0 : (SimplexCategory.σ (1 : Fin 2)).toOrderHom x ≤
            (SimplexCategory.σ (1 : Fin 2)).toOrderHom 0 := hx
        change x ≤ (0 : Fin 3)
        fin_cases x <;> simp_all [SimplexCategory.σ, Fin.predAbove]
  rw [stdSimplex_σ_eq_nerveMap 1]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 hFib)
      (isCartesianFibration_of_isIso _))

private theorem isCartesianFibration_stdSimplex_σ_zero :
    IsCartesianFibration (stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) := by
  have hFib : (uliftSigmaOrderHom.{u} 0).monotone.functor.IsFibered := by
    apply isFibered_orderHom_of_exists_greatest
    intro ⟨b⟩ ⟨k⟩ hk
    have hk' : k ≤ (SimplexCategory.σ (0 : Fin 2)).toOrderHom b := hk
    by_cases h : k = (SimplexCategory.σ (0 : Fin 2)).toOrderHom b
    · exact ⟨⟨b⟩, le_rfl, congrArg ULift.up h.symm, fun _ hx _ ↦ hx⟩
    · refine ⟨⟨1⟩, ?_, ?_, ?_⟩
      · change (1 : Fin 3) ≤ b
        fin_cases b <;> fin_cases k <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      · apply congrArg ULift.up
        fin_cases b <;> fin_cases k <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      · rintro ⟨x⟩ _ hx
        have hx0 : (SimplexCategory.σ (0 : Fin 2)).toOrderHom x ≤
            (SimplexCategory.σ (0 : Fin 2)).toOrderHom 1 := hx
        change x ≤ (1 : Fin 3)
        fin_cases x <;> simp_all [SimplexCategory.σ, Fin.predAbove]
  rw [stdSimplex_σ_eq_nerveMap 0]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 hFib)
      (isCartesianFibration_of_isIso _))

/-- `asymmetricProjection : Δ[2] ⟶ Δ[1]` is a Cartesian fibration. -/
theorem isCartesianFibration_asymmetricProjection :
    IsCartesianFibration asymmetricProjection.{u} :=
  isCartesianFibration_stdSimplex_σ_one

/-- `asymmetricProjection : Δ[2] ⟶ Δ[1]` is a coCartesian fibration. -/
theorem isCocartesianFibration_asymmetricProjection :
    IsCocartesianFibration asymmetricProjection.{u} := by
  change IsCartesianFibration (SSet.opFunctor.map asymmetricProjection.{u})
  have hRev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 2)) =
      SimplexCategory.σ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i <;> decide
  have hNat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.σ (0 : Fin 2))
  rw [hRev] at hNat
  have hEq : SSet.opFunctor.map asymmetricProjection.{u} =
      (stdSimplex.opIso ⦋2⦌).hom ≫ stdSimplex.σ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv := by
    change SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2)) = _
    rw [← Category.assoc, Iso.eq_comp_inv]
    calc SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).hom
        = (stdSimplex.opIso ⦋2⦌).hom ≫ ((stdSimplex.opIso ⦋2⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2))) ≫ (stdSimplex.opIso ⦋1⦌).hom := by
          simp only [Iso.hom_inv_id_assoc, Category.assoc]
      _ = (stdSimplex.opIso ⦋2⦌).hom ≫ stdSimplex.σ (0 : Fin 2) := by
          have hNat' : (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2)) =
              stdSimplex.σ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv := hNat.symm
          rw [hNat', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hEq]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp isCartesianFibration_stdSimplex_σ_zero
      (isCartesianFibration_of_isIso _))

/-- `asymmetricProjection : Δ[2] ⟶ Δ[1]` is a biCartesian fibration. -/
theorem isBicartesianFibration_asymmetricProjection :
    IsBicartesianFibration asymmetricProjection.{u} :=
  ⟨isCartesianFibration_asymmetricProjection, isCocartesianFibration_asymmetricProjection⟩

/-- The strict fiber of `asymmetricProjection` over `0 ∈ Δ[1]` is isomorphic to `Δ[0]`. -/
@[expose] def asymmetricFiberZeroIso :
    correspondenceFiber asymmetricProjection.{u} 0 ≅ Δ[0] := by
  let incl : (Δ[0] : SSet.{u}) ⟶ Δ[2] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))
  have hComm : incl ≫ asymmetricProjection.{u} =
      𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom (0 : Fin 3) = 0
    decide
  let cone := PullbackCone.mk incl (𝟙 (Δ[0] : SSet.{u})) hComm
  let pb : IsPullback incl (𝟙 (Δ[0] : SSet.{u})) asymmetricProjection.{u}
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux' cone fun s ↦ by
      refine ⟨s.snd, ?_, Category.comp_id _, fun _ hm₂ ↦ by
        change _ ≫ 𝟙 (Δ[0] : SSet.{u}) = s.snd at hm₂
        rwa [Category.comp_id] at hm₂⟩
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      apply stdSimplex.ext
      intro j
      have hCond := congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom j) s.condition
      change (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((s.fst.app d x).down.toOrderHom j) = 0 at hCond
      have h0 : (s.fst.app d x).down.toOrderHom j = 0 := by
        generalize (s.fst.app d x).down.toOrderHom j = v at hCond ⊢
        fin_cases v <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      exact h0.symm)
  exact pb.isoPullback.symm

/-- The strict fiber of `asymmetricProjection` over `1 ∈ Δ[1]` is isomorphic to `Δ[1]`. -/
@[expose] def asymmetricFiberOneIso :
    correspondenceFiber asymmetricProjection.{u} 1 ≅ Δ[1] := by
  let incl : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)
  let toPt : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hComm : incl ≫ asymmetricProjection.{u} =
      toPt ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (x.down.toOrderHom j)) = 1
    generalize x.down.toOrderHom j = v
    fin_cases v <;> decide
  let toOne : Fin 3 → Fin 2 := fun x ↦ match x with
    | 0 => 0
    | 1 => 0
    | 2 => 1
  let cone := PullbackCone.mk incl toPt hComm
  let pb : IsPullback incl toPt asymmetricProjection.{u}
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux' cone fun s ↦ by
      let liftMap : s.pt ⟶ Δ[1] :=
        { app := fun d ↦ ↾fun x ↦ stdSimplex.objEquiv.symm
            (SimplexCategory.mkHom
              { toFun := fun j ↦ toOne ((s.fst.app d x).down.toOrderHom j)
                monotone' := fun i j h ↦ by
                  have hle := (s.fst.app d x).down.toOrderHom.monotone h
                  have hi : (SimplexCategory.σ (1 : Fin 2)).toOrderHom
                      ((s.fst.app d x).down.toOrderHom i) = 1 :=
                    congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom i) s.condition
                  have hj : (SimplexCategory.σ (1 : Fin 2)).toOrderHom
                      ((s.fst.app d x).down.toOrderHom j) = 1 :=
                    congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom j) s.condition
                  have hmono : ∀ a b : Fin 3, a ≤ b →
                      (SimplexCategory.σ (1 : Fin 2)).toOrderHom a = 1 →
                      (SimplexCategory.σ (1 : Fin 2)).toOrderHom b = 1 →
                      toOne a ≤ toOne b := by decide
                  exact hmono _ _ hle hi hj })
          naturality := fun d₁ d₂ φ ↦ by
            ext x
            apply stdSimplex.ext
            intro j
            have hNat := congrArg (fun y : (Δ[2] : SSet.{u}).obj d₂ ↦ y.down.toOrderHom j)
              (ConcreteCategory.congr_hom (s.fst.naturality φ) x)
            exact congrArg toOne hNat }
      refine ⟨liftMap, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      · apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        apply stdSimplex.ext
        intro j
        have hCond := congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom j) s.condition
        change (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((s.fst.app d x).down.toOrderHom j) = 1 at hCond
        change (SimplexCategory.δ (0 : Fin 3)).toOrderHom (toOne ((s.fst.app d x).down.toOrderHom j)) =
          (s.fst.app d x).down.toOrderHom j
        generalize (s.fst.app d x).down.toOrderHom j = v at hCond ⊢
        fin_cases v <;> simp_all [toOne, SimplexCategory.σ, SimplexCategory.δ, Fin.predAbove, Fin.succAbove]
      · intro m hm₁ _
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        apply stdSimplex.ext
        intro j
        have hEq := congrArg (fun f : s.pt ⟶ Δ[2] ↦ (f.app d x).down.toOrderHom j) hm₁
        change (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((m.app d x).down.toOrderHom j) =
          (s.fst.app d x).down.toOrderHom j at hEq
        change (m.app d x).down.toOrderHom j = toOne ((s.fst.app d x).down.toOrderHom j)
        rw [← hEq]
        generalize (m.app d x).down.toOrderHom j = v
        fin_cases v <;> decide)
  exact pb.isoPullback.symm

/-- No map `Δ[0] ⟶ Δ[1]` is a categorical equivalence (since `Ho(Δ[1]) ≃ Fin 2` has two
non-isomorphic objects while `Ho(Δ[0])` has one). -/
theorem not_categoricalEquivalences_from_deltaZero_to_deltaOne
    (f : (Δ[0] : SSet.{u}) ⟶ Δ[1]) : ¬ SSet.categoricalEquivalences f := by
  intro hf
  have hEq : (mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  obtain ⟨a₀, ⟨iso₀⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
    (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
  obtain ⟨a₁, ⟨iso₁⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
    (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
  have ha : a₀ = a₁ := by
    induction a₀ using HomotopyCategory.rec with
    | mk x₀ =>
      induction a₁ using HomotopyCategory.rec with
      | mk x₁ =>
        exact congrArg HomotopyCategory.mk
          (stdSimplex.ext x₀ x₁ fun j ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  have hIso : HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≅
      HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
    iso₁.symm ≪≫ eqToIso (congrArg (mapHomotopyCategory f).obj ha.symm) ≪≫ iso₀
  obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom hIso.hom
  have h0 : e.edge.down.toOrderHom 0 = 1 :=
    congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x.down.toOrderHom 0) e.src_eq
  have h1 : e.edge.down.toOrderHom 1 = 0 :=
    congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x.down.toOrderHom 0) e.tgt_eq
  have hmono : e.edge.down.toOrderHom 0 ≤ e.edge.down.toOrderHom 1 :=
    e.edge.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h0, h1] at hmono
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hmono

/-- No map `Δ[1] ⟶ Δ[0]` is a categorical equivalence. -/
theorem not_categoricalEquivalences_from_deltaOne_to_deltaZero
    (g : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : ¬ SSet.categoricalEquivalences g := by
  intro hg
  obtain ⟨f, hA, hB⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 hg
  have hf : SSet.categoricalEquivalences f :=
    (SSet.categoricalEquivalences_iff_exists_inverse f).2 ⟨g, hB, hA⟩
  exact not_categoricalEquivalences_from_deltaZero_to_deltaOne f hf

/-- Neither direction between the strict fibers of `asymmetricProjection` admits any categorical
equivalence. -/
theorem not_exists_categoricalEquivalence_asymmetricFibers :
    (∀ f : correspondenceFiber asymmetricProjection.{u} 0 ⟶
        correspondenceFiber asymmetricProjection.{u} 1, ¬ SSet.categoricalEquivalences f) ∧
    (∀ g : correspondenceFiber asymmetricProjection.{u} 1 ⟶
        correspondenceFiber asymmetricProjection.{u} 0, ¬ SSet.categoricalEquivalences g) := by
  constructor
  · intro f hf
    apply not_categoricalEquivalences_from_deltaZero_to_deltaOne
      (asymmetricFiberZeroIso.{u}.inv ≫ f ≫ asymmetricFiberOneIso.{u}.hom)
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso _))
  · intro g hg
    apply not_categoricalEquivalences_from_deltaOne_to_deltaZero
      (asymmetricFiberOneIso.{u}.inv ≫ g ≫ asymmetricFiberZeroIso.{u}.hom)
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hg (SSet.categoricalEquivalences.of_isIso _))

/-- **Concrete asymmetric witness for HTT Warning 3.3.2.4.**
For `asymmetricProjection : Δ[2] ⟶ Δ[1]`:
1. It is both a Cartesian fibration and a coCartesian fibration.
2. Along the nondegenerate edge `𝟙 Δ[1]`, its coCartesian pushforward `e_!` and Cartesian pullback
   `e^*` satisfy `e_! ⊣ e^*`, and neither `e_!` nor `e^*` is a categorical equivalence.
3. It is classified both by a contravariant functor `χCart : (Δ[1])↑ ⟶ catInfinity.{u}.op` and by
   a literal covariant functor `χCocart : (Δ[1])↑ ⟶ catInfinity.{u}`, and neither
   `cartesianEdgeFunctor χCart (𝟙 Δ[1])` nor `cocartesianEdgeFunctor χCocart (𝟙 Δ[1])` is a
   categorical equivalence. -/
theorem asymmetricProjection_dualClassification_nonEquivalence :
    IsBicartesianFibration asymmetricProjection.{u} ∧
    (∃ (e_shriek : pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge asymmetricProjection.{u} (𝟙 Δ[1])).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge asymmetricProjection.{u} (𝟙 Δ[1])).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      ¬ SSet.categoricalEquivalences e_shriek ∧
      ¬ SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian asymmetricProjection.{u} χCart ∧
      ¬ SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian asymmetricProjection.{u} χCocart ∧
      ¬ SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) := by
  have hBi := isBicartesianFibration_asymmetricProjection.{u}
  obtain ⟨e_shriek, e_star, hl, hr, hadj⟩ := hBi.exists_adjoint_edge_transitions (𝟙 Δ[1])
  have hNotL : ¬ SSet.categoricalEquivalences e_shriek :=
    not_exists_categoricalEquivalence_asymmetricFibers.{u}.1 e_shriek
  have hNotR : ¬ SSet.categoricalEquivalences e_star :=
    not_exists_categoricalEquivalence_asymmetricFibers.{u}.2 e_star
  obtain ⟨⟨χCart, hCart⟩, ⟨χCocart, hCocart⟩⟩ := exists_dualClassifications hBi
  refine ⟨hBi, ⟨e_shriek, e_star, hl, hr, hadj, hNotL, hNotR⟩, ?_, ?_⟩
  · refine ⟨χCart, hCart, fun hEq ↦ hNotR ?_⟩
    exact (hCart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hr).2 hEq
  · refine ⟨χCocart, hCocart, fun hEq ↦ hNotL ?_⟩
    exact (hCocart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hl).2 hEq

/-! ### Section 5: Positive boundary contrast (`C ⊗ Δ¹ ⟶ Δ¹`) -/

/-- The trivial projection `C ⊗ Δ[1] ⟶ Δ[1]` for any simplicial set `C`. -/
abbrev trivialProjection (C : SSet.{u}) : C ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  snd C Δ[1]

/-- For any quasicategory `C`, the trivial projection `C ⊗ Δ[1] ⟶ Δ[1]` is a biCartesian
fibration. -/
theorem isBicartesianFibration_trivialProjection (C : SSet.{u}) [C.Quasicategory] :
    IsBicartesianFibration (trivialProjection C) := by
  let toPtC : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  let toPtI : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have pb : IsPullback (fst C (Δ[1] : SSet.{u})) (trivialProjection C) toPtC toPtI :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct C (Δ[1] : SSet.{u}))
      stdSimplex.isTerminalObj₀
  exact ⟨isCartesianFibration_of_isPullback pb (MarkedSSet.isCartesianFibration_toPoint C),
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback pb
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal toPtC
          stdSimplex.isTerminalObj₀))⟩

/-- Each strict fiber of `trivialProjection C : C ⊗ Δ[1] ⟶ Δ[1]` is canonically isomorphic to `C`. -/
@[expose] def trivialFiberIso (C : SSet.{u}) (i : Fin 2) :
    correspondenceFiber (trivialProjection C) i ≅ C := by
  let toPtC : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  have hComm : IntervalCorrespondence.intervalFace C i ≫ trivialProjection C =
      toPtC ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    simp only [IntervalCorrespondence.intervalFace, trivialProjection, lift_snd, SSet.comp_const]
  let cone := PullbackCone.mk (IntervalCorrespondence.intervalFace C i) toPtC hComm
  let pb : IsPullback (IntervalCorrespondence.intervalFace C i) toPtC
      (trivialProjection C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux' cone fun s ↦ by
      refine ⟨s.fst ≫ fst C Δ[1], ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      · apply CartesianMonoidalCategory.hom_ext
        · change (s.fst ≫ fst C Δ[1]) ≫ (IntervalCorrespondence.intervalFace C i ≫ fst C Δ[1]) =
            s.fst ≫ fst C Δ[1]
          simp only [IntervalCorrespondence.intervalFace, lift_fst, Category.comp_id]
        · change (s.fst ≫ fst C Δ[1]) ≫ (IntervalCorrespondence.intervalFace C i ≫ snd C Δ[1]) =
            s.fst ≫ snd C Δ[1]
          simp only [IntervalCorrespondence.intervalFace, lift_snd]
          rw [SSet.comp_const]
          exact (s.condition.trans (SSet.comp_const _ _)).symm
      · intro m hm₁ _
        have hm₁' : m ≫ IntervalCorrespondence.intervalFace C i = s.fst := hm₁
        calc m = m ≫ 𝟙 C := (Category.comp_id m).symm
          _ = m ≫ (IntervalCorrespondence.intervalFace C i ≫ fst C Δ[1]) := by
              simp only [IntervalCorrespondence.intervalFace, lift_fst]
          _ = (m ≫ IntervalCorrespondence.intervalFace C i) ≫ fst C Δ[1] := by rw [← Category.assoc]
          _ = s.fst ≫ fst C Δ[1] := by rw [hm₁'])
  exact pb.isoPullback.symm

set_option backward.isDefEq.respectTransparency false in
/-- **Positive boundary contrast for HTT Warning 3.3.2.4.**
For any quasicategory `C`, the trivial biCartesian fibration `C ⊗ Δ[1] ⟶ Δ[1]` admits both
literal classifying functors `χCart : (Δ[1])↑ ⟶ catInfinity.{u}.op` and
`χCocart : (Δ[1])↑ ⟶ catInfinity.{u}`, its coCartesian pushforward `e_!` and Cartesian pullback
`e^*` along `𝟙 Δ[1]` are mutually inverse isomorphisms (hence categorical equivalences with
`e_! ⊣ e^*`), and both classifying edge functors are categorical equivalences. -/
theorem trivialProjection_dualClassification_equivalence (C : SSet.{u}) [C.Quasicategory] :
    IsBicartesianFibration (trivialProjection C) ∧
    (∃ (e_shriek : pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge (trivialProjection C) (𝟙 Δ[1])).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge (trivialProjection C) (𝟙 Δ[1])).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      e_shriek ≫ e_star = 𝟙 _ ∧
      e_star ≫ e_shriek = 𝟙 _ ∧
      SSet.categoricalEquivalences e_shriek ∧
      SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian (trivialProjection C) χCart ∧
      SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian (trivialProjection C) χCocart ∧
      SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) := by
  have hBi := isBicartesianFibration_trivialProjection C
  let p := trivialProjection C
  let M := IntervalCorrespondence.ofEdge p (𝟙 (Δ[1] : SSet.{u}))
  let e_shriek : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
      pullback p (edgeEndpointPoint (𝟙 Δ[1]) 1) :=
    (trivialFiberIso C 0).hom ≫ (trivialFiberIso C 1).inv
  let e_star : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
      pullback p (edgeEndpointPoint (𝟙 Δ[1]) 0) :=
    (trivialFiberIso C 1).hom ≫ (trivialFiberIso C 0).inv
  have hLR : e_shriek ≫ e_star = 𝟙 _ := by
    dsimp only [e_shriek, e_star]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have hRL : e_star ≫ e_shriek = 𝟙 _ := by
    dsimp only [e_shriek, e_star]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  let pbIdSq : IsPullback (𝟙 (C ⊗ (Δ[1] : SSet.{u}))) p p (𝟙 (Δ[1] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  let pbId : C ⊗ (Δ[1] : SSet.{u}) ≅ pullback p (𝟙 (Δ[1] : SSet.{u})) := pbIdSq.isoPullback
  have hpbId_snd : pbId.hom ≫ pullback.snd p (𝟙 Δ[1]) = p := pbIdSq.isoPullback_hom_snd
  have hpbId_fst : pbId.hom ≫ pullback.fst p (𝟙 Δ[1]) = 𝟙 _ := pbIdSq.isoPullback_hom_fst
  have hFaceIncl (i : Fin 2) :
      (trivialFiberIso C i).inv ≫
          ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
            pullback.fst (pullback.snd p (𝟙 Δ[1])) _) =
        IntervalCorrespondence.intervalFace C i ≫ pbId.hom := by
    apply pullback.hom_ext
    · calc ((trivialFiberIso C i).inv ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
                pullback.fst (pullback.snd p (𝟙 Δ[1])) _)) ≫ pullback.fst p (𝟙 Δ[1])
          = (trivialFiberIso C i).inv ≫
              (((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
                pullback.fst (pullback.snd p (𝟙 Δ[1])) _) ≫ pullback.fst p (𝟙 Δ[1])) := by
            simp only [Category.assoc]
        _ = (trivialFiberIso C i).inv ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
            rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
              Iso.inv_hom_id_assoc]; rfl
        _ = IntervalCorrespondence.intervalFace C i := by
            unfold trivialFiberIso
            exact IsPullback.isoPullback_hom_fst _
        _ = (IntervalCorrespondence.intervalFace C i ≫ pbId.hom) ≫ pullback.fst p (𝟙 Δ[1]) := by
            rw [Category.assoc, hpbId_fst, Category.comp_id]
    · calc ((trivialFiberIso C i).inv ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
                pullback.fst (pullback.snd p (𝟙 Δ[1])) _)) ≫ pullback.snd p (𝟙 Δ[1])
          = (trivialFiberIso C i).inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
              (pullback.fst (pullback.snd p (𝟙 Δ[1])) _ ≫ pullback.snd p (𝟙 Δ[1])) := by
            simp only [Category.assoc]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
            rw [pullback.condition, ← Category.assoc, SSet.comp_const, SSet.comp_const]
        _ = (IntervalCorrespondence.intervalFace C i ≫ pbId.hom) ≫ pullback.snd p (𝟙 Δ[1]) := by
            rw [Category.assoc, hpbId_snd]
            simp only [p, trivialProjection, IntervalCorrespondence.intervalFace, lift_snd]
  let H_L : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 0) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback p (𝟙 (Δ[1] : SSet.{u})) :=
    ((trivialFiberIso C 0).hom ▷ (Δ[1] : SSet.{u})) ≫ pbId.hom
  let H_R : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 1) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback p (𝟙 (Δ[1] : SSet.{u})) :=
    ((trivialFiberIso C 1).hom ▷ (Δ[1] : SSet.{u})) ≫ pbId.hom
  let toPtC : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  let : InnerFibration toPtC := (MarkedSSet.isCartesianFibration_toPoint C).innerFibration
  have hCrossCart (c : C _⦋0⦌) :
      IsCartesianEdge (pullback.snd p (𝟙 Δ[1]))
        (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) := by
    have hPb : IsPullback pbId.inv (pullback.snd p (𝟙 Δ[1])) p (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hpbId_snd]⟩
    have hEq : (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) ≫ pbId.inv =
        IntervalCorrespondence.intervalEdge c := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply isCartesianEdge_of_isPullback hPb _
    rw [hEq]
    let toPtI : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
    have pbProd : IsPullback (fst C (Δ[1] : SSet.{u})) p toPtC toPtI :=
      IsPullback.of_is_product' (tensorProductIsBinaryProduct C (Δ[1] : SSet.{u}))
        stdSimplex.isTerminalObj₀
    apply isCartesianEdge_of_isPullback pbProd _
    rw [IntervalCorrespondence.intervalEdge, lift_fst]
    exact isPCartesianEdge_const toPtC c
  have hCrossCocart (c : C _⦋0⦌) :
      IsCocartesianEdge (pullback.snd p (𝟙 Δ[1]))
        (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) := by
    have hPb : IsPullback pbId.inv (pullback.snd p (𝟙 Δ[1])) p (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hpbId_snd]⟩
    have hEq : (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) ≫ pbId.inv =
        IntervalCorrespondence.intervalEdge c := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply isCocartesianEdge_of_isPullback hPb _
    rw [hEq]
    let toPtI : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
    have pbProd : IsPullback (fst C (Δ[1] : SSet.{u})) p toPtC toPtI :=
      IsPullback.of_is_product' (tensorProductIsBinaryProduct C (Δ[1] : SSet.{u}))
        stdSimplex.isTerminalObj₀
    apply isCocartesianEdge_of_isPullback pbProd _
    rw [IntervalCorrespondence.intervalEdge, lift_fst]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const toPtC c)
  have hFaceWhisker {A : SSet.{u}} (u : A ⟶ C) (i : Fin 2) :
      IntervalCorrespondence.intervalFace A i ≫ (u ▷ (Δ[1] : SSet.{u})) =
        u ≫ IntervalCorrespondence.intervalFace C i := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalFace, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, lift_fst, Category.id_comp, Category.comp_id]
    · simp only [IntervalCorrespondence.intervalFace, Category.assoc, whiskerRight_snd,
        lift_snd, SSet.comp_const]
  have hEdgeWhisker {A : SSet.{u}} (u : A ⟶ C) (x : A _⦋0⦌) :
      IntervalCorrespondence.intervalEdge x ≫ (u ▷ (Δ[1] : SSet.{u})) =
        IntervalCorrespondence.intervalEdge (u.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, lift_fst, SSet.const_comp]
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_snd, lift_snd]
  have hl : M.IsAssociatedLeft e_shriek := by
    refine ⟨⟨H_L, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · dsimp only [H_L, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, hpbId_snd]
      exact whiskerRight_snd (trivialFiberIso C 0).hom Δ[1]
    · calc IntervalCorrespondence.intervalFace _ 0 ≫ H_L
          = (trivialFiberIso C 0).hom ≫ (IntervalCorrespondence.intervalFace C 0 ≫ pbId.hom) := by
              dsimp only [H_L]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = (trivialFiberIso C 0).hom ≫ (trivialFiberIso C 0).inv ≫ M.sourceInclusion := by
              rw [← hFaceIncl 0]; rfl
        _ = M.sourceInclusion := Iso.hom_inv_id_assoc _ _
    · calc IntervalCorrespondence.intervalFace _ 1 ≫ H_L
          = (trivialFiberIso C 0).hom ≫ (IntervalCorrespondence.intervalFace C 1 ≫ pbId.hom) := by
              dsimp only [H_L]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = e_shriek ≫ M.targetInclusion := by
              rw [← hFaceIncl 1]; rfl
    · dsimp only [H_L, M, IntervalCorrespondence.ofEdge]
      rw [← Category.assoc, hEdgeWhisker]
      exact hCrossCocart _
  have hr : M.IsAssociatedRight e_star := by
    refine ⟨⟨H_R, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · dsimp only [H_R, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, hpbId_snd]
      exact whiskerRight_snd (trivialFiberIso C 1).hom Δ[1]
    · calc IntervalCorrespondence.intervalFace _ 0 ≫ H_R
          = (trivialFiberIso C 1).hom ≫ (IntervalCorrespondence.intervalFace C 0 ≫ pbId.hom) := by
              dsimp only [H_R]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = e_star ≫ M.sourceInclusion := by
              rw [← hFaceIncl 0]; rfl
    · calc IntervalCorrespondence.intervalFace _ 1 ≫ H_R
          = (trivialFiberIso C 1).hom ≫ (IntervalCorrespondence.intervalFace C 1 ≫ pbId.hom) := by
              dsimp only [H_R]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = (trivialFiberIso C 1).hom ≫ (trivialFiberIso C 1).inv ≫ M.targetInclusion := by
              rw [← hFaceIncl 1]; rfl
        _ = M.targetInclusion := Iso.hom_inv_id_assoc _ _
    · dsimp only [H_R, M, IntervalCorrespondence.ofEdge]
      rw [← Category.assoc, hEdgeWhisker]
      exact hCrossCart _
  have hCatL : SSet.categoricalEquivalences e_shriek :=
    SSet.categoricalEquivalences.of_isIso _
  have hCatR : SSet.categoricalEquivalences e_star :=
    SSet.categoricalEquivalences.of_isIso _
  obtain ⟨⟨χCart, hCart⟩, ⟨χCocart, hCocart⟩⟩ := exists_dualClassifications hBi
  refine ⟨hBi, ⟨e_shriek, e_star, hl, hr, hBi.isQuasicategoryLeftAdjoint_of_associated (𝟙 Δ[1]) hl hr,
    hLR, hRL, hCatL, hCatR⟩, ?_, ?_⟩
  · exact ⟨χCart, hCart, (hCart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hr).1 hCatR⟩
  · exact ⟨χCocart, hCocart, (hCocart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hl).1 hCatL⟩

end

end HigherToposTheory.BicartesianDualClassification
