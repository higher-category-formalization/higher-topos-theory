module

public import HigherToposTheory.Chapter3.CatInfinityOppositeInvolution
public import HigherToposTheory.Chapter3.PrescribedVertexHomotopies
public import HigherToposTheory.Chapter3.UnmarkedCartesianEquivalence
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.RightAdjoint
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.AdjunctionUniverseLift
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LargeUniverseToposSheaves
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ToposFilteredColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalLocalizationHoms
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# The Anti-Equivalence `LTop ≃ RTopᵒᵖ` (HTT Corollary 6.3.1.8)

Formalization of [HTT Corollary 6.3.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
(April 9, 2017, printed pp. 601–602, PDF pp. 619–620):

* For every simplicial set `S : SSet.{u + 2}`, there is a canonical natural bijection
  `[S, LTop.{u}] ≃ [Sᵒᵖ, rTop.{u}]`, mediated by equivalence classes of essentially
  `(u + 1)`-small topos fibrations over `S`.
* In particular, `LTop.{u}` and `(ProperGeometricMorphisms.rTop.{u}).op` are canonically
  equivalent as ∞-categories (`lTopToRTopOp` and `rTopOpToLTop`, with inverse-up-to-homotopy
  witnesses and canonical isomorphism in the homotopy category of ∞-categories).
* Explicitly, `lTopToRTopOp` strictly preserves every underlying ∞-topos vertex and passes to
  adjoints on morphisms: every edge `e : Δ[1] ⟶ LTop.{u}` is sent to its right adjoint geometric
  morphism in `rTop.{u}`, and for every `φ : GeometricMorphism.{u, u + 1} X Y`, `lTopToRTopOp`
  sends the `LTop`-edge of `φ.inverseImage` to an edge homotopic to the opposite of the
  `rTop`-edge of `φ.pushforward` (and `rTopOpToLTop` performs the inverse passage).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Self-duality of `coherentIso` and equivalence of topos fibrations -/

section SelfDuality

private def coherentIsoOpHom : coherentIso.{u}.op ⟶ coherentIso.{u} :=
  (coherentIso.homEquivVertices coherentIso.{u}.op).symm fun v ↦ (opObjEquiv v).obj 0

private theorem coherentIsoOpHom_app_zero (v : coherentIso.{u}.op _⦋0⦌) :
    coherentIsoOpHom.app (op ⦋0⦌) v = opObjEquiv v := by
  apply ComposableArrows.ext₀
  exact congrFun ((coherentIso.homEquivVertices coherentIso.{u}.op).apply_symm_apply
    (fun w ↦ (opObjEquiv w).obj 0)) v

/-- The walking coherent isomorphism `coherentIso.{u}` is self-opposite, fixing both vertices
`x₀` and `x₁`. -/
def coherentIsoOpIso : coherentIso.{u}.op ≅ coherentIso.{u} where
  hom := coherentIsoOpHom.{u}
  inv := opFunctorCompOpFunctorIso.inv.app coherentIso.{u} ≫ opFunctor.map coherentIsoOpHom.{u}
  hom_inv_id := by
    let e := opFunctorCompOpFunctorIso.{u}.app coherentIso.{u}
    have hcomp : opFunctor.map (coherentIsoOpHom.{u} ≫ e.inv ≫ opFunctor.map coherentIsoOpHom.{u}) ≫
        e.hom = opFunctor.map (𝟙 coherentIso.{u}.op) ≫ e.hom := by
      apply (coherentIso.homEquivVertices coherentIso.{u}.op.op).injective
      funext v
      change (opObjEquiv (opObjEquiv.symm (coherentIsoOpHom.{u}.app (op ⦋0⦌)
        (opObjEquiv.symm (coherentIsoOpHom.{u}.app (op ⦋0⦌) (opObjEquiv v)))))).obj 0 =
        (opObjEquiv (opObjEquiv v)).obj 0
      rw [Equiv.apply_symm_apply, coherentIsoOpHom_app_zero, Equiv.apply_symm_apply,
        coherentIsoOpHom_app_zero]
    exact opEquivalence.fullyFaithfulFunctor.map_injective ((cancel_mono e.hom).1 hcomp)
  inv_hom_id := by
    apply (coherentIso.homEquivVertices coherentIso.{u}).injective
    funext v
    change (coherentIsoOpHom.{u}.app (op ⦋0⦌)
      (opObjEquiv.symm (coherentIsoOpHom.{u}.app (op ⦋0⦌) (opObjEquiv.symm v)))).obj 0 = v.obj 0
    rw [coherentIsoOpHom_app_zero, Equiv.apply_symm_apply, coherentIsoOpHom_app_zero,
      Equiv.apply_symm_apply]

private theorem coherentIsoOpIso_inv_const_map {X : SSet.{u}} (x : coherentIso.{u} _⦋0⦌) :
    (SSet.const x : X.op ⟶ coherentIso.{u}) ≫ coherentIsoOpIso.{u}.inv =
      opFunctor.map (SSet.const x : X ⟶ coherentIso.{u}) := by
  apply (cancel_mono coherentIsoOpIso.{u}.hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (coherentIso.homEquivVertices X.op).injective
  funext w
  change x.obj 0 = (coherentIsoOpHom.{u}.app (op ⦋0⦌) (opObjEquiv.symm x)).obj 0
  rw [coherentIsoOpHom_app_zero, Equiv.apply_symm_apply]

private theorem opFunctor_map_const_coherentIso {X : SSet.{u}} (x : coherentIso.{u} _⦋0⦌) :
    lift (𝟙 X.op) (SSet.const x) ≫ (𝟙 X.op ⊗ₘ coherentIsoOpIso.{u}.inv) ≫
        Functor.LaxMonoidal.μ opFunctor X coherentIso.{u} =
      opFunctor.map (lift (𝟙 X) (SSet.const x)) := by
  have hfst : Functor.LaxMonoidal.μ opFunctor X coherentIso.{u} ≫
      opFunctor.map (fst X coherentIso.{u}) = fst X.op coherentIso.{u}.op :=
    Functor.Monoidal.μ_fst opFunctor X coherentIso.{u}
  have hsnd : Functor.LaxMonoidal.μ opFunctor X coherentIso.{u} ≫
      opFunctor.map (snd X coherentIso.{u}) = snd X.op coherentIso.{u}.op :=
    Functor.Monoidal.μ_snd opFunctor X coherentIso.{u}
  have hOpProd := isLimitOfPreserves opFunctor (tensorProductIsBinaryProduct X coherentIso.{u})
  refine hOpProd.hom_ext fun j ↦ ?_
  rcases j with ⟨_ | _⟩
  · change _ ≫ opFunctor.map (fst X coherentIso.{u}) = _ ≫ opFunctor.map (fst X coherentIso.{u})
    rw [Category.assoc, Category.assoc, hfst, tensorHom_fst, lift_fst_assoc, Category.comp_id,
      ← opFunctor.map_comp, lift_fst, opFunctor.map_id]
  · change _ ≫ opFunctor.map (snd X coherentIso.{u}) = _ ≫ opFunctor.map (snd X coherentIso.{u})
    rw [Category.assoc, Category.assoc, hsnd, tensorHom_snd, lift_snd_assoc,
      ← opFunctor.map_comp, lift_snd]
    exact coherentIsoOpIso_inv_const_map x

/-- If `p : X ⟶ S` and `q : Y ⟶ S` are both Cartesian and coCartesian fibrations, then
`p` and `q` are equivalent as Cartesian fibrations over `S` if and only if their opposites
`pᵒᵖ` and `qᵒᵖ` are equivalent as Cartesian fibrations over `Sᵒᵖ`. -/
theorem cartesianFibrationsEquivalent_op_iff {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hpC : IsCartesianFibration p) (hpCo : IsCocartesianFibration p)
    (hqC : IsCartesianFibration q) (hqCo : IsCocartesianFibration q) :
    CartesianFibrationsEquivalent p q ↔
      CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) := by
  have forward {A B T : SSet.{u}} {a : A ⟶ T} {b : B ⟶ T}
      (haC : IsCartesianFibration a) (haCo : IsCocartesianFibration a)
      (hbC : IsCartesianFibration b) (hbCo : IsCocartesianFibration b)
      (h : CartesianFibrationsEquivalent a b) :
      CartesianFibrationsEquivalent (opFunctor.map a) (opFunctor.map b) := by
    obtain ⟨f, hf, hfe, hfc⟩ := h
    let fOver : Over.mk a ⟶ Over.mk b := Over.homMk f hf
    have h13 := (cartesianFibrationEquivalence_tfae haC hbC f hf hfe).out 1 3
    have hCartEq : MarkedSSet.IsCartesianEquivalence
        ((MarkedSSet.naturalOverHomEquiv haC hbC).symm ⟨fOver, hfe⟩) :=
      h13.1 hfc
    have hU13 := (MarkedSSet.unmarkedCartesianEquivalence_tfae haC hbC f hf).out 1 3
    obtain ⟨r, hL, hR⟩ := hU13.1 ⟨_, rfl, hCartEq⟩
    rw [show (𝟙 ((MarkedSSet.flatOver T).obj (Over.mk a))) =
      (MarkedSSet.flatOver T).map (𝟙 (Over.mk a)) from ((MarkedSSet.flatOver T).map_id _).symm] at hL
    rw [show (𝟙 ((MarkedSSet.flatOver T).obj (Over.mk b))) =
      (MarkedSSet.flatOver T).map (𝟙 (Over.mk b)) from ((MarkedSSet.flatOver T).map_id _).symm] at hR
    obtain ⟨HA, hHA, hA₀, hA₁⟩ :=
      (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder (fOver ≫ r) (𝟙 _)).1 hL
    obtain ⟨HB, hHB, hB₀, hB₁⟩ :=
      (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder (r ≫ fOver) (𝟙 _)).1 hR
    let fOp : A.op ⟶ B.op := opFunctor.map f
    have hfOp : fOp ≫ opFunctor.map b = opFunctor.map a := by
      rw [← Functor.map_comp, hf]
    let rOp : Over.mk (opFunctor.map b) ⟶ Over.mk (opFunctor.map a) :=
      Over.homMk (opFunctor.map r.left) (by
        have hrw : r.left ≫ a = b := Over.w r
        change opFunctor.map r.left ≫ opFunctor.map a = opFunctor.map b
        rw [← Functor.map_comp, hrw])
    let HAop : A.op ⊗ coherentIso.{u} ⟶ A.op :=
      (𝟙 A.op ⊗ₘ coherentIsoOpIso.{u}.inv) ≫ Functor.LaxMonoidal.μ opFunctor A coherentIso.{u} ≫
        opFunctor.map HA
    let HBop : B.op ⊗ coherentIso.{u} ⟶ B.op :=
      (𝟙 B.op ⊗ₘ coherentIsoOpIso.{u}.inv) ≫ Functor.LaxMonoidal.μ opFunctor B coherentIso.{u} ≫
        opFunctor.map HB
    have hHA' : HA ≫ a = fst A coherentIso.{u} ≫ a := hHA
    have hHB' : HB ≫ b = fst B coherentIso.{u} ≫ b := hHB
    have hA₀' : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ HA = f ≫ r.left := hA₀
    have hA₁' : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ HA = 𝟙 A := hA₁
    have hB₀' : lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ HB = r.left ≫ f := hB₀
    have hB₁' : lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ HB = 𝟙 B := hB₁
    have hHAop : HAop ≫ opFunctor.map a = fst A.op coherentIso.{u} ≫ opFunctor.map a := by
      dsimp only [HAop]
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, hHA', Functor.map_comp,
        ← Category.assoc (Functor.LaxMonoidal.μ _ _ _), Functor.Monoidal.μ_fst,
        ← Category.assoc, tensorHom_fst, Category.comp_id]
    have hHBop : HBop ≫ opFunctor.map b = fst B.op coherentIso.{u} ≫ opFunctor.map b := by
      dsimp only [HBop]
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, hHB', Functor.map_comp,
        ← Category.assoc (Functor.LaxMonoidal.μ _ _ _), Functor.Monoidal.μ_fst,
        ← Category.assoc, tensorHom_fst, Category.comp_id]
    have hAop₀ : lift (𝟙 A.op) (SSet.const coherentIso.x₀) ≫ HAop = fOp ≫ rOp.left := by
      dsimp only [HAop, fOp, rOp]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
        opFunctor_map_const_coherentIso, ← Functor.map_comp, hA₀', Functor.map_comp]
      rfl
    have hAop₁ : lift (𝟙 A.op) (SSet.const coherentIso.x₁) ≫ HAop = 𝟙 A.op := by
      dsimp only [HAop]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
        opFunctor_map_const_coherentIso, ← Functor.map_comp, hA₁']
      exact CategoryTheory.Functor.map_id opFunctor A
    have hBop₀ : lift (𝟙 B.op) (SSet.const coherentIso.x₀) ≫ HBop = rOp.left ≫ fOp := by
      dsimp only [HBop, fOp, rOp]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
        opFunctor_map_const_coherentIso, ← Functor.map_comp, hB₀', Functor.map_comp]
      rfl
    have hBop₁ : lift (𝟙 B.op) (SSet.const coherentIso.x₁) ≫ HBop = 𝟙 B.op := by
      dsimp only [HBop]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
        opFunctor_map_const_coherentIso, ← Functor.map_comp, hB₁']
      exact CategoryTheory.Functor.map_id opFunctor B
    have hOpL : MarkedSSet.StronglyHomotopic
        ((MarkedSSet.flatOver T.op).map ((Over.homMk (V := Over.mk (opFunctor.map b)) fOp hfOp) ≫ rOp))
        (𝟙 _) := by
      rw [show (𝟙 ((MarkedSSet.flatOver T.op).obj (Over.mk (opFunctor.map a)))) =
        (MarkedSSet.flatOver T.op).map (𝟙 (Over.mk (opFunctor.map a))) from
          ((MarkedSSet.flatOver T.op).map_id _).symm]
      exact (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder _ _).2
        ⟨HAop, hHAop, hAop₀, hAop₁⟩
    have hOpR : MarkedSSet.StronglyHomotopic
        ((MarkedSSet.flatOver T.op).map (rOp ≫ (Over.homMk (V := Over.mk (opFunctor.map b)) fOp hfOp)))
        (𝟙 _) := by
      rw [show (𝟙 ((MarkedSSet.flatOver T.op).obj (Over.mk (opFunctor.map b)))) =
        (MarkedSSet.flatOver T.op).map (𝟙 (Over.mk (opFunctor.map b))) from
          ((MarkedSSet.flatOver T.op).map_id _).symm]
      exact (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder _ _).2
        ⟨HBop, hHBop, hBop₀, hBop₁⟩
    have hU34 := (MarkedSSet.unmarkedCartesianEquivalence_tfae haCo hbCo fOp hfOp).out 3 4
    obtain ⟨hPres, hFib⟩ := hU34.1 ⟨rOp, hOpL, hOpR⟩
    have h21 := (cartesianFibrationEquivalence_tfae haCo hbCo fOp hfOp hPres).out 2 1
    exact ⟨fOp, hfOp, hPres, h21.1 hFib⟩
  refine ⟨forward hpC hpCo hqC hqCo, fun h ↦ ?_⟩
  have hOpOp : ∀ {A : SSet.{u}} (a : A ⟶ S), IsCartesianFibration a →
      IsCocartesianFibration (opFunctor.map a) := fun {A} a ha ↦ by
    change IsCartesianFibration (opFunctor.map (opFunctor.map a))
    have hnat : opFunctor.map (opFunctor.map a) ≫ opFunctorCompOpFunctorIso.hom.app S =
        opFunctorCompOpFunctorIso.hom.app A ≫ a := opFunctorCompOpFunctorIso.hom.naturality a
    have h1 := isCartesianFibration_comp
      (isCartesianFibration_comp (isCartesianFibration_of_isIso (opFunctorCompOpFunctorIso.hom.app A)) ha)
      (isCartesianFibration_of_isIso (opFunctorCompOpFunctorIso.inv.app S))
    have h2 : opFunctorCompOpFunctorIso.hom.app A ≫ a ≫ opFunctorCompOpFunctorIso.inv.app S =
        opFunctor.map (opFunctor.map a) := by
      rw [← Category.assoc, ← hnat, Category.assoc]
      exact (congrArg (opFunctor.map (opFunctor.map a) ≫ ·)
        (opFunctorCompOpFunctorIso.app S).hom_inv_id).trans (Category.comp_id _)
    simpa only [Category.assoc, h2] using h1
  have h2 := forward hpCo (hOpOp p hpC) hqCo (hOpOp q hqC) h
  obtain ⟨f, hf, hfe, hfc⟩ := h2
  let eX := opFunctorCompOpFunctorIso.app X
  let eY := opFunctorCompOpFunctorIso.app Y
  let eS := opFunctorCompOpFunctorIso.app S
  let f' : X ⟶ Y := eX.inv ≫ f ≫ eY.hom
  have hnatQ : opFunctor.map (opFunctor.map q) ≫ eS.hom = eY.hom ≫ q :=
    opFunctorCompOpFunctorIso.hom.naturality q
  have hnatP : opFunctor.map (opFunctor.map p) ≫ eS.hom = eX.hom ≫ p :=
    opFunctorCompOpFunctorIso.hom.naturality p
  have hf' : f' ≫ q = p := by
    dsimp only [f']
    rw [Category.assoc, Category.assoc, ← hnatQ, ← Category.assoc f, hf, hnatP]
    exact Iso.inv_hom_id_app_assoc opFunctorCompOpFunctorIso X p
  refine ⟨f', hf', fun a ha ↦ ?_, ?_⟩
  · have hnatPinv : p ≫ eS.inv = eX.inv ≫ opFunctor.map (opFunctor.map p) :=
      opFunctorCompOpFunctorIso.inv.naturality p
    have hpb : IsPullback eX.hom (opFunctor.map (opFunctor.map p)) p eS.hom :=
      IsPullback.of_horiz_isIso ⟨hnatP.symm⟩
    have ha1 : IsCartesianEdge (opFunctor.map (opFunctor.map p)) (a ≫ eX.inv) := by
      apply isCartesianEdge_of_isPullback hpb
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using ha
    have ha2 : IsCartesianEdge (opFunctor.map (opFunctor.map q)) (a ≫ eX.inv ≫ f) := by
      rw [← Category.assoc]
      exact hfe _ ha1
    have hpb2 : IsPullback eY.inv q (opFunctor.map (opFunctor.map q)) eS.inv :=
      IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.inv.naturality q).symm⟩
    have hq2 : IsCartesianEdge q ((a ≫ eX.inv ≫ f) ≫ eY.hom) := by
      apply isCartesianEdge_of_isPullback hpb2
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using ha2
    simpa only [f', Category.assoc] using hq2
  · exact .of_categoricalEquivalences _
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eX.inv)
        (categoricalEquivalences.comp_mem _ _ hfc.categoricalEquivalences
          (categoricalEquivalences.of_isIso eY.hom)))

end SelfDuality

/-! ### Section 2: Universe lift and equivalence invariance of `IsInfinityTopos` -/

section ToposInvariance

/-- `IsInfinityTopos` is invariant under categorical equivalences between quasicategories. -/
theorem isInfinityTopos_iff_of_categoricalEquivalences {C D : SSet.{max (u + 1) v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e) :
    IsInfinityTopos.{u, v} C ↔ IsInfinityTopos.{u, v} D := by
  obtain ⟨e', he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have he' : categoricalEquivalences e' :=
    (categoricalEquivalences_iff_exists_inverse e').2 ⟨e, he2, he1⟩
  exact ⟨fun hC ↦ hC.of_categoricalEquivalences_target he',
    fun hD ↦ hD.of_categoricalEquivalences_target he⟩

/-- Equivalence invariance of `IsLeftExact` between quasicategories. -/
theorem AreEquivalentFunctors.isLeftExact_iff {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    IsLeftExact f ↔ IsLeftExact f' := by
  have forward {C D C' D' : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
      [C'.Quasicategory] [D'.Quasicategory] {g : C ⟶ D} {g' : C' ⟶ D'}
      (hg : AreEquivalentFunctors g g') (hlex : IsLeftExact g) : IsLeftExact g' := by
    obtain ⟨a, b, ha, hb, hab⟩ := hg
    obtain ⟨a', ha1, ha2⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
    have ha' : categoricalEquivalences a' :=
      (categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha2, ha1⟩
    have ha2' : AreHomotopic (a' ≫ a) (𝟙 C') := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha2
    have hcomp : AreHomotopic (a' ≫ g ≫ b) g' := by
      refine (hab.comp_left a').trans ?_
      simpa only [Category.assoc, Category.id_comp] using ha2'.comp_right g'
    have hlex_cat {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
        {k : X ⟶ Y} (hk : categoricalEquivalences k) : IsLeftExact k := by
      let : X.op.Quasicategory := quasicategory_op
      let : Y.op.Quasicategory := quasicategory_op
      change IsKappaLeftExact k Cardinal.aleph0.{v}
      rw [isKappaLeftExact_iff_op]
      exact isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff k).2 hk)
    have hlex' : IsLeftExact (a' ≫ g ≫ b) :=
      (hlex_cat ha').comp (hlex.comp (hlex_cat hb))
    let : C'.op.Quasicategory := quasicategory_op
    let : D'.op.Quasicategory := quasicategory_op
    change IsKappaLeftExact g' Cardinal.aleph0.{v}
    rw [isKappaLeftExact_iff_op]
    exact ((isKappaLeftExact_iff_op _ _).1 hlex').of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hcomp.op)
  exact ⟨forward h, forward h.symm⟩

/-- Equivalence invariance of admitting a left-exact left adjoint. -/
theorem AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    (∃ L : B ⟶ A, IsQuasicategoryLeftAdjoint L f ∧ IsLeftExact L) ↔
      (∃ L' : B' ⟶ A', IsQuasicategoryLeftAdjoint L' f' ∧ IsLeftExact L') := by
  have forward {C D C' D' : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
      [C'.Quasicategory] [D'.Quasicategory] {g : C ⟶ D} {g' : C' ⟶ D'}
      (hg : AreEquivalentFunctors g g')
      (hL : ∃ L : D ⟶ C, IsQuasicategoryLeftAdjoint L g ∧ IsLeftExact L) :
      ∃ L' : D' ⟶ C', IsQuasicategoryLeftAdjoint L' g' ∧ IsLeftExact L' := by
    obtain ⟨L, hAdj, hLex⟩ := hL
    obtain ⟨a, b, ha, hb, hab⟩ := hg
    obtain ⟨a', ha1, ha2⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
    obtain ⟨b', hb1, hb2⟩ := (categoricalEquivalences_iff_exists_inverse b).1 hb
    have ha' : categoricalEquivalences a' :=
      (categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha2, ha1⟩
    have hb' : categoricalEquivalences b' :=
      (categoricalEquivalences_iff_exists_inverse b').2 ⟨b, hb2, hb1⟩
    have hAdjA : IsQuasicategoryLeftAdjoint a a' :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha1)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha2)
    have hAdjB : IsQuasicategoryLeftAdjoint b' b :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb2)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb1)
    have hAdjComp : IsQuasicategoryLeftAdjoint (b' ≫ L ≫ a) (a' ≫ g ≫ b) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjB
        (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj hAdjA)
    have ha2' : AreHomotopic (a' ≫ a) (𝟙 C') :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha2
    have hcomp : AreHomotopic (a' ≫ g ≫ b) g' := by
      refine (hab.comp_left a').trans ?_
      simpa only [Category.assoc, Category.id_comp] using ha2'.comp_right g'
    obtain ⟨M, hML, hMR⟩ := hAdjComp
    have hAdj' : IsQuasicategoryLeftAdjoint (b' ≫ L ≫ a) g' :=
      ⟨M, hML, (M.toIntervalCorrespondence.isAssociatedRight_iff_areHomotopic M.cartesian hMR).2
        hcomp.symm⟩
    have hlex_cat {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
        {k : X ⟶ Y} (hk : categoricalEquivalences k) : IsLeftExact k := by
      let : X.op.Quasicategory := quasicategory_op
      let : Y.op.Quasicategory := quasicategory_op
      change IsKappaLeftExact k Cardinal.aleph0.{v}
      rw [isKappaLeftExact_iff_op]
      exact isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff k).2 hk)
    exact ⟨b' ≫ L ≫ a, hAdj', (hlex_cat hb').comp (hLex.comp (hlex_cat ha))⟩
  exact ⟨forward h, forward h.symm⟩

/-- `SSet.uliftFunctor.{v + 1, v}` preserves and reflects admitting a left-exact left adjoint. -/
theorem exists_leftExact_leftAdjoint_ulift_iff {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (G : C ⟶ D) :
    (∃ F : (SSet.uliftFunctor.{v + 1, v}).obj D ⟶ (SSet.uliftFunctor.{v + 1, v}).obj C,
      IsQuasicategoryLeftAdjoint F ((SSet.uliftFunctor.{v + 1, v}).map G) ∧ IsLeftExact F) ↔
    (∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G ∧ IsLeftExact F) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  constructor
  · rintro ⟨F, hAdj, hLex⟩
    obtain ⟨F₀, rfl⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective F
    exact ⟨F₀, isQuasicategoryLeftAdjoint_of_uliftFunctor_map hAdj,
      (isLeftExact_ulift_iff F₀).1 hLex⟩
  · rintro ⟨F₀, hAdj, hLex⟩
    exact ⟨L.map F₀, LargeUniverseToposSheaves.isQuasicategoryLeftAdjoint_uliftFunctor_map hAdj,
      (isLeftExact_ulift_iff F₀).2 hLex⟩

private theorem isKappaContinuousOfSize_of_iso {A B A' B' : SSet.{v}}
    (eA : A ≅ A') (eB : B ≅ B') {F : A ⟶ B} {F' : A' ⟶ B'}
    (hsq : eA.hom ≫ F' = F ≫ eB.hom) {κ : Cardinal.{u}}
    (hF : IsKappaContinuousOfSize F κ) : IsKappaContinuousOfSize F' κ := by
  let : A.Quasicategory := hF.sourceQuasicategory
  let : B.Quasicategory := hF.targetQuasicategory
  let : A'.Quasicategory := quasicategory_of_iso eA.symm
  let : B'.Quasicategory := quasicategory_of_iso eB.symm
  refine ⟨inferInstance, inferInstance, hF.isRegular, ?_, ?_⟩
  · intro K _ hK d
    obtain ⟨c, hcd, hc⟩ := hF.exists_colimit hK (d ≫ eA.inv)
    refine ⟨c ≫ eA.hom, ?_, ?_⟩
    · rw [← Category.assoc, hcd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eA.hom) c).2 hc
  · intro K _ hK c hc
    have hc' : IsColimitDiagram (c ≫ eA.inv) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eA.inv) c).2 hc
    have hFc : IsColimitDiagram ((c ≫ eA.inv) ≫ F) := hF.preserves_colimit hK _ hc'
    have hEq : c ≫ F' = ((c ≫ eA.inv) ≫ F) ≫ eB.hom := by
      rw [Category.assoc, Category.assoc, ← hsq, Iso.inv_hom_id_assoc]
    rw [hEq]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eB.hom) ((c ≫ eA.inv) ≫ F)).2 hFc

private theorem isKappaContinuousOfSize_ulift_iff {C D : SSet.{u + 1}}
    (F : C ⟶ D) (κ : Cardinal.{u}) :
    IsKappaContinuousOfSize ((SSet.uliftFunctor.{u + 2, u + 1}).map F) κ ↔
      IsKappaContinuousOfSize F κ := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have hFiltIff (K : SSet.{u + 1}) :
      IsKappaFiltered (U.obj K) κ ↔ IsKappaFiltered K κ := by
    rw [isKappaFiltered_iff_shared, isKappaFiltered_iff_shared]
    exact LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{u + 1, u + 2} K κ
  constructor
  · intro hU
    let : (U.obj C).Quasicategory := hU.sourceQuasicategory
    let : (U.obj D).Quasicategory := hU.targetQuasicategory
    let : C.Quasicategory := (quasicategory_ulift_iff C).1 inferInstance
    let : D.Quasicategory := (quasicategory_ulift_iff D).1 inferInstance
    refine ⟨inferInstance, inferInstance, hU.isRegular, ?_, ?_⟩
    · intro K hKsmall hK d
      have hKU : IsKappaFiltered (U.obj K) κ := (hFiltIff K).2 hK
      have hKUsmall : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift K
      obtain ⟨c, hcd, hc⟩ := hU.exists_colimit hKU (U.map d)
      let c₀ := IndAmbient.descendCone.{u + 1, u + 2} c
      refine ⟨c₀, ?_, (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} c₀).1 ?_⟩
      · apply fullyFaithfulSSetULift.{u + 1, u + 2}.map_injective
        rw [← IndAmbient.liftCone_diagram.{u + 1, u + 2} c₀, IndAmbient.liftCone_descendCone]
        exact hcd
      · rwa [IndAmbient.liftCone_descendCone.{u + 1, u + 2} c]
    · intro K hKsmall hK c hc
      have hKU : IsKappaFiltered (U.obj K) κ := (hFiltIff K).2 hK
      have hKUsmall : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift K
      have hcU : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c) :=
        (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} c).2 hc
      have hFcU : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c ≫ U.map F) :=
        hU.preserves_colimit hKU _ hcU
      have hEq : IndAmbient.liftCone.{u + 1, u + 2} (c ≫ F) =
          IndAmbient.liftCone.{u + 1, u + 2} c ≫ U.map F := by
        unfold IndAmbient.liftCone
        rw [U.map_comp, Category.assoc]
      exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} (c ≫ F)).1 (hEq ▸ hFcU)
  · intro hF
    let : C.Quasicategory := hF.sourceQuasicategory
    let : D.Quasicategory := hF.targetQuasicategory
    let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
    refine ⟨inferInstance, inferInstance, hF.isRegular, ?_, ?_⟩
    · intro K hKsmall hK d
      have hKsmall' : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
        let : Small.{u} (K.obj n) := hKsmall n
        exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
      let K₀ : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
      let eK : U.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
      have hK₀small : FunctorToTypes.Small.{u} K₀ := fun n ↦
        small_of_injective (((eK.app n).toEquiv.injective).comp ULift.up_injective)
      have hK₀ : IsKappaFiltered K₀ κ :=
        (hFiltIff K₀).1 ((isKappaFiltered_iff_of_iso eK κ).2 hK)
      obtain ⟨d₀, hd₀⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective (eK.hom ≫ d)
      obtain ⟨c₀, hc₀d, hc₀⟩ := hF.exists_colimit hK₀ d₀
      let c : simplicialRightCone K ⟶ U.obj C :=
        simplicialRightConeFunctor.map eK.inv ≫ IndAmbient.liftCone.{u + 1, u + 2} c₀
      refine ⟨c, ?_, ?_⟩
      · dsimp only [c]
        have hnat : simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map eK.inv =
            eK.inv ≫ simplicialRightConeDiagram.app (U.obj K₀) :=
          (simplicialRightConeDiagram.naturality eK.inv).symm
        rw [← Category.assoc, hnat, Category.assoc, IndAmbient.liftCone_diagram.{u + 1, u + 2} c₀,
          hc₀d, hd₀, Iso.inv_hom_id_assoc]
      · exact (isColimitDiagram_iff_of_iso eK.symm _).1
          ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} c₀).2 hc₀)
    · intro K hKsmall hK c hc
      have hKsmall' : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
        let : Small.{u} (K.obj n) := hKsmall n
        exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
      let K₀ : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
      let eK : U.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
      have hK₀small : FunctorToTypes.Small.{u} K₀ := fun n ↦
        small_of_injective (((eK.app n).toEquiv.injective).comp ULift.up_injective)
      have hK₀ : IsKappaFiltered K₀ κ :=
        (hFiltIff K₀).1 ((isKappaFiltered_iff_of_iso eK κ).2 hK)
      let c' : simplicialRightCone (U.obj K₀) ⟶ U.obj C :=
        simplicialRightConeFunctor.map eK.hom ≫ c
      have hc' : IsColimitDiagram c' := (isColimitDiagram_iff_of_iso eK c).1 hc
      let c₀ := IndAmbient.descendCone.{u + 1, u + 2} c'
      have hc₀ : IsColimitDiagram c₀ :=
        (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} c₀).1
          ((IndAmbient.liftCone_descendCone.{u + 1, u + 2} c').symm ▸ hc')
      have hFc₀ : IsColimitDiagram (c₀ ≫ F) := hF.preserves_colimit hK₀ c₀ hc₀
      have hFc' : IsColimitDiagram (c' ≫ U.map F) := by
        have hEq : IndAmbient.liftCone.{u + 1, u + 2} (c₀ ≫ F) = c' ≫ U.map F := by
          unfold IndAmbient.liftCone
          rw [U.map_comp, Category.assoc]
          exact congrArg (· ≫ U.map F) (IndAmbient.liftCone_descendCone.{u + 1, u + 2} c')
        exact hEq ▸ (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} (c₀ ≫ F)).2 hFc₀
      exact (isColimitDiagram_iff_of_iso eK (c ≫ U.map F)).2 (by
        change IsColimitDiagram (simplicialRightConeFunctor.map eK.hom ≫ c ≫ U.map F)
        simpa only [c', Category.assoc] using hFc')

private theorem isFullyFaithful_comp_local {A B C : SSet.{v}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  intro x y
  let : IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map f).map x y)) :=
    hf x y
  let : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) := hg _ _
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map (f ≫ g)).map x y))
  rw [coherentRealization.map_comp]
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫
      (coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y)))
  rw [Functor.map_comp]
  infer_instance

/-- `SSet.uliftFunctor.{u + 2, u + 1}` preserves and reflects `IsInfinityTopos`. -/
theorem isInfinityTopos_ulift_iff (X : SSet.{u + 1}) [X.Quasicategory] :
    IsInfinityTopos.{u, u + 2} ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) ↔
      IsInfinityTopos.{u, u + 1} X := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have pIso (C : SSet.{u}) :
      U.obj (PresheafAmbient.presheaves.{u, u + 1} C) ≅ PresheafAmbient.presheaves.{u, u + 2} C :=
    U.mapIso (uliftFunctorSelfIso.{u + 1} (printedPresheaves C))
  constructor
  · rintro ⟨C, hC, L, R, hAdj, hR, hL, κ, hκ⟩
    let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
      (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
    let : (PresheafAmbient.presheaves.{u, u + 2} C).Quasicategory :=
      (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
    let : (U.obj (PresheafAmbient.presheaves.{u, u + 1} C)).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    let eP := pIso C
    obtain ⟨L₀, hL₀⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective (eP.hom ≫ L)
    obtain ⟨R₀, hR₀⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective (R ≫ eP.inv)
    have hAdjU : IsQuasicategoryLeftAdjoint (U.map L₀) (U.map R₀) := by
      rw [hL₀, hR₀]
      exact isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eP) hAdj
    have hAdj₀ : IsQuasicategoryLeftAdjoint L₀ R₀ :=
      isQuasicategoryLeftAdjoint_of_uliftFunctor_map hAdjU
    have hRU : SimplicialMap.IsFullyFaithful (U.map R₀) := by
      rw [hR₀]
      exact isFullyFaithful_comp_local hR
        (((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.inv)).1)
    have hR₀ff : SimplicialMap.IsFullyFaithful R₀ := (isFullyFaithful_ulift_iff R₀).1 hRU
    have hLU : IsLeftExact (U.map L₀) := by
      rw [hL₀]
      exact (isLeftExact_of_isIso eP.hom).comp hL
    have hL₀lex : IsLeftExact L₀ := (isLeftExact_ulift_iff L₀).1 hLU
    have hκU : IsKappaContinuousOfSize (U.map (L₀ ≫ R₀)) κ := by
      rw [U.map_comp, hL₀, hR₀]
      exact isKappaContinuousOfSize_of_iso eP.symm eP.symm (by simp [Category.assoc]) hκ
    exact ⟨C, hC, L₀, R₀, hAdj₀, hR₀ff, hL₀lex, κ, (isKappaContinuousOfSize_ulift_iff _ κ).1 hκU⟩
  · rintro ⟨C, hC, L₀, R₀, hAdj₀, hR₀, hL₀, κ, hκ₀⟩
    let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
      (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
    let : (PresheafAmbient.presheaves.{u, u + 2} C).Quasicategory :=
      (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
    let : (U.obj (PresheafAmbient.presheaves.{u, u + 1} C)).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    let eP := pIso C
    let L := eP.inv ≫ U.map L₀
    let R := U.map R₀ ≫ eP.hom
    have hAdj : IsQuasicategoryLeftAdjoint L R :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eP.symm)
        (LargeUniverseToposSheaves.isQuasicategoryLeftAdjoint_uliftFunctor_map hAdj₀)
    have hR : SimplicialMap.IsFullyFaithful R :=
      isFullyFaithful_comp_local ((isFullyFaithful_ulift_iff R₀).2 hR₀)
        (((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.hom)).1)
    have hL : IsLeftExact L :=
      (isLeftExact_of_isIso eP.inv).comp ((isLeftExact_ulift_iff L₀).2 hL₀)
    have hκ : IsKappaContinuousOfSize (L ≫ R) κ :=
      isKappaContinuousOfSize_of_iso eP eP (by
        change eP.hom ≫ (eP.inv ≫ U.map L₀) ≫ (U.map R₀ ≫ eP.hom) =
          U.map (L₀ ≫ R₀) ≫ eP.hom
        rw [Functor.map_comp]; simp [Category.assoc])
        ((isKappaContinuousOfSize_ulift_iff (L₀ ≫ R₀) κ).2 hκ₀)
    exact ⟨C, hC, L, R, hAdj, hR, hL, κ, hκ⟩

end ToposInvariance

/-! ### Section 3: Homotopies and edge criteria in `LTop` and `rTop` -/

section SubcategoryHomotopies

open ProperGeometricMorphisms

/-- A 1-simplex `catInfinityEdgeOf F` lies in `LTop.{u}` iff `C`, `D` are ∞-topoi and `F`
preserves `u`-small colimits and finite limits. -/
theorem mem_LTop_catInfinityEdgeOf_iff {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv (catInfinityEdgeOf F) ∈ LTop.{u}.obj (op ⦋1⦌) ↔
      IsInfinityTopos.{u, u + 1} C.1 ∧ IsInfinityTopos.{u, u + 1} D.1 ∧ IsLTopMorphism.{u} F := by
  let e := (catInfinity.edgeEquiv C D).symm F
  have h1 : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e.val)) = C := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]; exact e.property.1
  have h0 : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e.val)) = D := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]; exact e.property.2
  rw [mem_LTop_edge_iff]
  have hfun : IsLTopMorphism.{u} (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e.val)) ↔
      IsLTopMorphism.{u} F := by
    have hEq : ∀ (A B : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D)
        (g : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B),
        g.val = e.val → (IsLTopMorphism.{u} (catInfinity.edgeEquiv A B g) ↔ IsLTopMorphism.{u} F) := by
      rintro A B rfl rfl g hg
      have hge : g = e := Subtype.ext hg
      rw [hge, (catInfinity.edgeEquiv A B).apply_symm_apply F]
    exact hEq _ _ h1 h0 _ (Equiv.symm_apply_apply SSet.yonedaEquiv e.val)
  exact and_congr (by rw [h1]) (and_congr (by rw [h0]) hfun)

private theorem δ_one_σ_zero_local {X : SSet.{v}} (v : X _⦋0⦌) :
    X.δ (1 : Fin 2) (X.σ (0 : Fin 1) v) = v := by
  change X.map (SimplexCategory.δ (1 : Fin 2)).op (X.map (SimplexCategory.σ (0 : Fin 1)).op v) = v
  rw [← Functor.map_comp_apply, ← op_comp]
  have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
    ext k; fin_cases k; rfl
  rw [h, op_id, CategoryTheory.Functor.map_id]; rfl

private theorem δ_zero_σ_zero_local {X : SSet.{v}} (v : X _⦋0⦌) :
    X.δ (0 : Fin 2) (X.σ (0 : Fin 1) v) = v := by
  change X.map (SimplexCategory.δ (0 : Fin 2)).op (X.map (SimplexCategory.σ (0 : Fin 1)).op v) = v
  rw [← Functor.map_comp_apply, ← op_comp]
  have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
    ext k; fin_cases k; rfl
  rw [h, op_id, CategoryTheory.Functor.map_id]; rfl

private theorem isGeometricMorphismEdge_degenerate_local {v : (largeCatInfinity.{u}) _⦋0⦌}
    (hv : IsInfinityTopos.{u, u + 1} (vertexCarrier v)) :
    IsGeometricMorphismEdge ((largeCatInfinity.{u}).σ 0 v) := by
  have hcat : SSet.categoricalEquivalences (edgeFunctor ((largeCatInfinity.{u}).σ 0 v)) := by
    apply (isIso_homMk_catInfinity_iff_categoricalEquivalences
      (edgeFunctor ((largeCatInfinity.{u}).σ 0 v))).1
    have hiso : IsIso (HomotopyCategory.homMk (Edge.id v)) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.id v)).1 hiso
    refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq ?_⟩
    change (Edge.id v).edge = SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm
      (edgeFunctor ((largeCatInfinity.{u}).σ 0 v))).val
    unfold edgeFunctor
    rw [Equiv.symm_apply_apply]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  obtain ⟨φ, hφ, -, -⟩ := exists_geometricMorphism_of_equivalence.{u, u + 1}
    (by rw [δ_one_σ_zero_local]; exact hv) (by rw [δ_zero_σ_zero_local]; exact hv) hcat
  exact ⟨φ, hφ⟩

/-- A 1-simplex `catInfinityEdgeOf F` lies in `rTop.{u}` iff `C`, `D` are ∞-topoi and `F`
admits a left-exact left adjoint. -/
theorem mem_rTop_catInfinityEdgeOf_iff {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv (catInfinityEdgeOf F) ∈ rTop.{u}.obj (op ⦋1⦌) ↔
      IsInfinityTopos.{u, u + 1} C.1 ∧ IsInfinityTopos.{u, u + 1} D.1 ∧
        ∃ L : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint L F ∧ IsLeftExact L := by
  let e := (catInfinity.edgeEquiv C D).symm F
  have h1 : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e.val)) = C := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]; exact e.property.1
  have h0 : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e.val)) = D := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]; exact e.property.2
  have hfun : IsGeometricMorphismEdge (SSet.yonedaEquiv e.val) ↔
      IsInfinityTopos.{u, u + 1} C.1 ∧ IsInfinityTopos.{u, u + 1} D.1 ∧
        ∃ L : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint L F ∧ IsLeftExact L := by
    have hEq : ∀ (A B : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D)
        (g : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B),
        g.val = e.val →
        ((∃ φ : GeometricMorphism.{u, u + 1} A.1 B.1, φ.pushforward = catInfinity.edgeEquiv A B g) ↔
          IsInfinityTopos.{u, u + 1} C.1 ∧ IsInfinityTopos.{u, u + 1} D.1 ∧
            ∃ L : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint L F ∧ IsLeftExact L) := by
      rintro A B rfl rfl g hg
      have hge : g = e := Subtype.ext hg
      rw [hge, (catInfinity.edgeEquiv A B).apply_symm_apply F]
      exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.sourceTopos, φ.targetTopos, φ.inverseImage, hφ ▸ φ.adjunction, φ.leftExact⟩,
        fun ⟨hC, hD, L, hAdj, hLex⟩ ↦ ⟨⟨hC, hD, F, L, hAdj, hLex⟩, rfl⟩⟩
    exact hEq _ _ h1 h0 _ (Equiv.symm_apply_apply SSet.yonedaEquiv e.val)
  constructor
  · intro hm
    exact hfun.1 (isGeometricMorphismEdge_of_mem_rTop ⟨SSet.yonedaEquiv e.val, hm⟩)
  · intro h
    have hgm := hfun.2 h
    refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · fin_cases i
      · change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
          ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SSet.yonedaEquiv e.val))).1
        have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (SSet.yonedaEquiv e.val) = (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e.val) := by
          have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
            ext k; fin_cases k; rfl
          change (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op _ =
            (largeCatInfinity.{u}).map (SimplexCategory.δ (1 : Fin 2)).op _
          rw [hc]
        rw [hEq, h1]; exact h.1
      · change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
          ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (SSet.yonedaEquiv e.val))).1
        have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
            (SSet.yonedaEquiv e.val) = (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e.val) := by
          have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
            ext k; fin_cases k; rfl
          change (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op _ =
            (largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 2)).op _
          rw [hc]
        rw [hEq, h0]; exact h.2.1
    · have hcase : α = 𝟙 ⦋1⦌ ∨ α = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨
          α = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
        have hmono : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
        match h00 : α.toOrderHom 0, h01 : α.toOrderHom 1 with
        | 0, 0 => right; left; ext k; fin_cases k <;> simp [h00, h01]
        | 0, 1 => left; ext k; fin_cases k <;> simp [h00, h01]
        | 1, 0 => rw [h00, h01] at hmono; exact absurd hmono (by decide)
        | 1, 1 => right; right; ext k; fin_cases k <;> simp [h00, h01]
      rcases hcase with rfl | rfl | rfl
      · change IsGeometricMorphismEdge ((largeCatInfinity.{u}).map (𝟙 (op ⦋1⦌)) (SSet.yonedaEquiv e.val))
        rw [CategoryTheory.Functor.map_id]; exact hgm
      · have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op
            (SSet.yonedaEquiv e.val) =
            (largeCatInfinity.{u}).σ 0 ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e.val)) := by
          change _ = (largeCatInfinity.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.δ (1 : Fin 2)).op _)
          rw [← Functor.map_comp_apply, ← op_comp]
          have hc : SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 =
              SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
            ext k; fin_cases k <;> rfl
          rw [hc]
        change IsGeometricMorphismEdge ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op
          (SSet.yonedaEquiv e.val))
        rw [hEq]
        exact isGeometricMorphismEdge_degenerate_local (by
          change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv _).1
          rw [h1]; exact h.1)
      · have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op
            (SSet.yonedaEquiv e.val) =
            (largeCatInfinity.{u}).σ 0 ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e.val)) := by
          change _ = (largeCatInfinity.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 2)).op _)
          rw [← Functor.map_comp_apply, ← op_comp]
          have hc : SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 =
              SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
            ext k; fin_cases k <;> rfl
          rw [hc]
        change IsGeometricMorphismEdge ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op
          (SSet.yonedaEquiv e.val))
        rw [hEq]
        exact isGeometricMorphismEdge_degenerate_local (by
          change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv _).1
          rw [h0]; exact h.2.1)

/-- A vertex of `largeCatInfinity.{u}` lies in `rTop.{u}` iff its underlying quasicategory is an
∞-topos. -/
theorem mem_rTop_vertex_iff (v : (largeCatInfinity.{u}) _⦋0⦌) :
    v ∈ rTop.{u}.obj (op ⦋0⦌) ↔ IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv v).1 := by
  constructor
  · intro hv
    exact isInfinityTopos_of_mem_rTop ⟨v, hv⟩
  · intro hv
    refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := by
        ext k; fin_cases k; fin_cases i; rfl
      rw [hid, op_id, CategoryTheory.Functor.map_id]; exact hv
    · have hα : α = SimplexCategory.σ (0 : Fin 1) := by
        ext k
        fin_cases k <;> exact (congrArg Fin.val (Fin.eq_zero _)).trans (congrArg Fin.val (Fin.eq_zero _)).symm
      rw [hα]
      exact isGeometricMorphismEdge_degenerate_local hv

private theorem δ_one_comp_const_edge {m : ℕ} (i : Fin (m + 1)) :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) =
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) : (Δ[0] : SSet.{v}) ⟶ Δ[m]) := by
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
    stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) = _
  rw [← stdSimplex.map_comp]
  rfl

/-- A map into `largeCatInfinity.{u}` factors through `LTop.{u}` iff all its edges lie in
`LTop.{u}`. -/
theorem factorsThrough_LTop_iff_edge {T : SSet.{u + 2}} (χ : T ⟶ largeCatInfinity.{u}) :
    FactorsThroughSubcategory χ LTop.{u} ↔
      ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ T, SSet.yonedaEquiv (e ≫ χ) ∈ LTop.{u}.obj (op ⦋1⦌) := by
  constructor
  · rintro ⟨f, rfl⟩ e
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (e ≫ f)).property
  · intro h
    refine ⟨Subcomplex.lift χ ?_, Subcomplex.lift_ι _ _⟩
    rintro ⟨d⟩ _ ⟨t, rfl⟩
    induction d using SimplexCategory.rec with
    | _ m =>
      apply isVertexEdgeDetermined_LTop
      · intro i
        let e : (Δ[1] : SSet.{u + 2}) ⟶ T :=
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) ≫ SSet.yonedaEquiv.symm t
        have he := (mem_LTop_edge_iff _).1 (h e)
        have hδ : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (e ≫ χ)) =
            (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op (χ.app (op ⦋m⦌) t) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
            δ_one_comp_const_edge, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality,
            Equiv.apply_symm_apply]
          exact NatTrans.naturality_apply χ (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op t
        exact (mem_LTop_vertex_iff _).2 (hδ ▸ he.1)
      · intro α
        have h1 := h (stdSimplex.map α ≫ SSet.yonedaEquiv.symm t)
        have hEq : SSet.yonedaEquiv ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm t) ≫ χ) =
            (largeCatInfinity.{u}).map α.op (χ.app (op ⦋m⦌) t) := by
          rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply]
        exact hEq ▸ h1

/-- A map into `largeCatInfinity.{u}` factors through `rTop.{u}` iff all its edges lie in
`rTop.{u}`. -/
theorem factorsThrough_rTop_iff_edge {T : SSet.{u + 2}} (χ : T ⟶ largeCatInfinity.{u}) :
    FactorsThroughSubcategory χ rTop.{u} ↔
      ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ T, SSet.yonedaEquiv (e ≫ χ) ∈ rTop.{u}.obj (op ⦋1⦌) := by
  constructor
  · rintro ⟨f, rfl⟩ e
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (e ≫ f)).property
  · intro h
    refine ⟨Subcomplex.lift χ ?_, Subcomplex.lift_ι _ _⟩
    rintro ⟨d⟩ _ ⟨t, rfl⟩
    induction d using SimplexCategory.rec with
    | _ m =>
      refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
      · let e : (Δ[1] : SSet.{u + 2}) ⟶ T :=
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) ≫ SSet.yonedaEquiv.symm t
        have he := isInfinityTopos_of_mem_rTop
          ⟨(largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (e ≫ χ)),
            (rTop.{u}.map (SimplexCategory.δ (1 : Fin 2)).op (h e))⟩
        have hδ : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (e ≫ χ)) =
            (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op (χ.app (op ⦋m⦌) t) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
            δ_one_comp_const_edge, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality,
            Equiv.apply_symm_apply]
          exact NatTrans.naturality_apply χ (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op t
        exact hδ ▸ he
      · have h1 := isGeometricMorphismEdge_of_mem_rTop
          ⟨_, h (stdSimplex.map α ≫ SSet.yonedaEquiv.symm t)⟩
        have hEq : SSet.yonedaEquiv ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm t) ≫ χ) =
            (largeCatInfinity.{u}).map α.op (χ.app (op ⦋m⦌) t) := by
          rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply]
        exact hEq ▸ h1

private theorem areHomotopic_coherentIso_local {K : SSet.{v}} (f g : K ⟶ coherentIso.{v}) :
    AreHomotopic f g := by
  have := coherentIso_kanComplex.{v}
  obtain ⟨z, H, h₀, h₁⟩ := exists_coherentIsoHomotopy_const_of_isWeaklyContractible
    coherentIso_isWeaklyContractible (𝟙 coherentIso.{v})
  have h : AreHomotopic (SSet.const z) (𝟙 coherentIso.{v}) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁)
  have key (k : K ⟶ coherentIso.{v}) : AreHomotopic (SSet.const z) k := by
    simpa only [SSet.comp_const, Category.comp_id] using h.comp_left k
  exact (key f).symm.trans (key g)

private theorem areHomotopic_comp_coherentCylinder_local {K T C : SSet.{v}} [C.Quasicategory]
    (H : T ⊗ coherentIso.{v} ⟶ C) (a : K ⟶ T) (f g : K ⟶ coherentIso.{v}) :
    AreHomotopic (lift a f ≫ H) (lift a g ≫ H) := by
  have := coherentIso_kanComplex.{v}
  obtain ⟨G, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_coherentIso_local f g))
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder (lift (fst _ _ ≫ a) G ≫ H) ?_ ?_)
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₀]
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₁]

/-- Two functors into `LTop.{u}` are homotopic if they are homotopic as functors into
`largeCatInfinity.{u}`. -/
theorem areHomotopic_of_comp_LTop_ι {T : SSet.{u + 2}}
    {f g : T ⟶ (LTop.{u} : SSet.{u + 2})}
    (h : AreHomotopic (f ≫ LTop.{u}.ι) (g ≫ LTop.{u}.ι)) : AreHomotopic f g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hH : FactorsThroughSubcategory H LTop.{u} := by
    refine (factorsThrough_LTop_iff_edge H).2 fun e ↦ ?_
    let e₀ : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso :=
      lift (e ≫ fst _ _) (SSet.const coherentIso.x₀)
    have he₀ : e₀ ≫ H = (e ≫ fst _ _) ≫ f ≫ LTop.{u}.ι := by
      rw [← h₀, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    have hhom : AreHomotopic (e ≫ H) (e₀ ≫ H) := by
      have he : lift (e ≫ fst _ _) (e ≫ snd _ _) = e := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      have h' := areHomotopic_comp_coherentCylinder_local H (e ≫ fst _ _) (e ≫ snd _ _)
        (SSet.const coherentIso.x₀)
      rwa [he] at h'
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      e ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨C', D', F', hF'⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      e₀ ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hFF : AreEquivalentFunctors F F' :=
      .of_catInfinityEdgeOf_areHomotopic (by rwa [← hF, ← hF'])
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    let : C'.1.Quasicategory := C'.2
    let : D'.1.Quasicategory := D'.2
    have hmem : SSet.yonedaEquiv (e₀ ≫ H) ∈ LTop.{u}.obj (op ⦋1⦌) := by
      rw [he₀]
      exact (factorsThrough_LTop_iff_edge (f ≫ LTop.{u}.ι)).1 ⟨f, rfl⟩ _
    rw [hF', mem_LTop_catInfinityEdgeOf_iff] at hmem
    obtain ⟨a, b, ha, hb, -⟩ := id hFF
    have hC : IsInfinityTopos.{u, u + 1} C.1 :=
      (isInfinityTopos_iff_of_categoricalEquivalences ha).2 hmem.1
    have hD : IsInfinityTopos.{u, u + 1} D.1 :=
      (isInfinityTopos_iff_of_categoricalEquivalences hb).2 hmem.2.1
    rw [hF, mem_LTop_catInfinityEdgeOf_iff]
    refine ⟨hC, hD, (hFF.preservesSmallColimits_iff.{u}).2 hmem.2.2.1, ?_⟩
    have hCfin := hC.exists_finiteLimitDiagram
    have hC'fin := hmem.1.exists_finiteLimitDiagram
    have hlex' : IsLeftExact F' :=
      (isLeftExact_iff_preservesFiniteLimits hC'fin F').2 fun K hK c hc ↦ hmem.2.2.2 K c hc
    have hlex : IsLeftExact F := hFF.isLeftExact_iff.2 hlex'
    intro K hK c hc
    exact (isLeftExact_iff_preservesFiniteLimits hCfin F).1 hlex hK hc
  obtain ⟨H', rfl⟩ := hH
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← cancel_mono LTop.{u}.ι, Category.assoc, h₀]
  · rw [← cancel_mono LTop.{u}.ι, Category.assoc, h₁]

/-- Two functors into `rTop.{u}` are homotopic if they are homotopic as functors into
`largeCatInfinity.{u}`. -/
theorem areHomotopic_of_comp_rTop_ι {T : SSet.{u + 2}}
    {f g : T ⟶ (rTop.{u} : SSet.{u + 2})}
    (h : AreHomotopic (f ≫ rTop.{u}.ι) (g ≫ rTop.{u}.ι)) : AreHomotopic f g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hH : FactorsThroughSubcategory H rTop.{u} := by
    refine (factorsThrough_rTop_iff_edge H).2 fun e ↦ ?_
    let e₀ : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso :=
      lift (e ≫ fst _ _) (SSet.const coherentIso.x₀)
    have he₀ : e₀ ≫ H = (e ≫ fst _ _) ≫ f ≫ rTop.{u}.ι := by
      rw [← h₀, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    have hhom : AreHomotopic (e ≫ H) (e₀ ≫ H) := by
      have he : lift (e ≫ fst _ _) (e ≫ snd _ _) = e := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      have h' := areHomotopic_comp_coherentCylinder_local H (e ≫ fst _ _) (e ≫ snd _ _)
        (SSet.const coherentIso.x₀)
      rwa [he] at h'
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      e ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨C', D', F', hF'⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      e₀ ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hFF : AreEquivalentFunctors F F' :=
      .of_catInfinityEdgeOf_areHomotopic (by rwa [← hF, ← hF'])
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    let : C'.1.Quasicategory := C'.2
    let : D'.1.Quasicategory := D'.2
    have hmem : SSet.yonedaEquiv (e₀ ≫ H) ∈ rTop.{u}.obj (op ⦋1⦌) := by
      rw [he₀]
      exact (factorsThrough_rTop_iff_edge (f ≫ rTop.{u}.ι)).1 ⟨f, rfl⟩ _
    rw [hF', mem_rTop_catInfinityEdgeOf_iff] at hmem
    obtain ⟨a, b, ha, hb, -⟩ := id hFF
    rw [hF, mem_rTop_catInfinityEdgeOf_iff]
    exact ⟨(isInfinityTopos_iff_of_categoricalEquivalences ha).2 hmem.1,
      (isInfinityTopos_iff_of_categoricalEquivalences hb).2 hmem.2.1,
      hFF.exists_leftExact_leftAdjoint_iff.2 hmem.2.2⟩
  obtain ⟨H', rfl⟩ := hH
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← cancel_mono rTop.{u}.ι, Category.assoc, h₀]
  · rw [← cancel_mono rTop.{u}.ι, Category.assoc, h₁]

end SubcategoryHomotopies

/-! ### Section 4: Large-base classification of topos fibrations (HTT Proposition 6.3.1.7) -/

section LargeToposClassification

open ProperGeometricMorphisms

/-- The functor `Sᵒᵖ ⟶ Cat∞ᵒᵖ` obtained from `χ : S ⟶ Cat∞` by composition with
`catInfinityOpposite` and passage to opposites. -/
@[expose] def largeOppositeClassifier {S : SSet.{v + 1}} (χ : S ⟶ catInfinity.{v}) :
    S.op ⟶ ambientOppositeCatInfinity.{v} :=
  opFunctor.map (χ ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom

/-- A functor `χ : S ⟶ Cat∞` classifies a coCartesian fibration `p : X ⟶ S` between large
simplicial sets (in the corrected sense of HTT Definition 3.3.2.2). -/
@[expose] def ClassifiesLargeCocartesianFibration {X S : SSet.{v + 1}} (p : X ⟶ S)
    (χ : S ⟶ catInfinity.{v}) : Prop :=
  IsCocartesianFibration p ∧
    ClassifiesLargeCartesianFibration (opFunctor.map p) (largeOppositeClassifier χ)

private theorem areHomotopic_of_op_local {T C : SSet.{v}} [C.Quasicategory] {f g : T ⟶ C}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map g)) : AreHomotopic f g := by
  have : C.op.Quasicategory := quasicategory_op
  have h' := (h.op.comp_left (opFunctorCompOpFunctorIso.inv.app T)).comp_right
    (opFunctorCompOpFunctorIso.hom.app C)
  have key (k : T ⟶ C) : (opFunctorCompOpFunctorIso.inv.app T ≫
      opFunctor.map (opFunctor.map k)) ≫ opFunctorCompOpFunctorIso.hom.app C = k := rfl
  rwa [key, key] at h'

private theorem areHomotopic_of_comp_iso_local {T C D : SSet.{v}} (i : C ≅ D) {f g : T ⟶ C}
    (h : AreHomotopic (f ≫ i.hom) (g ≫ i.hom)) : AreHomotopic f g := by
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.comp_right i.inv

/-- Homotopy of large coCartesian classifiers is equivalent to homotopy of their opposite
Cartesian classifiers. -/
theorem areHomotopic_largeOppositeClassifier_iff {S : SSet.{v + 1}}
    {χ₀ χ₁ : S ⟶ catInfinity.{v}} :
    AreHomotopic (largeOppositeClassifier χ₀) (largeOppositeClassifier χ₁) ↔
      AreHomotopic χ₀ χ₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_right catInfinityOpposite).op.comp_right _⟩
  have h₁ : AreHomotopic (opFunctor.map (χ₀ ≫ catInfinityOpposite))
      (opFunctor.map (χ₁ ≫ catInfinityOpposite)) :=
    areHomotopic_of_comp_iso_local catInfinity.oppositeIso h
  have h₂ := areHomotopic_of_op_local h₁
  have hinv := catInfinityOpposite_comp_catInfinityOpposite.{v}
  have key (χ : S ⟶ catInfinity.{v}) :
      AreHomotopic ((χ ≫ catInfinityOpposite) ≫ catInfinityOpposite) χ := by
    simpa only [Category.assoc, Category.comp_id] using hinv.comp_left χ
  exact (key χ₀).symm.trans ((h₂.comp_right catInfinityOpposite).trans (key χ₁))

/-- Homotopy of large Cartesian classifiers is equivalent to homotopy of their `oppositeOfClassifier`
maps to `ambientOppositeCatInfinity`. -/
theorem areHomotopic_oppositeOfClassifier_iff {S : SSet.{v + 1}}
    {χ₀ χ₁ : S.op ⟶ catInfinity.{v}} :
    AreHomotopic (oppositeOfClassifier χ₀) (oppositeOfClassifier χ₁) ↔
      AreHomotopic χ₀ χ₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.op.comp_right _).comp_left _⟩
  have h₁ : AreHomotopic (opFunctor.map χ₀ ≫ catInfinity.oppositeIso.hom)
      (opFunctor.map χ₁ ≫ catInfinity.oppositeIso.hom) := by
    simpa only [oppositeOfClassifier, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] using
      h.comp_left (opFunctorCompOpFunctorIso.hom.app S)
  exact areHomotopic_of_op_local (areHomotopic_of_comp_iso_local catInfinity.oppositeIso h₁)

theorem ClassifiesLargeCocartesianFibration.of_areHomotopic {X S : SSet.{v + 1}} {p : X ⟶ S}
    {χ₀ χ₁ : S ⟶ catInfinity.{v}} (h₀ : ClassifiesLargeCocartesianFibration p χ₀)
    (h : AreHomotopic χ₀ χ₁) : ClassifiesLargeCocartesianFibration p χ₁ :=
  ⟨h₀.1, h₀.2.of_areHomotopic (areHomotopic_largeOppositeClassifier_iff.2 h)⟩

theorem ClassifiesLargeCocartesianFibration.areHomotopic {X S : SSet.{v + 1}} {p : X ⟶ S}
    {χ₀ χ₁ : S ⟶ catInfinity.{v}} (h₀ : ClassifiesLargeCocartesianFibration p χ₀)
    (h₁ : ClassifiesLargeCocartesianFibration p χ₁) : AreHomotopic χ₀ χ₁ :=
  areHomotopic_largeOppositeClassifier_iff.1 (h₀.2.areHomotopic h₁.2)

/-- Every functor `S.op ⟶ ambientOppositeCatInfinity.{v}` is homotopic to
`largeOppositeClassifier χ` for some `χ : S ⟶ catInfinity.{v}`. -/
private theorem exists_areHomotopic_largeOppositeClassifier {S : SSet.{v + 1}}
    (ψ : S.op ⟶ ambientOppositeCatInfinity.{v}) :
    ∃ χ : S ⟶ catInfinity.{v}, AreHomotopic ψ (largeOppositeClassifier χ) := by
  obtain ⟨ϕ, hϕ⟩ := opEquivalence.functor.map_surjective (ψ ≫ catInfinity.oppositeIso.inv)
  refine ⟨ϕ ≫ catInfinityOpposite, ?_⟩
  have hinv := catInfinityOpposite_comp_catInfinityOpposite.{v}
  have h1 : AreHomotopic ((ϕ ≫ catInfinityOpposite) ≫ catInfinityOpposite) ϕ := by
    simpa only [Category.assoc, Category.comp_id] using hinv.comp_left ϕ
  have h2 := h1.op.symm.comp_right catInfinity.oppositeIso.hom
  have hϕ' : opFunctor.map ϕ ≫ catInfinity.oppositeIso.hom = ψ := by
    have h : opFunctor.map ϕ = ψ ≫ catInfinity.oppositeIso.inv := hϕ
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rwa [hϕ'] at h2

/-- Every functor `S ⟶ ambientOppositeCatInfinity.{v}` is equal to `oppositeOfClassifier χ` for
some `χ : S.op ⟶ catInfinity.{v}`. -/
private theorem exists_eq_oppositeOfClassifier {S : SSet.{v + 1}}
    (ψ : S ⟶ ambientOppositeCatInfinity.{v}) :
    ∃ χ : S.op ⟶ catInfinity.{v}, oppositeOfClassifier χ = ψ := by
  obtain ⟨χ, hχ⟩ := opEquivalence.functor.map_surjective
    (opFunctorCompOpFunctorIso.hom.app S ≫ ψ ≫ catInfinity.oppositeIso.inv)
  refine ⟨χ, ?_⟩
  unfold oppositeOfClassifier
  have h : opFunctor.map χ = opFunctorCompOpFunctorIso.hom.app S ≫ ψ ≫ catInfinity.oppositeIso.inv := hχ
  rw [h, ← Category.assoc, ← Category.assoc]
  have hi : opFunctorCompOpFunctorIso.inv.app S ≫ opFunctorCompOpFunctorIso.hom.app S = 𝟙 S :=
    (opFunctorCompOpFunctorIso.app S).inv_hom_id
  rw [hi, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem areHomotopic_uliftFunctor_map_local {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((SSet.uliftFunctor.{v + 1, v}).map f) ((SSet.uliftFunctor.{v + 1, v}).map g) := by
  let U := SSet.uliftFunctor.{v + 1, v}
  let : (U.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let φ : U.obj coherentIso.{v} ≅ coherentIso.{v + 1} :=
    { hom := (coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm fun w ↦
        WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0))
      inv :=
        { app d := ↾fun s ↦ ULift.up
            (ComposableArrows.mkOfObjOfMapSucc
              (fun i ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (s.obj i)))
              (fun _ ↦ ⟨⟩))
          naturality _ _ _ := by
            ext s
            apply ULift.ext
            refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ULift.ext
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change WalkingIso.equivBool.symm (WalkingIso.equivBool
          (((coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm
            (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0)))).app d x |>.obj i)) =
          x.down.obj i
        have hnat := ConcreteCategory.congr_hom
          (((coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm
            (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0)))).naturality
            (SimplexCategory.const ⦋0⦌ d.unop i).op) x
        have hpt := congrFun ((coherentIso.homEquivVertices (U.obj coherentIso.{v})).apply_symm_apply
          (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0))))
          ((U.obj coherentIso.{v}).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
        have hobj : (((coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm
            (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0)))).app d x).obj i =
            WalkingIso.equivBool.symm (WalkingIso.equivBool (x.down.obj i)) := by
          have h1 := congrArg (fun a : coherentIso.{v + 1} _⦋0⦌ ↦ a.obj 0) hnat
          exact h1.symm.trans hpt
        rw [hobj, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      inv_hom_id := by
        apply (coherentIso.homEquivVertices coherentIso.{v + 1}).injective
        funext x
        have hpt := congrFun ((coherentIso.homEquivVertices (U.obj coherentIso.{v})).apply_symm_apply
          (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0))))
          (ULift.up (ComposableArrows.mkOfObjOfMapSucc
            (fun i : Fin 1 ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (x.obj i)))
            (fun _ ↦ ⟨⟩)))
        exact hpt.trans (by
          change WalkingIso.equivBool.{v + 1}.symm (WalkingIso.equivBool.{v}
            (WalkingIso.equivBool.{v}.symm (WalkingIso.equivBool.{v + 1} (x.obj 0)))) = x.obj 0
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]) }
  let H' : U.obj A ⊗ coherentIso.{v + 1} ⟶ U.obj B :=
    (𝟙 (U.obj A) ⊗ₘ φ.inv) ≫ Functor.LaxMonoidal.μ U A coherentIso.{v} ≫ U.map H
  have hUProd := isLimitOfPreserves U (tensorProductIsBinaryProduct A coherentIso.{v})
  have hconst_gen (x : coherentIso.{v} _⦋0⦌) (y : coherentIso.{v + 1} _⦋0⦌)
      (hxy : WalkingIso.equivBool (y.obj 0) = WalkingIso.equivBool (x.obj 0)) :
      lift (𝟙 (U.obj A)) (SSet.const y) ≫ (𝟙 (U.obj A) ⊗ₘ φ.inv) ≫
        Functor.LaxMonoidal.μ U A coherentIso.{v} = U.map (lift (𝟙 A) (SSet.const x)) := by
    refine hUProd.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change _ ≫ U.map (fst A coherentIso.{v}) = _ ≫ U.map (fst A coherentIso.{v})
      rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst, lift_fst_assoc,
        Category.comp_id, ← U.map_comp, lift_fst, U.map_id]
    · change _ ≫ U.map (snd A coherentIso.{v}) = _ ≫ U.map (snd A coherentIso.{v})
      rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd, lift_snd_assoc,
        ← U.map_comp, lift_snd]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      apply ULift.ext
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      change WalkingIso.equivBool.symm (WalkingIso.equivBool (y.obj 0)) = x.obj 0
      rw [hxy, Equiv.symm_apply_apply]
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
      hconst_gen coherentIso.x₀ coherentIso.x₀ rfl, ← U.map_comp, h₀]
  · rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
      hconst_gen coherentIso.x₁ coherentIso.x₁ rfl, ← U.map_comp, h₁]

private theorem AreEquivalentFunctors.ulift {A B A' B' : SSet.{v}} [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    AreEquivalentFunctors ((SSet.uliftFunctor.{v + 1, v}).map f)
      ((SSet.uliftFunctor.{v + 1, v}).map f') := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨(SSet.uliftFunctor.{v + 1, v}).map a, (SSet.uliftFunctor.{v + 1, v}).map b,
    categoricalEquivalences_uliftFunctor_map ha, categoricalEquivalences_uliftFunctor_map hb, ?_⟩
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact areHomotopic_uliftFunctor_map_local hab

private theorem intervalFace_naturality_local {K K' : SSet.{v}} (k : K ⟶ K') (i : Fin 2) :
    IntervalCorrespondence.intervalFace K i ≫ k ▷ (Δ[1] : SSet.{v}) =
      k ≫ IntervalCorrespondence.intervalFace K' i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

private theorem intervalEdge_naturality_local {K K' : SSet.{v}} (k : K ⟶ K') (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ k ▷ (Δ[1] : SSet.{v}) =
      IntervalCorrespondence.intervalEdge (k.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

/-- Equivalent Cartesian fibrations over `Δ[1]` have equivalent associated right functors. -/
private theorem areEquivalentFunctors_associatedRight_of_cartesianFibrationsEquivalent
    {X Y : SSet.{v}} {p : X ⟶ (Δ[1] : SSet.{v})} {q : Y ⟶ (Δ[1] : SSet.{v})}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (heq : CartesianFibrationsEquivalent p q)
    {g : correspondenceFiber p 1 ⟶ correspondenceFiber p 0}
    {h : correspondenceFiber q 1 ⟶ correspondenceFiber q 0}
    (hg : (strictSectionIntervalCorrespondence p).IsAssociatedRight g)
    (hh : (strictSectionIntervalCorrespondence q).IsAssociatedRight h) :
    AreEquivalentFunctors g h := by
  obtain ⟨k, hk, hke, hkc⟩ := heq
  have h12 := (cartesianFibrationEquivalence_tfae hp hq k hk hke).out 1 2
  have hfib (i : Fin 2) : categoricalEquivalences
      (baseChangeMap hk (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{v}) ⟶ Δ[1])) :=
    (h12.1 hkc (SSet.const (stdSimplex.obj₀Equiv.symm i))).categoricalEquivalences
  let a : correspondenceFiber p 1 ⟶ correspondenceFiber q 1 :=
    baseChangeMap hk (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  let b : correspondenceFiber p 0 ⟶ correspondenceFiber q 0 :=
    baseChangeMap hk (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let N : IntervalCorrespondence (correspondenceFiber q 0) (correspondenceFiber p 1) :=
    { total := Y
      projection := q
      source := 𝟙 _
      target := a
      sourceEquivalence := categoricalEquivalences.id_mem _
      targetEquivalence := hfib 1 }
  let : InnerFibration q := hq.innerFibration
  let : (correspondenceFiber q 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q _)
  obtain ⟨G, hG⟩ := hg
  obtain ⟨H, hH⟩ := hh
  have hGover : G.hom ≫ p = snd _ _ := G.over
  have hHover : H.hom ≫ q = snd _ _ := H.over
  have h1 : N.IsAssociatedRight (g ≫ b) := by
    refine ⟨⟨G.hom ≫ k, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · rw [Category.assoc, hk, hGover]
    · have hG0 : IntervalCorrespondence.intervalFace _ 0 ≫ G.hom =
          g ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        simpa only [IntervalCorrespondence.sourceInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using G.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ G.hom ≫ k =
        (g ≫ b) ≫ 𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, hG0, Category.id_comp, Category.assoc, Category.assoc, baseChangeMap_fst]
    · have hG1 : IntervalCorrespondence.intervalFace _ 1 ≫ G.hom =
          pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using G.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ G.hom ≫ k = a ≫ pullback.fst _ _
      rw [← Category.assoc, hG1, baseChangeMap_fst]
    · rw [← Category.assoc]
      exact hke _ (hG x)
  have h2 : N.IsAssociatedRight (a ≫ h) := by
    refine ⟨⟨a ▷ _ ≫ H.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · rw [Category.assoc, hHover, whiskerRight_snd]
    · have hH0 : IntervalCorrespondence.intervalFace _ 0 ≫ H.hom =
          h ≫ pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        simpa only [IntervalCorrespondence.sourceInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using H.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ a ▷ _ ≫ H.hom =
        (a ≫ h) ≫ 𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hH0, Category.id_comp,
        Category.assoc]
    · have hH1 : IntervalCorrespondence.intervalFace _ 1 ≫ H.hom =
          pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using H.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ a ▷ _ ≫ H.hom = a ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hH1]
    · rw [← Category.assoc, intervalEdge_naturality_local]
      exact hH _
  exact ⟨a, b, hfib 1, hfib 0, N.areHomotopic_of_isAssociatedRight hq h1 h2⟩

/-- Comparing associated right functors of `IntervalCorrespondence.ofEdge p e` and
`strictSectionIntervalCorrespondence (pullback.snd p e)`. -/
private theorem isAssociatedRight_ofEdge_iff_strictSection {X S : SSet.{v}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    (g : pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)) :
    (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g ↔
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedRight
        ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom ≫ g ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv) := by
  let i₀ := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
  let i₁ := SimplicialCorrespondence.edgeEndpointFiberIso p e 1
  constructor
  · rintro ⟨G, hG⟩
    have hGover : G.hom ≫ pullback.snd p e = snd _ _ := G.over
    refine ⟨⟨i₁.hom ▷ _ ≫ G.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (i₁.hom ▷ _ ≫ G.hom) ≫ pullback.snd p e = _
      rw [Category.assoc, hGover, whiskerRight_snd]
    · have hG0 : IntervalCorrespondence.intervalFace _ 0 ≫ G.hom =
          g ≫ i₀.inv ≫ pullback.fst (pullback.snd p e) _ := G.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ i₁.hom ▷ _ ≫ G.hom =
        (i₁.hom ≫ g ≫ i₀.inv) ≫ 𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG0, Category.id_comp,
        Category.assoc, Category.assoc]
    · have hG1 : IntervalCorrespondence.intervalFace _ 1 ≫ G.hom =
          i₁.inv ≫ pullback.fst (pullback.snd p e) _ := G.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ i₁.hom ▷ _ ≫ G.hom =
        𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG1,
        Iso.hom_inv_id_assoc, Category.id_comp]
    · rw [← Category.assoc, intervalEdge_naturality_local]
      exact hG _
  · rintro ⟨G, hG⟩
    have hGover : G.hom ≫ pullback.snd p e = snd _ _ := G.over
    refine ⟨⟨i₁.inv ▷ _ ≫ G.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (i₁.inv ▷ _ ≫ G.hom) ≫ pullback.snd p e = _
      rw [Category.assoc, hGover, whiskerRight_snd]
    · have hG0 : IntervalCorrespondence.intervalFace _ 0 ≫ G.hom =
          (i₁.hom ≫ g ≫ i₀.inv) ≫ pullback.fst (pullback.snd p e) _ := by
        simpa only [IntervalCorrespondence.sourceInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using G.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ i₁.inv ▷ _ ≫ G.hom =
        g ≫ i₀.inv ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG0]
      change i₁.inv ≫ (i₁.hom ≫ g ≫ i₀.inv) ≫ pullback.fst (pullback.snd p e) _ = _
      rw [← Category.assoc i₁.inv, ← Category.assoc i₁.inv, Iso.inv_hom_id, Category.id_comp,
        Category.assoc]
    · have hG1 : IntervalCorrespondence.intervalFace _ 1 ≫ G.hom =
          pullback.fst (pullback.snd p e) _ := by
        simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using G.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ i₁.inv ▷ _ ≫ G.hom =
        i₁.inv ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG1]
    · rw [← Category.assoc, intervalEdge_naturality_local]
      exact hG _

/-- Comparing associated left functors of `IntervalCorrespondence.ofEdge p e` and
`strictSectionIntervalCorrespondence (pullback.snd p e)`. -/
private theorem isAssociatedLeft_ofEdge_iff_strictSection {X S : SSet.{v}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    (g : pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)) :
    (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g ↔
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft
        ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).hom ≫ g ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv) := by
  let i₀ := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
  let i₁ := SimplicialCorrespondence.edgeEndpointFiberIso p e 1
  constructor
  · rintro ⟨G, hG⟩
    have hGover : G.hom ≫ pullback.snd p e = snd _ _ := G.over
    refine ⟨⟨i₀.hom ▷ _ ≫ G.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (i₀.hom ▷ _ ≫ G.hom) ≫ pullback.snd p e = _
      rw [Category.assoc, hGover, whiskerRight_snd]
    · have hG0 : IntervalCorrespondence.intervalFace _ 0 ≫ G.hom =
          i₀.inv ≫ pullback.fst (pullback.snd p e) _ := G.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ i₀.hom ▷ _ ≫ G.hom =
        𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG0,
        Iso.hom_inv_id_assoc, Category.id_comp]
    · have hG1 : IntervalCorrespondence.intervalFace _ 1 ≫ G.hom =
          g ≫ i₁.inv ≫ pullback.fst (pullback.snd p e) _ := G.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ i₀.hom ▷ _ ≫ G.hom =
        (i₀.hom ≫ g ≫ i₁.inv) ≫ 𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG1, Category.id_comp,
        Category.assoc, Category.assoc]
    · rw [← Category.assoc, intervalEdge_naturality_local]
      exact hG _
  · rintro ⟨G, hG⟩
    have hGover : G.hom ≫ pullback.snd p e = snd _ _ := G.over
    refine ⟨⟨i₀.inv ▷ _ ≫ G.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (i₀.inv ▷ _ ≫ G.hom) ≫ pullback.snd p e = _
      rw [Category.assoc, hGover, whiskerRight_snd]
    · have hG0 : IntervalCorrespondence.intervalFace _ 0 ≫ G.hom =
          pullback.fst (pullback.snd p e) _ := by
        simpa only [IntervalCorrespondence.sourceInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using G.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ i₀.inv ▷ _ ≫ G.hom =
        i₀.inv ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG0]
    · have hG1 : IntervalCorrespondence.intervalFace _ 1 ≫ G.hom =
          (i₀.hom ≫ g ≫ i₁.inv) ≫ pullback.fst (pullback.snd p e) _ := by
        simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
          Category.id_comp] using G.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ i₀.inv ▷ _ ≫ G.hom =
        g ≫ i₁.inv ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hG1]
      change i₀.inv ≫ (i₀.hom ≫ g ≫ i₁.inv) ≫ pullback.fst (pullback.snd p e) _ = _
      rw [← Category.assoc i₀.inv, ← Category.assoc i₀.inv, Iso.inv_hom_id, Category.id_comp,
        Category.assoc]
    · rw [← Category.assoc, intervalEdge_naturality_local]
      exact hG _

/-- Let `χ : Sᵒᵖ ⟶ Cat∞` classify a large Cartesian fibration `p : X ⟶ S` (via
`oppositeOfClassifier χ`), and let `F` be the functor assigned by `χ` to `opEdgeMap e`. Then every
pullback functor of `p` along `e` is equivalent to the universe lift of `F`. -/
theorem ClassifiesLargeCartesianFibration.areEquivalentFunctors_edge
    {X S : SSet.{v + 1}} {p : X ⟶ S} {χ : S.op ⟶ catInfinity.{v}}
    (hχ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ))
    (e : (Δ[1] : SSet.{v + 1}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    {C D : SmallQuasicategory.{v}} {F : C.1 ⟶ D.1}
    (hF : opEdgeMap e ≫ χ = catInfinityEdgeOf F) :
    AreEquivalentFunctors g ((SSet.uliftFunctor.{v + 1, v}).map F) := by
  let qAmb := ambientUniversalProjection.{v}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{v}
  have hpEdge : IsCartesianFibration (pullback.snd p e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1
  have hqPb : IsCartesianFibration (pullback.snd qAmb (oppositeOfClassifier χ)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb
  have hqEdge : IsCartesianFibration (pullback.snd qAmb (e ≫ oppositeOfClassifier χ)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb
  let : InnerFibration p := hχ.1.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback qAmb (edgeEndpointPoint (e ≫ oppositeOfClassifier χ) 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (edgeEndpointPoint (e ≫ oppositeOfClassifier χ) 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
  let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
  let : (correspondenceFiber (pullback.snd qAmb (e ≫ oppositeOfClassifier χ)) 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (pullback.snd qAmb (e ≫ oppositeOfClassifier χ)) _)
  let : (correspondenceFiber (pullback.snd qAmb (e ≫ oppositeOfClassifier χ)) 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (pullback.snd qAmb (e ≫ oppositeOfClassifier χ)) _)
  -- Step 1: equivalence over `Δ[1]` between `pullback.snd p e` and `pullback.snd qAmb (e ≫ opp χ)`
  have heqEdge : CartesianFibrationsEquivalent (pullback.snd p e)
      (pullback.snd qAmb (e ≫ oppositeOfClassifier χ)) :=
    (hχ.2.pullback_snd hχ.1 hqPb e).trans
      (.of_iso (pullbackLeftPullbackSndIso qAmb (oppositeOfClassifier χ) e)
        (pullbackLeftPullbackSndIso_hom_snd qAmb (oppositeOfClassifier χ) e))
  -- Step 2: pick an associated right `gUniv` of `qAmb` along `e ≫ oppositeOfClassifier χ`
  obtain ⟨gUniv, hgUniv⟩ :=
    (IntervalCorrespondence.ofEdge qAmb (e ≫ oppositeOfClassifier χ)).exists_isAssociatedRight hqEdge
  have hStrict : AreEquivalentFunctors
      ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom ≫ g ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv)
      ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ oppositeOfClassifier χ) 1).hom ≫
        gUniv ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ oppositeOfClassifier χ) 0).inv) :=
    areEquivalentFunctors_associatedRight_of_cartesianFibrationsEquivalent hpEdge hqEdge heqEdge
      ((isAssociatedRight_ofEdge_iff_strictSection p e g).1 hg)
      ((isAssociatedRight_ofEdge_iff_strictSection qAmb _ gUniv).1 hgUniv)
  have hggUniv : AreEquivalentFunctors g gUniv := by
    have h1 : AreEquivalentFunctors g
        ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom ≫ g ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv) :=
      .of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).symm
        (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).symm (by simp)
    have h2 : AreEquivalentFunctors
        ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ oppositeOfClassifier χ) 1).hom ≫
          gUniv ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ oppositeOfClassifier χ) 0).inv)
        gUniv :=
      .of_iso (SimplicialCorrespondence.edgeEndpointFiberIso qAmb _ 1)
        (SimplicialCorrespondence.edgeEndpointFiberIso qAmb _ 0) (by simp)
    exact h1.trans (hStrict.trans h2)
  -- Step 3: relate `gUniv` to `ambientOppositeEdgeFunctor (e ≫ oppositeOfClassifier χ)`
  obtain ⟨u₁, u₀, hu₁, hu₀, hHomUniv⟩ :=
    ambientUniversalEdgePullback_areHomotopic (e ≫ oppositeOfClassifier χ) gUniv hgUniv
  let E := e ≫ oppositeOfClassifier χ
  let : (ambientOppositeEdgeSource E).1.Quasicategory := (ambientOppositeEdgeSource E).2
  let : (ambientOppositeEdgeTarget E).1.Quasicategory := (ambientOppositeEdgeTarget E).2
  let : ((SSet.uliftFunctor.{v + 1, v}).obj (ambientOppositeEdgeSource E).1).Quasicategory :=
    (quasicategory_ulift_iff _).2 (ambientOppositeEdgeSource E).2
  let : ((SSet.uliftFunctor.{v + 1, v}).obj (ambientOppositeEdgeTarget E).1).Quasicategory :=
    (quasicategory_ulift_iff _).2 (ambientOppositeEdgeTarget E).2
  have hUnivAmb : AreEquivalentFunctors
      ((SSet.uliftFunctor.{v + 1, v}).map (ambientOppositeEdgeFunctor E)) gUniv :=
    ⟨u₁, u₀, hu₁, hu₀, hHomUniv.symm⟩
  -- Step 4: identify `ambientOppositeEdgeFunctor E` with `F`
  have hEeq : E = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf F) ≫
      catInfinity.oppositeIso.hom := by
    have hop : opEdgeMap (opEdgeMap e) = e ≫ opFunctorCompOpFunctorIso.inv.app S := by
      have h1 : (stdSimplex.opIso.{v + 1} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
          opFunctorCompOpFunctorIso.inv.app Δ[1] := by
        ext ⟨⟨n⟩⟩ x
        apply stdSimplex.ext
        intro i
        change ((x : (Δ[1] : SSet.{v + 1}) _⦋n⦌) i.rev.rev).rev.rev = (x : (Δ[1] : SSet.{v + 1}) _⦋n⦌) i
        rw [Fin.rev_rev, Fin.rev_rev]
      rw [opEdgeMap, opEdgeMap, Functor.map_comp, ← Category.assoc, h1]
      exact (opFunctorCompOpFunctorIso.inv.naturality e).symm
    dsimp only [E, oppositeOfClassifier]
    rw [← Category.assoc, ← hop, opEdgeMap, Category.assoc, ← Functor.map_comp_assoc, hF]
  have hAmbF : AreEquivalentFunctors (ambientOppositeEdgeFunctor E) F := by
    rw [hEeq]
    exact areEquivalentFunctors_ambientOppositeEdgeFunctor F
  let : D.1.Quasicategory := D.2
  exact hggUniv.trans (hUnivAmb.symm.trans hAmbF.ulift)

/-- Helper: associated left functor of `p` along `e` corresponds to associated right functor of
`pᵒᵖ` along `opEdgeMap e`. -/
private theorem exists_isAssociatedRight_op_local {X S : SSet.{v}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
    ∃ g' : pullback (opFunctor.map p) (edgeEndpointPoint (opEdgeMap e) 1) ⟶
        pullback (opFunctor.map p) (edgeEndpointPoint (opEdgeMap e) 0),
      (IntervalCorrespondence.ofEdge (opFunctor.map p) (opEdgeMap e)).IsAssociatedRight g' ∧
        AreEquivalentFunctors g' (opFunctor.map g) := by
  let : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor
  let M := IntervalCorrespondence.ofEdge p e
  let M' := IntervalCorrespondence.ofEdge (opFunctor.map p) (opEdgeMap e)
  let pb : IsPullback (opFunctor.map (pullback.fst p e))
      (opFunctor.map (pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
      (opFunctor.map p) (opEdgeMap e) :=
    ((IsPullback.of_hasPullback p e).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [opEdgeMap])
  have hIsoM₀ : IsIso M.opposite.source :=
    IsIso.comp_isIso' (Functor.map_isIso opFunctor
      (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv)
      (IntervalCorrespondence.oppositeFiberIso M.projection 1).isIso_hom
  have hIsoM₁ : IsIso M.opposite.target :=
    IsIso.comp_isIso' (Functor.map_isIso opFunctor
      (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv)
      (IntervalCorrespondence.oppositeFiberIso M.projection 0).isIso_hom
  have hIsoM'₀ : IsIso M'.source := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 0).isIso_inv
  have hIsoM'₁ : IsIso M'.target := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 1).isIso_inv
  let φ : M.opposite.total ≅ M'.total := pb.isoPullback
  have hφ : φ.hom ≫ M'.projection = M.opposite.projection := pb.isoPullback_hom_snd
  have hφ' : φ.inv ≫ M.opposite.projection = M'.projection := by rw [Iso.inv_comp_eq, hφ]
  let fib (i : Fin 2) : correspondenceFiber M.opposite.projection i ≅
      correspondenceFiber M'.projection i :=
    asIso (pullback.map _ _ _ _ φ.hom (𝟙 _) (𝟙 _) (by simp [hφ]) (by simp))
  have hfib (i : Fin 2) : (fib i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.hom :=
    pullback.lift_fst _ _ _
  let c := asIso M.opposite.source ≪≫ fib 0 ≪≫ (asIso M'.source).symm
  let d := asIso M.opposite.target ≪≫ fib 1 ≪≫ (asIso M'.target).symm
  have hc : c.hom ≫ M'.sourceInclusion = M.opposite.sourceInclusion ≫ φ.hom := by
    dsimp only [c, IntervalCorrespondence.sourceInclusion]
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
    rw [IsIso.inv_hom_id_assoc, hfib]
  have hd : d.hom ≫ M'.targetInclusion = M.opposite.targetInclusion ≫ φ.hom := by
    dsimp only [d, IntervalCorrespondence.targetInclusion]
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
    rw [IsIso.inv_hom_id_assoc, hfib]
  obtain ⟨G, hG⟩ := (M.isAssociatedRight_opposite_iff g).2 hg
  refine ⟨d.inv ≫ opFunctor.map g ≫ c.hom, ⟨⟨d.inv ▷ _ ≫ G.hom ≫ φ.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩,
    .of_iso d.symm c.symm (by simp)⟩
  · rw [Category.assoc, Category.assoc, hφ, G.over, whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, ← Category.assoc _ G.hom,
      G.atSource]
    change d.inv ≫ (opFunctor.map g ≫ M.opposite.sourceInclusion) ≫ φ.hom =
      (d.inv ≫ opFunctor.map g ≫ c.hom) ≫ M'.sourceInclusion
    simp only [Category.assoc, hc]
  · rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, ← Category.assoc _ G.hom,
      G.atTarget, ← hd, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, intervalEdge_naturality_local, ← Category.assoc]
    have pb' : IsPullback φ.inv M'.projection M.opposite.projection (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ']⟩
    apply isCartesianEdge_of_isPullback pb'
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hG _

/-- Let `χ : S ⟶ Cat∞` classify a large coCartesian fibration `p : X ⟶ S`, and let `F` be the
functor assigned by `χ` to `e`. Then every pushforward functor of `p` along `e` is equivalent to
the universe lift of `F`. -/
theorem ClassifiesLargeCocartesianFibration.areEquivalentFunctors_edge
    {X S : SSet.{v + 1}} {p : X ⟶ S} {χ : S ⟶ catInfinity.{v}}
    (hχ : ClassifiesLargeCocartesianFibration p χ)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g)
    {C D : SmallQuasicategory.{v}} {F : C.1 ⟶ D.1}
    (hF : e ≫ χ = catInfinityEdgeOf F) :
    AreEquivalentFunctors g ((SSet.uliftFunctor.{v + 1, v}).map F) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : ((SSet.uliftFunctor.{v + 1, v}).obj C.1).Quasicategory := (quasicategory_ulift_iff _).2 C.2
  let : ((SSet.uliftFunctor.{v + 1, v}).obj D.1).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have hp' : InnerFibration (opFunctor.map p) := hχ.2.1.innerFibration
  have (t : (Δ[0] : SSet.{v + 1}) ⟶ S) : (pullback p t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p t)
  have (t : (Δ[0] : SSet.{v + 1}) ⟶ S.op) : (pullback (opFunctor.map p) t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ t)
  have (A : SSet.{v + 1}) [A.Quasicategory] : A.op.Quasicategory := quasicategory_op
  obtain ⟨g', hg', hgg'⟩ := exists_isAssociatedRight_op_local p e hg
  -- Rewrite `largeOppositeClassifier χ` as `oppositeOfClassifier χ'` for `χ' : S.op.op ⟶ catInfinity`
  let χ' : S.op.op ⟶ catInfinity.{v} :=
    opFunctorCompOpFunctorIso.hom.app S ≫ χ ≫ catInfinityOpposite
  have hEqLabel : oppositeOfClassifier χ' = largeOppositeClassifier χ := by
    dsimp only [oppositeOfClassifier, largeOppositeClassifier, χ']
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    have hnat : opFunctorCompOpFunctorIso.inv.app S.op ≫
        opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) = 𝟙 S.op := by
      -- Since `opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) = opFunctorCompOpFunctorIso.hom.app S.op`
      exact (opFunctorCompOpFunctorIso.app S.op).inv_hom_id
    rw [hnat, Category.id_comp]
  have hχ' : ClassifiesLargeCartesianFibration (opFunctor.map p) (oppositeOfClassifier χ') :=
    hEqLabel.symm ▸ hχ.2
  obtain ⟨C', D', F', hF'⟩ : ∃ (C' D' : SmallQuasicategory.{v}) (F' : C'.1 ⟶ D'.1),
      e ≫ χ ≫ catInfinityOpposite = catInfinityEdgeOf F' :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hEdge' : opEdgeMap (opEdgeMap e) ≫ χ' = catInfinityEdgeOf F' := by
    dsimp only [χ']
    rw [← Category.assoc]
    have hop : opEdgeMap (opEdgeMap e) ≫ opFunctorCompOpFunctorIso.hom.app S = e := by
      have h1 : (stdSimplex.opIso.{v + 1} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
          opFunctorCompOpFunctorIso.inv.app Δ[1] := by
        ext ⟨⟨n⟩⟩ x
        apply stdSimplex.ext
        intro i
        change ((x : (Δ[1] : SSet.{v + 1}) _⦋n⦌) i.rev.rev).rev.rev = (x : (Δ[1] : SSet.{v + 1}) _⦋n⦌) i
        rw [Fin.rev_rev, Fin.rev_rev]
      have hnat : opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{v + 1}) ≫
          opFunctor.map (opFunctor.map e) = e ≫ opFunctorCompOpFunctorIso.inv.app S :=
        (opFunctorCompOpFunctorIso.inv.naturality e).symm
      rw [opEdgeMap, opEdgeMap, Functor.map_comp, ← Category.assoc, h1, hnat, Category.assoc]
      exact (congrArg (e ≫ ·) (opFunctorCompOpFunctorIso.app S).inv_hom_id).trans (Category.comp_id e)
    rw [hop]
    exact hF'
  have h1 : AreEquivalentFunctors g' ((SSet.uliftFunctor.{v + 1, v}).map F') :=
    hχ'.areEquivalentFunctors_edge (opEdgeMap e) hg' hEdge'
  have hFF' : AreEquivalentFunctors F' (opFunctor.map F) :=
    .of_opposite ((congrArg (· ≫ catInfinityOpposite) hF).symm.trans (by
      rw [Category.assoc]; exact hF'))
  let uliftOpIsoLocal (X : SSet.{v}) :
      (SSet.uliftFunctor.{v + 1, v}).obj X.op ≅ ((SSet.uliftFunctor.{v + 1, v}).obj X).op :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ opObjEquiv.symm (ULift.up (opObjEquiv x.down))
        invFun := fun x ↦ ULift.up (opObjEquiv.symm (opObjEquiv x).down)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)
  have hOpUlift : AreEquivalentFunctors
      ((SSet.uliftFunctor.{v + 1, v}).map (opFunctor.map F))
      (opFunctor.map ((SSet.uliftFunctor.{v + 1, v}).map F)) :=
    .of_iso (uliftOpIsoLocal C.1) (uliftOpIsoLocal D.1) (by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl)
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  let : D.1.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{v + 1, v}).obj C'.1).Quasicategory := (quasicategory_ulift_iff _).2 C'.2
  let : ((SSet.uliftFunctor.{v + 1, v}).obj D'.1).Quasicategory := (quasicategory_ulift_iff _).2 D'.2
  let : ((SSet.uliftFunctor.{v + 1, v}).obj C.1.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  let : ((SSet.uliftFunctor.{v + 1, v}).obj D.1.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  exact .of_op (hgg'.symm.trans (h1.trans (hFF'.ulift.trans hOpUlift)))

/-- **Large-base HTT Proposition 6.3.1.7 (1).** Let `p : X ⟶ S` be a Cartesian fibration in
`SSet.{u + 2}` classified by `χ : Sᵒᵖ ⟶ largeCatInfinity.{u}`. Then `p` is a topos fibration
(`IsToposFibration.{u, u + 2} p`) if and only if `χ` factors through `rTop.{u}`. -/
theorem ClassifiesLargeCartesianFibration.isToposFibration_iff_factorsThrough_rTop
    {X S : SSet.{u + 2}} {p : X ⟶ S} {χ : S.op ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ)) :
    IsToposFibration.{u, u + 2} p ↔ FactorsThroughSubcategory χ rTop.{u} := by
  have hp : InnerFibration p := hχ.1.innerFibration
  have (t : (Δ[0] : SSet.{u + 2}) ⟶ S) : (pullback p t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p t)
  have exists_g (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g :=
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
  have key (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
      SSet.yonedaEquiv (opEdgeMap e ≫ χ) ∈ rTop.{u}.obj (op ⦋1⦌) ↔
        IsInfinityTopos.{u, u + 2} (pullback p (edgeEndpointPoint e 1)) ∧
        IsInfinityTopos.{u, u + 2} (pullback p (edgeEndpointPoint e 0)) ∧
        ∃ L, IsQuasicategoryLeftAdjoint L g ∧ IsLeftExact L := by
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        opEdgeMap e ≫ χ = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hEq := hχ.areEquivalentFunctors_edge e hg hF
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).Quasicategory :=
      (quasicategory_ulift_iff _).2 C.2
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).Quasicategory :=
      (quasicategory_ulift_iff _).2 D.2
    obtain ⟨a, b, ha, hb, -⟩ := id hEq
    rw [hF, mem_rTop_catInfinityEdgeOf_iff,
      ← isInfinityTopos_ulift_iff C.1, ← isInfinityTopos_ulift_iff D.1,
      ← isInfinityTopos_iff_of_categoricalEquivalences ha,
      ← isInfinityTopos_iff_of_categoricalEquivalences hb,
      ← exists_leftExact_leftAdjoint_ulift_iff F, ← hEq.exists_leftExact_leftAdjoint_iff]
  have surj_opEdge : Function.Surjective (opEdgeMap (X := S)) := fun e' ↦ by
    refine ⟨opEdgeMap e' ≫ opFunctorCompOpFunctorIso.hom.app S, ?_⟩
    have h1 : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
        opFunctorCompOpFunctorIso.inv.app Δ[1] := by
      ext ⟨⟨n⟩⟩ x
      apply stdSimplex.ext
      intro i
      change ((x : (Δ[1] : SSet.{u + 2}) _⦋n⦌) i.rev.rev).rev.rev = (x : (Δ[1] : SSet.{u + 2}) _⦋n⦌) i
      rw [Fin.rev_rev, Fin.rev_rev]
    have hnat : opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{u + 2}) ≫
        opFunctor.map (opFunctor.map e') = e' ≫ opFunctorCompOpFunctorIso.inv.app S.op :=
      (opFunctorCompOpFunctorIso.inv.naturality e').symm
    rw [opEdgeMap, Functor.map_comp, ← Category.assoc, opEdgeMap, Functor.map_comp,
      ← Category.assoc, h1, hnat, Category.assoc]
    have hi : opFunctorCompOpFunctorIso.inv.app S.op ≫
        opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) = 𝟙 S.op :=
      (opFunctorCompOpFunctorIso.app S.op).inv_hom_id
    rw [hi, Category.comp_id]
  rw [factorsThrough_rTop_iff_edge]
  constructor
  · intro hTop e'
    obtain ⟨e, rfl⟩ := surj_opEdge e'
    obtain ⟨g, hg⟩ := exists_g e
    refine (key e g hg).2 ⟨?_, ?_, ?_⟩
    · have hs := hTop.fiberTopos (SSet.yonedaEquiv (edgeEndpointPoint e 1))
      rwa [show SSet.const (SSet.yonedaEquiv (edgeEndpointPoint e 1)) = edgeEndpointPoint e 1 from
        (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)] at hs
    · have hs := hTop.fiberTopos (SSet.yonedaEquiv (edgeEndpointPoint e 0))
      rwa [show SSet.const (SSet.yonedaEquiv (edgeEndpointPoint e 0)) = edgeEndpointPoint e 0 from
        (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)] at hs
    · have hcoEdge : IsCocartesianFibration (pullback.snd p e) :=
        isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hTop.isCocartesian
      have hcartEdge : IsCartesianFibration (pullback.snd p e) :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1
      obtain ⟨F, hF⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft hcoEdge
      let A : QuasicategoryAdjunction _ _ :=
        { toIntervalCorrespondence := IntervalCorrespondence.ofEdge p e
          sourceQuasicategory := inferInstance
          targetQuasicategory := inferInstance
          cartesian := hcartEdge
          cocartesian := hcoEdge }
      have hFstrict := (isAssociatedLeft_ofEdge_iff_strictSection p e F).1 hF
      have hLexStrict : IsLeftExact _ := hTop.edgeLeftExact e _ hFstrict
      have hEqF : AreEquivalentFunctors F
          ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).hom ≫ F ≫
            (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv) :=
        .of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).symm
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).symm (by simp)
      let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      exact ⟨F, ⟨A, hF, hg⟩, hEqF.isLeftExact_iff.2 hLexStrict⟩
  · intro hFac
    have hEdge : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
        ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g ∧
          ∃ L, IsQuasicategoryLeftAdjoint L g ∧ IsLeftExact L := fun e ↦ by
      obtain ⟨g, hg⟩ := exists_g e
      exact ⟨g, hg, ((key e g hg).1 (hFac (opEdgeMap e))).2.2⟩
    have hCo : IsCocartesianFibration p :=
      hχ.1.isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint.2 fun e ↦ by
        obtain ⟨g, hg, L, hAdj, -⟩ := hEdge e
        exact ⟨g, hg, L, hAdj⟩
    refine ⟨hχ.1, hCo, fun s ↦ ?_, fun e F hF ↦ ?_⟩
    · obtain ⟨g, hg⟩ := exists_g (SSet.const s)
      have h0 := ((key (SSet.const s) g hg).1 (hFac _)).2.1
      rwa [edgeEndpointPoint_zero, SSet.comp_const] at h0
    · obtain ⟨g, hg, L, hAdj, hLex⟩ := hEdge e
      have hcartEdge : IsCartesianFibration (pullback.snd p e) :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1
      have hcoEdge : IsCocartesianFibration (pullback.snd p e) :=
        isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hCo
      let F' := (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ F ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom
      have hF' : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft F' := by
        apply (isAssociatedLeft_ofEdge_iff_strictSection p e F').2
        simpa only [F', Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using hF
      let A₀ : QuasicategoryAdjunction _ _ :=
        { toIntervalCorrespondence := IntervalCorrespondence.ofEdge p e
          sourceQuasicategory := inferInstance
          targetQuasicategory := inferInstance
          cartesian := hcartEdge
          cocartesian := hcoEdge }
      have hAdjF' : IsQuasicategoryLeftAdjoint F' g := ⟨A₀, hF', hg⟩
      have hEq : AreHomotopic L F' := hAdj.areHomotopic_of_commonRightAdjoint hAdjF'
      have hEqFF' : AreEquivalentFunctors L F :=
        (AreEquivalentFunctors.of_areHomotopic hEq).trans
          (.of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).symm
            (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).symm (by
              simp only [Iso.symm_hom, F', Category.assoc, Iso.hom_inv_id, Category.comp_id]))
      let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      exact hEqFF'.isLeftExact_iff.1 hLex

/-- **Large-base HTT Proposition 6.3.1.7 (2).** Let `p : X ⟶ S` be a coCartesian fibration in
`SSet.{u + 2}` classified by `χ : S ⟶ largeCatInfinity.{u}`. Then `p` is a topos fibration
(`IsToposFibration.{u, u + 2} p`) if and only if `χ` factors through `LTop.{u}`. -/
theorem ClassifiesLargeCocartesianFibration.isToposFibration_iff_factorsThrough_LTop
    {X S : SSet.{u + 2}} {p : X ⟶ S} {χ : S ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesLargeCocartesianFibration p χ) :
    IsToposFibration.{u, u + 2} p ↔ FactorsThroughSubcategory χ LTop.{u} := by
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have (t : (Δ[0] : SSet.{u + 2}) ⟶ S) : (pullback p t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p t)
  have exists_g (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g :=
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
  have key (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1))
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
      SSet.yonedaEquiv (e ≫ χ) ∈ LTop.{u}.obj (op ⦋1⦌) ↔
        IsInfinityTopos.{u, u + 2} (pullback p (edgeEndpointPoint e 0)) ∧
        IsInfinityTopos.{u, u + 2} (pullback p (edgeEndpointPoint e 1)) ∧
        PresheafAmbient.PreservesSmallColimits.{u} g ∧ IsLeftExact g := by
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        e ≫ χ = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hEq := hχ.areEquivalentFunctors_edge e hg hF
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).Quasicategory :=
      (quasicategory_ulift_iff _).2 C.2
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).Quasicategory :=
      (quasicategory_ulift_iff _).2 D.2
    obtain ⟨a, b, ha, hb, -⟩ := id hEq
    rw [hF, mem_LTop_catInfinityEdgeOf_iff,
      ← isInfinityTopos_ulift_iff C.1, ← isInfinityTopos_ulift_iff D.1,
      ← isInfinityTopos_iff_of_categoricalEquivalences ha,
      ← isInfinityTopos_iff_of_categoricalEquivalences hb]
    refine and_congr_right fun h0 ↦ and_congr_right fun h1 ↦ ?_
    have hC : IsInfinityTopos.{u, u + 1} C.1 :=
      (isInfinityTopos_ulift_iff C.1).1 ((isInfinityTopos_iff_of_categoricalEquivalences ha).1 h0)
    have hFcol : PresheafAmbient.PreservesSmallColimits.{u} F ↔
        PresheafAmbient.PreservesSmallColimits.{u} g :=
      (preservesSmallColimits_ulift_iff.{u, u + 1} F).symm.trans (hEq.preservesSmallColimits_iff.{u}).symm
    have hFlex : PreservesFiniteLimits F ↔ IsLeftExact g := by
      have h1' : PreservesFiniteLimits F ↔ IsLeftExact F :=
        ⟨fun h ↦ (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).2
          fun K hK c hc ↦ h K c hc,
         fun h K hK c hc ↦ (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).1
          h hK hc⟩
      exact h1'.trans ((isLeftExact_ulift_iff F).symm.trans hEq.isLeftExact_iff.symm)
    exact and_congr hFcol hFlex
  rw [factorsThrough_LTop_iff_edge]
  constructor
  · intro hTop e
    obtain ⟨g, hg⟩ := exists_g e
    refine (key e g hg).2 ⟨?_, ?_, ?_, ?_⟩
    · have hs := hTop.fiberTopos (SSet.yonedaEquiv (edgeEndpointPoint e 0))
      rwa [show SSet.const (SSet.yonedaEquiv (edgeEndpointPoint e 0)) = edgeEndpointPoint e 0 from
        (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)] at hs
    · have hs := hTop.fiberTopos (SSet.yonedaEquiv (edgeEndpointPoint e 1))
      rwa [show SSet.const (SSet.yonedaEquiv (edgeEndpointPoint e 1)) = edgeEndpointPoint e 1 from
        (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)] at hs
    · have hcartEdge : IsCartesianFibration (pullback.snd p e) :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hTop.isCartesian
      have hcoEdge : IsCocartesianFibration (pullback.snd p e) :=
        isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1
      obtain ⟨r, hr⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight hcartEdge
      let A : QuasicategoryAdjunction _ _ :=
        { toIntervalCorrespondence := IntervalCorrespondence.ofEdge p e
          sourceQuasicategory := inferInstance
          targetQuasicategory := inferInstance
          cartesian := hcartEdge
          cocartesian := hcoEdge }
      have hAdj : IsQuasicategoryLeftAdjoint g r := ⟨A, hg, hr⟩
      exact fun {K} _ q hq ↦ hAdj.isColimitDiagram_comp q hq
    · have hLexStrict := hTop.edgeLeftExact e _ ((isAssociatedLeft_ofEdge_iff_strictSection p e g).1 hg)
      have hEqG : AreEquivalentFunctors g
          ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).hom ≫ g ≫
            (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv) :=
        .of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).symm
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).symm (by simp)
      let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      exact hEqG.isLeftExact_iff.2 hLexStrict
  · intro hFac
    have hCart : IsCartesianFibration p := by
      -- Show `opFunctor.map p` is coCartesian (i.e. `p` is Cartesian) via the dual criterion!
      have hOppCo : IsCocartesianFibration (opFunctor.map p) :=
        (hχ.1.isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint).2 fun eOp ↦ by
          let e := opEdgeMap eOp ≫ opFunctorCompOpFunctorIso.hom.app S
          obtain ⟨g, hg⟩ := exists_g e
          have hkg := (key e g hg).1 (hFac e)
          have hP0 := InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hkg.1
          have hP1 := InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hkg.2.1
          obtain ⟨r, hr⟩ := PresentableAdjointFunctor.exists_rightAdjoint_of_preservesSmallColimits_inAmbient.{u, u + 2}
            g hP0 hP1 hkg.2.2.1
          obtain ⟨g', hg', hgg'⟩ := exists_isAssociatedRight_op_local p e hg
          -- Wait: `opEdgeMap e = eOp`, so `g'` is associated right to `opFunctor.map p` along `eOp`!
          have hopEq : opEdgeMap e = eOp := by
            have h1 : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
                opFunctorCompOpFunctorIso.inv.app Δ[1] := by
              ext ⟨⟨n⟩⟩ x
              apply stdSimplex.ext
              intro i
              change ((x : (Δ[1] : SSet.{u + 2}) _⦋n⦌) i.rev.rev).rev.rev = (x : (Δ[1] : SSet.{u + 2}) _⦋n⦌) i
              rw [Fin.rev_rev, Fin.rev_rev]
            have hnat : opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{u + 2}) ≫
                opFunctor.map (opFunctor.map eOp) = eOp ≫ opFunctorCompOpFunctorIso.inv.app S.op :=
              (opFunctorCompOpFunctorIso.inv.naturality eOp).symm
            dsimp only [e]
            rw [opEdgeMap, Functor.map_comp, ← Category.assoc, opEdgeMap, Functor.map_comp,
              ← Category.assoc, h1, hnat, Category.assoc]
            have hi : opFunctorCompOpFunctorIso.inv.app S.op ≫
                opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) = 𝟙 S.op :=
              (opFunctorCompOpFunctorIso.app S.op).inv_hom_id
            rw [hi, Category.comp_id]
          let : (pullback p (edgeEndpointPoint e 0)).op.Quasicategory := quasicategory_op
          let : (pullback p (edgeEndpointPoint e 1)).op.Quasicategory := quasicategory_op
          let : InnerFibration (opFunctor.map p) := hχ.1.innerFibration
          let : (pullback (opFunctor.map p) (edgeEndpointPoint (opEdgeMap e) 1)).Quasicategory :=
            quasicategory_of_innerFibration (pullback.snd _ _)
          let : (pullback (opFunctor.map p) (edgeEndpointPoint (opEdgeMap e) 0)).Quasicategory :=
            quasicategory_of_innerFibration (pullback.snd _ _)
          have hAdjOp : IsQuasicategoryLeftAdjoint (opFunctor.map r) (opFunctor.map g) := hr.op
          have hAdjG' : ∃ L', IsQuasicategoryLeftAdjoint L' g' := by
            obtain ⟨c, d, hc, hd, hcd⟩ := hgg'.symm
            obtain ⟨c', hc1, hc2⟩ := (categoricalEquivalences_iff_exists_inverse c).1 hc
            obtain ⟨d', hd1, hd2⟩ := (categoricalEquivalences_iff_exists_inverse d).1 hd
            have hAdjC : IsQuasicategoryLeftAdjoint c c' :=
              isQuasicategoryLeftAdjoint_of_areHomotopic_id
                ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hc1)
                ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hc2)
            have hAdjD : IsQuasicategoryLeftAdjoint d' d :=
              isQuasicategoryLeftAdjoint_of_areHomotopic_id
                ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hd2)
                ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hd1)
            have hAC := isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjD
              (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjOp hAdjC)
            have hc2' : AreHomotopic (c' ≫ c) (𝟙 _) :=
              (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hc2
            have hcomp : AreHomotopic (c' ≫ opFunctor.map g ≫ d) g' := by
              refine (hcd.comp_left c').trans ?_
              simpa only [Category.assoc, Category.id_comp] using hc2'.comp_right g'
            obtain ⟨M', hM'L, hM'R⟩ := hAC
            exact ⟨_, M', hM'L, (M'.toIntervalCorrespondence.isAssociatedRight_iff_areHomotopic
              M'.cartesian hM'R).2 hcomp.symm⟩
          have hRes : ∀ (e' : (Δ[1] : SSet.{u + 2}) ⟶ S.op), opEdgeMap e = e' →
              ∃ g'', (IntervalCorrespondence.ofEdge (opFunctor.map p) e').IsAssociatedRight g'' ∧
                ∃ f, IsQuasicategoryLeftAdjoint f g'' := by
            rintro _ rfl
            exact ⟨g', hg', hAdjG'⟩
          exact hRes eOp hopEq
      -- Transfer `IsCartesianFibration (opFunctor.map (opFunctor.map p))` back to `p`
      have hnat : opFunctor.map (opFunctor.map p) ≫ opFunctorCompOpFunctorIso.hom.app S =
          opFunctorCompOpFunctorIso.hom.app X ≫ p := opFunctorCompOpFunctorIso.hom.naturality p
      have h1 := isCartesianFibration_comp
        (isCartesianFibration_of_isIso (opFunctorCompOpFunctorIso.inv.app X))
        (isCartesianFibration_comp hOppCo
          (isCartesianFibration_of_isIso (opFunctorCompOpFunctorIso.hom.app S)))
      rwa [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] at h1
    refine ⟨hCart, hχ.1, fun s ↦ ?_, fun e F hF ↦ ?_⟩
    · obtain ⟨g, hg⟩ := exists_g (SSet.const s)
      have h0 := ((key (SSet.const s) g hg).1 (hFac _)).1
      rwa [edgeEndpointPoint_zero, SSet.comp_const] at h0
    · let F' := (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ F ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom
      have hF' : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft F' := by
        apply (isAssociatedLeft_ofEdge_iff_strictSection p e F').2
        simpa only [F', Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using hF
      have hLexF' := ((key e F' hF').1 (hFac e)).2.2.2
      have hEqFF' : AreEquivalentFunctors F' F :=
        .of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).symm
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).symm (by
            simp only [Iso.symm_hom, F', Category.assoc, Iso.hom_inv_id, Category.comp_id])
      let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)
      exact hEqFF'.isLeftExact_iff.1 hLexF'

/-- Existence of a large coCartesian classifier for a coCartesian fibration with essentially
small fibers. -/
theorem exists_classifiesLargeCocartesianFibration_iff {X S : SSet.{v + 1}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) :
    (∃ χ : S ⟶ catInfinity.{v}, ClassifiesLargeCocartesianFibration p χ) ↔
      ∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, IsEssentiallySmallQuasicategory.{v} (pullback p s) := by
  have hFibOp (s : (Δ[0] : SSet.{v + 1}) ⟶ S) :
      IsEssentiallySmallQuasicategory.{v} (pullback p s) ↔
        IsEssentiallySmallQuasicategory.{v}
          (pullback (opFunctor.map p) ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s)) := by
    let : opFunctor.{v + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
    let pb : IsPullback (opFunctor.map (pullback.fst p s))
        (opFunctor.map (pullback.snd p s) ≫ (stdSimplex.opIso ⦋0⦌).hom)
        (opFunctor.map p) ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s) :=
      ((IsPullback.of_hasPullback p s).map opFunctor).of_iso
        (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    let eIso := pb.isoPullback
    rw [isEssentiallySmallQuasicategory_iff_exists_ulift, isEssentiallySmallQuasicategory_iff_exists_ulift]
    constructor
    · rintro ⟨Q, f, hf⟩
      refine ⟨oppositeQuasicategory Q, (uliftOpIso.{v, v + 1} Q.1).inv ≫ opFunctor.map f ≫ eIso.hom, ?_⟩
      exact .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _
          ((SSet.categoricalEquivalences_op_iff _).2 hf.categoricalEquivalences)
          (categoricalEquivalences.of_isIso _)))
    · rintro ⟨Q, f, hf⟩
      let g : ((SSet.uliftFunctor.{v + 1, v}).obj Q.1.op) ⟶ pullback p s :=
        (uliftOpIso.{v, v + 1} Q.1).inv ≫ opFunctor.map (f ≫ eIso.inv) ≫
          opFunctorCompOpFunctorIso.hom.app (pullback p s)
      refine ⟨oppositeQuasicategory Q, g, ?_⟩
      exact .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _
          ((SSet.categoricalEquivalences_op_iff _).2
            (categoricalEquivalences.comp_mem _ _ hf.categoricalEquivalences
              (categoricalEquivalences.of_isIso _)))
          (categoricalEquivalences.of_isIso _)))
  have surj_pt : Function.Surjective (fun s : (Δ[0] : SSet.{v + 1}) ⟶ S ↦
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s) := fun t ↦ by
    refine ⟨(stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map t ≫ opFunctorCompOpFunctorIso.hom.app S, ?_⟩
    have h0 : (stdSimplex.opIso.{v + 1} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋0⦌).inv =
        opFunctorCompOpFunctorIso.inv.app Δ[0] := by
      ext ⟨⟨n⟩⟩ x; apply stdSimplex.ext; intro i
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have hnat : opFunctorCompOpFunctorIso.inv.app (Δ[0] : SSet.{v + 1}) ≫
        opFunctor.map (opFunctor.map t) = t ≫ opFunctorCompOpFunctorIso.inv.app S.op :=
      (opFunctorCompOpFunctorIso.inv.naturality t).symm
    change (stdSimplex.opIso.{v + 1} ⦋0⦌).inv ≫
      opFunctor.map ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map t ≫
        opFunctorCompOpFunctorIso.hom.app S) = t
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, h0, hnat,
      Category.assoc]
    have hi : opFunctorCompOpFunctorIso.inv.app S.op ≫
        opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) = 𝟙 S.op :=
      (opFunctorCompOpFunctorIso.app S.op).inv_hom_id
    rw [hi, Category.comp_id]
  constructor
  · rintro ⟨χ, -, hχ⟩ s
    have h := (exists_classifiesLargeCartesianFibration_iff hp).1 ⟨_, hχ⟩
      ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s)
    exact (hFibOp s).2 h
  · intro h
    obtain ⟨ψ, hψ⟩ := (exists_classifiesLargeCartesianFibration_iff hp).2 fun t ↦ by
      obtain ⟨s, rfl⟩ := surj_pt t
      exact (hFibOp s).1 (h s)
    obtain ⟨χ, hχ⟩ := exists_areHomotopic_largeOppositeClassifier ψ
    exact ⟨χ, hp, hψ.of_areHomotopic hχ⟩

end LargeToposClassification

/-! ### Section 5: Canonical Natural Bijection `[S, LTop] ≃ [Sᵒᵖ, RTop]` (HTT Corollary 6.3.1.8) -/

section CanonicalBijection

open ProperGeometricMorphisms

/-- Equivalence classes of objects of the functor ∞-category `Fun(K, C)` (denoted `[K, C]` in
HTT Corollary 6.3.1.8). -/
abbrev FunctorIsoClasses (K C : SSet.{v}) :=
  (hoFunctor ⋙ isomorphismClasses).obj ((ihom K).obj C)

/-- The canonical topos fibration over `S : SSet.{u + 2}` classified as a coCartesian fibration
by `f : S ⟶ LTop.{u}`. -/
@[expose] def lTopClassifiedProjection {S : SSet.{u + 2}} (f : S ⟶ (LTop.{u} : SSet.{u + 2})) :
    (pullback ambientUniversalProjection.{u + 1}.hom
      (largeOppositeClassifier (f ≫ LTop.{u}.ι))).op ⟶ S :=
  opFunctor.map (pullback.snd ambientUniversalProjection.{u + 1}.hom
    (largeOppositeClassifier (f ≫ LTop.{u}.ι))) ≫ opFunctorCompOpFunctorIso.hom.app S

/-- The canonical topos fibration over `S : SSet.{u + 2}` classified as a Cartesian fibration by
`g : S.op ⟶ rTop.{u}`. -/
@[expose] def rTopClassifiedProjection {S : SSet.{u + 2}}
    (g : S.op ⟶ (rTop.{u} : SSet.{u + 2})) :
    pullback ambientUniversalProjection.{u + 1}.hom
      (oppositeOfClassifier (g ≫ rTop.{u}.ι)) ⟶ S :=
  pullback.snd ambientUniversalProjection.{u + 1}.hom (oppositeOfClassifier (g ≫ rTop.{u}.ι))

private theorem op_lTopClassifiedProjection_equivalent {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) :
    CartesianFibrationsEquivalent (opFunctor.map (lTopClassifiedProjection f))
      (pullback.snd ambientUniversalProjection.{u + 1}.hom
        (largeOppositeClassifier (f ≫ LTop.{u}.ι))) := by
  let q := pullback.snd ambientUniversalProjection.{u + 1}.hom
    (largeOppositeClassifier (f ≫ LTop.{u}.ι))
  let Y := pullback ambientUniversalProjection.{u + 1}.hom
    (largeOppositeClassifier (f ≫ LTop.{u}.ι))
  have hq : IsCartesianFibration q := isCartesianFibration_ambientPullback _
  have hnat : opFunctor.map (opFunctor.map q) ≫ opFunctorCompOpFunctorIso.hom.app S.op =
      opFunctorCompOpFunctorIso.hom.app Y ≫ q := opFunctorCompOpFunctorIso.hom.naturality q
  refine .of_iso (opFunctorCompOpFunctorIso.app Y) ?_
  change opFunctorCompOpFunctorIso.hom.app Y ≫ q = opFunctor.map (opFunctor.map q ≫
    opFunctorCompOpFunctorIso.hom.app S)
  rw [Functor.map_comp, ← hnat]
  rfl

/-- `lTopClassifiedProjection f` is classified as a coCartesian fibration by `f ≫ LTop.ι`. -/
theorem classifiesLargeCocartesianFibration_lTopClassifiedProjection {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) :
    ClassifiesLargeCocartesianFibration (lTopClassifiedProjection f) (f ≫ LTop.{u}.ι) := by
  let q := pullback.snd ambientUniversalProjection.{u + 1}.hom
    (largeOppositeClassifier (f ≫ LTop.{u}.ι))
  let Y := pullback ambientUniversalProjection.{u + 1}.hom
    (largeOppositeClassifier (f ≫ LTop.{u}.ι))
  have hq : IsCartesianFibration q := isCartesianFibration_ambientPullback _
  have hCo : IsCocartesianFibration (lTopClassifiedProjection f) := by
    change IsCartesianFibration (opFunctor.map (opFunctor.map q ≫ opFunctorCompOpFunctorIso.hom.app S))
    rw [Functor.map_comp]
    have hnat : opFunctor.map (opFunctor.map q) ≫ opFunctorCompOpFunctorIso.hom.app S.op =
        opFunctorCompOpFunctorIso.hom.app Y ≫ q := opFunctorCompOpFunctorIso.hom.naturality q
    have h1 : opFunctor.map (opFunctor.map q) ≫ opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) =
        opFunctorCompOpFunctorIso.hom.app Y ≫ q := hnat
    rw [h1]
    exact isCartesianFibration_comp
      (isCartesianFibration_of_isIso (opFunctorCompOpFunctorIso.hom.app Y)) hq
  exact ⟨hCo, hCo, op_lTopClassifiedProjection_equivalent f⟩

/-- `lTopClassifiedProjection f` is a topos fibration in `SSet.{u + 2}` with essentially
`(u + 1)`-small fibers. -/
theorem isToposFibration_lTopClassifiedProjection {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) :
    IsToposFibration.{u, u + 2} (lTopClassifiedProjection f) :=
  (classifiesLargeCocartesianFibration_lTopClassifiedProjection f).isToposFibration_iff_factorsThrough_LTop.2
    ⟨f, rfl⟩

/-- `rTopClassifiedProjection g` is classified as a Cartesian fibration by `g ≫ rTop.ι`. -/
theorem classifiesLargeCartesianFibration_rTopClassifiedProjection {S : SSet.{u + 2}}
    (g : S.op ⟶ (rTop.{u} : SSet.{u + 2})) :
    ClassifiesLargeCartesianFibration (rTopClassifiedProjection g)
      (oppositeOfClassifier (g ≫ rTop.{u}.ι)) :=
  ⟨isCartesianFibration_ambientPullback _, .refl _⟩

/-- `rTopClassifiedProjection g` is a topos fibration in `SSet.{u + 2}` with essentially
`(u + 1)`-small fibers. -/
theorem isToposFibration_rTopClassifiedProjection {S : SSet.{u + 2}}
    (g : S.op ⟶ (rTop.{u} : SSet.{u + 2})) :
    IsToposFibration.{u, u + 2} (rTopClassifiedProjection g) :=
  (classifiesLargeCartesianFibration_rTopClassifiedProjection g).isToposFibration_iff_factorsThrough_rTop.2
    ⟨g, rfl⟩

/-- Two classifying functors `f : S ⟶ LTop.{u}` and `g : Sᵒᵖ ⟶ rTop.{u}` classify the same
topos fibration over `S` (up to equivalence of Cartesian/coCartesian fibrations over `S`). -/
@[expose] def ClassifiesSameToposFibration {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) (g : S.op ⟶ (rTop.{u} : SSet.{u + 2})) : Prop :=
  CartesianFibrationsEquivalent (lTopClassifiedProjection f) (rTopClassifiedProjection g)

/-- `f : S ⟶ LTop.{u}` and `g : Sᵒᵖ ⟶ rTop.{u}` satisfy `ClassifiesSameToposFibration f g` iff
there exists a single topos fibration `p : X ⟶ S` simultaneously classified by `f` (as a
coCartesian fibration) and by `g` (as a Cartesian fibration). -/
theorem classifiesSameToposFibration_iff_exists_toposFibration {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) (g : S.op ⟶ (rTop.{u} : SSet.{u + 2})) :
    ClassifiesSameToposFibration f g ↔
      ∃ (X : SSet.{u + 2}) (p : X ⟶ S),
        IsToposFibration.{u, u + 2} p ∧
        ClassifiesLargeCocartesianFibration p (f ≫ LTop.{u}.ι) ∧
        ClassifiesLargeCartesianFibration p (oppositeOfClassifier (g ≫ rTop.{u}.ι)) := by
  constructor
  · intro h
    refine ⟨_, lTopClassifiedProjection f, isToposFibration_lTopClassifiedProjection f,
      classifiesLargeCocartesianFibration_lTopClassifiedProjection f,
      (isToposFibration_lTopClassifiedProjection f).isCartesian, h⟩
  · rintro ⟨X, p, hp, hCo, hCart⟩
    have hL := isToposFibration_lTopClassifiedProjection f
    have hR := isToposFibration_rTopClassifiedProjection g
    have hOpEquiv : CartesianFibrationsEquivalent (opFunctor.map (lTopClassifiedProjection f))
        (opFunctor.map p) :=
      (op_lTopClassifiedProjection_equivalent f).trans
        (hCo.2.2.symm hCo.2.1 (isCartesianFibration_ambientPullback _))
    have hLP : CartesianFibrationsEquivalent (lTopClassifiedProjection f) p :=
      (cartesianFibrationsEquivalent_op_iff hL.isCartesian hL.isCocartesian
        hp.isCartesian hp.isCocartesian).2 hOpEquiv
    exact hLP.trans hCart.2

/-- Every `f : S ⟶ LTop.{u}` classifies the same topos fibration as some `g : Sᵒᵖ ⟶ rTop.{u}`. -/
theorem exists_rTop_classifiesSameToposFibration {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) :
    ∃ g : S.op ⟶ (rTop.{u} : SSet.{u + 2}), ClassifiesSameToposFibration f g := by
  have hL := isToposFibration_lTopClassifiedProjection f
  have hSmall : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ S,
      IsEssentiallySmallQuasicategory.{u + 1} (pullback (lTopClassifiedProjection f) s) :=
    (exists_classifiesLargeCocartesianFibration_iff hL.isCocartesian).1
      ⟨_, classifiesLargeCocartesianFibration_lTopClassifiedProjection f⟩
  obtain ⟨ψ, hψ⟩ := (exists_classifiesLargeCartesianFibration_iff hL.isCartesian).2 hSmall
  obtain ⟨χ, rfl⟩ := exists_eq_oppositeOfClassifier ψ
  obtain ⟨g, rfl⟩ := hψ.isToposFibration_iff_factorsThrough_rTop.1 hL
  exact ⟨g, hψ.2⟩

/-- Every `g : Sᵒᵖ ⟶ rTop.{u}` classifies the same topos fibration as some `f : S ⟶ LTop.{u}`. -/
theorem exists_lTop_classifiesSameToposFibration {S : SSet.{u + 2}}
    (g : S.op ⟶ (rTop.{u} : SSet.{u + 2})) :
    ∃ f : S ⟶ (LTop.{u} : SSet.{u + 2}), ClassifiesSameToposFibration f g := by
  have hR := isToposFibration_rTopClassifiedProjection g
  have hSmall : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ S,
      IsEssentiallySmallQuasicategory.{u + 1} (pullback (rTopClassifiedProjection g) s) :=
    (exists_classifiesLargeCartesianFibration_iff hR.isCartesian).1
      ⟨_, classifiesLargeCartesianFibration_rTopClassifiedProjection g⟩
  obtain ⟨χ, hχ⟩ := (exists_classifiesLargeCocartesianFibration_iff hR.isCocartesian).2 hSmall
  obtain ⟨f, rfl⟩ := hχ.isToposFibration_iff_factorsThrough_LTop.1 hR
  exact ⟨f, (classifiesSameToposFibration_iff_exists_toposFibration f g).2
    ⟨_, rTopClassifiedProjection g, hR, hχ,
      classifiesLargeCartesianFibration_rTopClassifiedProjection g⟩⟩

/-- `ClassifiesSameToposFibration` is invariant under homotopy on both sides and is functional and
injective up to homotopy. -/
theorem classifiesSameToposFibration_iff_of_areHomotopic {S : SSet.{u + 2}}
    {f₀ f₁ : S ⟶ (LTop.{u} : SSet.{u + 2})} {g₀ g₁ : S.op ⟶ (rTop.{u} : SSet.{u + 2})}
    (hf : AreHomotopic f₀ f₁) (hg : AreHomotopic g₀ g₁) :
    ClassifiesSameToposFibration f₀ g₀ ↔ ClassifiesSameToposFibration f₁ g₁ := by
  have hL0 := isToposFibration_lTopClassifiedProjection f₀
  have hL1 := isToposFibration_lTopClassifiedProjection f₁
  have hR0 := isToposFibration_rTopClassifiedProjection g₀
  have hR1 := isToposFibration_rTopClassifiedProjection g₁
  have hfOp : CartesianFibrationsEquivalent (opFunctor.map (lTopClassifiedProjection f₀))
      (opFunctor.map (lTopClassifiedProjection f₁)) :=
    (op_lTopClassifiedProjection_equivalent f₀).trans
      (((areHomotopic_iff_pullbacks_equivalent _ _).1
        (areHomotopic_largeOppositeClassifier_iff.2 (hf.comp_right LTop.{u}.ι))).trans
        ((op_lTopClassifiedProjection_equivalent f₁).symm hL1.isCocartesian
          (isCartesianFibration_ambientPullback _)))
  have hfEquiv : CartesianFibrationsEquivalent (lTopClassifiedProjection f₀)
      (lTopClassifiedProjection f₁) :=
    (cartesianFibrationsEquivalent_op_iff hL0.isCartesian hL0.isCocartesian
      hL1.isCartesian hL1.isCocartesian).2 hfOp
  have hgEquiv : CartesianFibrationsEquivalent (rTopClassifiedProjection g₀)
      (rTopClassifiedProjection g₁) :=
    (areHomotopic_iff_pullbacks_equivalent _ _).1
      (areHomotopic_oppositeOfClassifier_iff.2 (hg.comp_right rTop.{u}.ι))
  exact ⟨fun h ↦ (hfEquiv.symm hL0.isCartesian hL1.isCartesian).trans (h.trans hgEquiv),
    fun h ↦ hfEquiv.trans (h.trans (hgEquiv.symm hR0.isCartesian hR1.isCartesian))⟩

theorem areHomotopic_iff_of_classifiesSameToposFibration {S : SSet.{u + 2}}
    {f₀ f₁ : S ⟶ (LTop.{u} : SSet.{u + 2})} {g₀ g₁ : S.op ⟶ (rTop.{u} : SSet.{u + 2})}
    (h₀ : ClassifiesSameToposFibration f₀ g₀) (h₁ : ClassifiesSameToposFibration f₁ g₁) :
    AreHomotopic f₀ f₁ ↔ AreHomotopic g₀ g₁ := by
  have hL0 := isToposFibration_lTopClassifiedProjection f₀
  have hL1 := isToposFibration_lTopClassifiedProjection f₁
  have hR0 := isToposFibration_rTopClassifiedProjection g₀
  have hR1 := isToposFibration_rTopClassifiedProjection g₁
  constructor
  · intro hf
    have hSame : ClassifiesSameToposFibration f₁ g₀ :=
      (classifiesSameToposFibration_iff_of_areHomotopic hf (.refl g₀)).1 h₀
    have hEqR : CartesianFibrationsEquivalent (rTopClassifiedProjection g₀)
        (rTopClassifiedProjection g₁) :=
      (hSame.symm hL1.isCartesian hR0.isCartesian).trans h₁
    exact areHomotopic_of_comp_rTop_ι
      (areHomotopic_oppositeOfClassifier_iff.1 ((areHomotopic_iff_pullbacks_equivalent _ _).2 hEqR))
  · intro hg
    have hSame : ClassifiesSameToposFibration f₀ g₁ :=
      (classifiesSameToposFibration_iff_of_areHomotopic (.refl f₀) hg).1 h₀
    have hEqL : CartesianFibrationsEquivalent (lTopClassifiedProjection f₀)
        (lTopClassifiedProjection f₁) :=
      hSame.trans (h₁.symm hL1.isCartesian hR1.isCartesian)
    have hEqLOp := (cartesianFibrationsEquivalent_op_iff hL0.isCartesian hL0.isCocartesian
      hL1.isCartesian hL1.isCocartesian).1 hEqL
    have hEqAmb : CartesianFibrationsEquivalent
        (pullback.snd ambientUniversalProjection.{u + 1}.hom
          (largeOppositeClassifier (f₀ ≫ LTop.{u}.ι)))
        (pullback.snd ambientUniversalProjection.{u + 1}.hom
          (largeOppositeClassifier (f₁ ≫ LTop.{u}.ι))) :=
      ((op_lTopClassifiedProjection_equivalent f₀).symm hL0.isCocartesian
        (isCartesianFibration_ambientPullback _)).trans
        (hEqLOp.trans (op_lTopClassifiedProjection_equivalent f₁))
    exact areHomotopic_of_comp_LTop_ι
      (areHomotopic_largeOppositeClassifier_iff.1
        ((areHomotopic_iff_pullbacks_equivalent _ _).2 hEqAmb))

/-- `ClassifiesSameToposFibration` is stable under precomposition (base change of topos
fibrations). -/
theorem ClassifiesSameToposFibration.precomp {T S : SSet.{u + 2}} (u : T ⟶ S)
    {f : S ⟶ (LTop.{u} : SSet.{u + 2})} {g : S.op ⟶ (rTop.{u} : SSet.{u + 2})}
    (h : ClassifiesSameToposFibration f g) :
    ClassifiesSameToposFibration (u ≫ f) (opFunctor.map u ≫ g) := by
  have hL := isToposFibration_lTopClassifiedProjection f
  have hR := isToposFibration_rTopClassifiedProjection g
  have hLu := isToposFibration_lTopClassifiedProjection (u ≫ f)
  have hRu := isToposFibration_rTopClassifiedProjection (opFunctor.map u ≫ g)
  -- Pull back the equivalence `h : lTopClassifiedProjection f ≃ rTopClassifiedProjection g` along `u`.
  have hPb : CartesianFibrationsEquivalent (pullback.snd (lTopClassifiedProjection f) u)
      (pullback.snd (rTopClassifiedProjection g) u) :=
    h.pullback_snd hL.isCartesian hR.isCartesian u
  -- Identify `pullback.snd (rTopClassifiedProjection g) u` with `rTopClassifiedProjection (op u ≫ g)`.
  have hRnat : u ≫ oppositeOfClassifier (g ≫ rTop.{u}.ι) =
      oppositeOfClassifier ((opFunctor.map u ≫ g) ≫ rTop.{u}.ι) := by
    dsimp only [oppositeOfClassifier]
    rw [Category.assoc, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
    have hnat : u ≫ opFunctorCompOpFunctorIso.inv.app S =
        opFunctorCompOpFunctorIso.inv.app T ≫ opFunctor.map (opFunctor.map u) :=
      opFunctorCompOpFunctorIso.inv.naturality u
    rw [← Category.assoc u, hnat, Category.assoc, Category.assoc, Category.assoc]
  have hRiso : CartesianFibrationsEquivalent (pullback.snd (rTopClassifiedProjection g) u)
      (rTopClassifiedProjection (opFunctor.map u ≫ g)) := by
    have h1 := CartesianFibrationsEquivalent.of_iso
      (pullbackLeftPullbackSndIso ambientUniversalProjection.{u + 1}.hom
        (oppositeOfClassifier (g ≫ rTop.{u}.ι)) u)
      (pullbackLeftPullbackSndIso_hom_snd _ _ u)
    exact h1.trans (CartesianFibrationsEquivalent.of_iso (pullback.congrHom rfl hRnat) (by
      dsimp only [rTopClassifiedProjection]; simp))
  -- Identify `pullback.snd (lTopClassifiedProjection f) u` with `lTopClassifiedProjection (u ≫ f)`
  -- by checking their opposites over `T.op`.
  have hPbCo : IsCocartesianFibration (pullback.snd (lTopClassifiedProjection f) u) :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ u) hL.isCocartesian
  have hPbCart : IsCartesianFibration (pullback.snd (lTopClassifiedProjection f) u) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ u) hL.isCartesian
  have hLnat : opFunctor.map u ≫ largeOppositeClassifier (f ≫ LTop.{u}.ι) =
      largeOppositeClassifier ((u ≫ f) ≫ LTop.{u}.ι) := by
    dsimp only [largeOppositeClassifier]
    rw [← Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
  have hLOpEquiv : CartesianFibrationsEquivalent
      (opFunctor.map (pullback.snd (lTopClassifiedProjection f) u))
      (opFunctor.map (lTopClassifiedProjection (u ≫ f))) := by
    let : opFunctor.{u + 2}.IsEquivalence := opEquivalence.isEquivalence_functor
    have hPbOp := (IsPullback.of_hasPullback (lTopClassifiedProjection f) u).map opFunctor
    have hStep1 : CartesianFibrationsEquivalent
        (opFunctor.map (pullback.snd (lTopClassifiedProjection f) u))
        (pullback.snd (opFunctor.map (lTopClassifiedProjection f)) (opFunctor.map u)) :=
      .of_iso hPbOp.isoPullback hPbOp.isoPullback_hom_snd
    have hStep2 : CartesianFibrationsEquivalent
        (pullback.snd (opFunctor.map (lTopClassifiedProjection f)) (opFunctor.map u))
        (pullback.snd (pullback.snd ambientUniversalProjection.{u + 1}.hom
          (largeOppositeClassifier (f ≫ LTop.{u}.ι))) (opFunctor.map u)) :=
      (op_lTopClassifiedProjection_equivalent f).pullback_snd
        hL.isCocartesian (isCartesianFibration_ambientPullback _) (opFunctor.map u)
    have hStep3 : CartesianFibrationsEquivalent
        (pullback.snd (pullback.snd ambientUniversalProjection.{u + 1}.hom
          (largeOppositeClassifier (f ≫ LTop.{u}.ι))) (opFunctor.map u))
        (pullback.snd ambientUniversalProjection.{u + 1}.hom
          (largeOppositeClassifier ((u ≫ f) ≫ LTop.{u}.ι))) :=
      (CartesianFibrationsEquivalent.of_iso
        (pullbackLeftPullbackSndIso ambientUniversalProjection.{u + 1}.hom _ (opFunctor.map u))
        (pullbackLeftPullbackSndIso_hom_snd _ _ _)).trans
        (CartesianFibrationsEquivalent.of_iso (pullback.congrHom rfl hLnat) (by simp))
    exact hStep1.trans (hStep2.trans (hStep3.trans
      ((op_lTopClassifiedProjection_equivalent (u ≫ f)).symm hLu.isCocartesian
        (isCartesianFibration_ambientPullback _))))
  have hLiso : CartesianFibrationsEquivalent (lTopClassifiedProjection (u ≫ f))
      (pullback.snd (lTopClassifiedProjection f) u) :=
    ((cartesianFibrationsEquivalent_op_iff hPbCart hPbCo hLu.isCartesian hLu.isCocartesian).2
      hLOpEquiv).symm hPbCart hLu.isCartesian
  exact hLiso.trans (hPb.trans hRiso)

/-- **HTT Corollary 6.3.1.8 (first assertion).** For every simplicial set `S : SSet.{u + 2}`, there
is a canonical bijection `[S, LTop] ≃ [Sᵒᵖ, RTop]`, identifying a class `[f]` with `[g]` iff `f`
and `g` classify the same topos fibration over `S`. -/
def lTopEquivRTopOpIsoClasses (S : SSet.{u + 2}) :
    FunctorIsoClasses S (LTop.{u} : SSet.{u + 2}) ≃
      FunctorIsoClasses S.op (rTop.{u} : SSet.{u + 2}) where
  toFun z :=
    let f := Function.surjInv (functionSpaceIsoClass_surjective S LTop.{u}) z
    functionSpaceIsoClass (exists_rTop_classifiesSameToposFibration f).choose
  invFun w :=
    let g := Function.surjInv (functionSpaceIsoClass_surjective S.op rTop.{u}) w
    functionSpaceIsoClass (exists_lTop_classifiesSameToposFibration g).choose
  left_inv z := by
    let f := Function.surjInv (functionSpaceIsoClass_surjective S LTop.{u}) z
    have hf : functionSpaceIsoClass f = z :=
      Function.surjInv_eq (functionSpaceIsoClass_surjective S LTop.{u}) z
    let g := (exists_rTop_classifiesSameToposFibration f).choose
    have hfg : ClassifiesSameToposFibration f g :=
      (exists_rTop_classifiesSameToposFibration f).choose_spec
    let g' := Function.surjInv (functionSpaceIsoClass_surjective S.op rTop.{u})
      (functionSpaceIsoClass g)
    have hgg' : AreHomotopic g' g := (areHomotopic_iff_functionSpaceIsoClass_eq g' g).2
      (Function.surjInv_eq (functionSpaceIsoClass_surjective S.op rTop.{u}) _)
    let f' := (exists_lTop_classifiesSameToposFibration g').choose
    have hf'g' : ClassifiesSameToposFibration f' g' :=
      (exists_lTop_classifiesSameToposFibration g').choose_spec
    have hf'f : AreHomotopic f' f :=
      (areHomotopic_iff_of_classifiesSameToposFibration hf'g' hfg).2 hgg'
    exact ((areHomotopic_iff_functionSpaceIsoClass_eq f' f).1 hf'f).trans hf
  right_inv w := by
    let g := Function.surjInv (functionSpaceIsoClass_surjective S.op rTop.{u}) w
    have hg : functionSpaceIsoClass g = w :=
      Function.surjInv_eq (functionSpaceIsoClass_surjective S.op rTop.{u}) w
    let f := (exists_lTop_classifiesSameToposFibration g).choose
    have hfg : ClassifiesSameToposFibration f g :=
      (exists_lTop_classifiesSameToposFibration g).choose_spec
    let f' := Function.surjInv (functionSpaceIsoClass_surjective S LTop.{u})
      (functionSpaceIsoClass f)
    have hff' : AreHomotopic f' f := (areHomotopic_iff_functionSpaceIsoClass_eq f' f).2
      (Function.surjInv_eq (functionSpaceIsoClass_surjective S LTop.{u}) _)
    let g' := (exists_rTop_classifiesSameToposFibration f').choose
    have hf'g' : ClassifiesSameToposFibration f' g' :=
      (exists_rTop_classifiesSameToposFibration f').choose_spec
    have hg'g : AreHomotopic g' g :=
      (areHomotopic_iff_of_classifiesSameToposFibration hf'g' hfg).1 hff'
    exact ((areHomotopic_iff_functionSpaceIsoClass_eq g' g).1 hg'g).trans hg

/-- Characterization of `lTopEquivRTopOpIsoClasses` via topos fibrations:
`lTopEquivRTopOpIsoClasses S [f] = [g]` iff `f` and `g` classify the same topos fibration. -/
theorem lTopEquivRTopOpIsoClasses_apply_iff {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) (g : S.op ⟶ (rTop.{u} : SSet.{u + 2})) :
    lTopEquivRTopOpIsoClasses S (functionSpaceIsoClass f) = functionSpaceIsoClass g ↔
      ClassifiesSameToposFibration f g := by
  let f' := Function.surjInv (functionSpaceIsoClass_surjective S LTop.{u}) (functionSpaceIsoClass f)
  have hf' : AreHomotopic f' f := (areHomotopic_iff_functionSpaceIsoClass_eq f' f).2
    (Function.surjInv_eq (functionSpaceIsoClass_surjective S LTop.{u}) _)
  let g' := (exists_rTop_classifiesSameToposFibration f').choose
  have hf'g' : ClassifiesSameToposFibration f' g' :=
    (exists_rTop_classifiesSameToposFibration f').choose_spec
  change functionSpaceIsoClass g' = functionSpaceIsoClass g ↔ ClassifiesSameToposFibration f g
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
  constructor
  · intro hgg'
    exact (classifiesSameToposFibration_iff_of_areHomotopic hf' hgg').1 hf'g'
  · intro hfg
    exact (areHomotopic_iff_of_classifiesSameToposFibration hf'g' hfg).1 hf'

/-- Naturality of `lTopEquivRTopOpIsoClasses` under precomposition `u : T ⟶ S`. -/
theorem lTopEquivRTopOpIsoClasses_naturality {T S : SSet.{u + 2}} (u : T ⟶ S)
    (z : FunctorIsoClasses S (LTop.{u} : SSet.{u + 2})) :
    lTopEquivRTopOpIsoClasses T
        ((hoFunctor ⋙ isomorphismClasses).map ((pre u).app LTop.{u}) z) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre (opFunctor.map u)).app rTop.{u})
        (lTopEquivRTopOpIsoClasses S z) := by
  obtain ⟨f, rfl⟩ := functionSpaceIsoClass_surjective S LTop.{u} z
  obtain ⟨g, hfg⟩ := exists_rTop_classifiesSameToposFibration f
  have h1 : lTopEquivRTopOpIsoClasses S (functionSpaceIsoClass f) = functionSpaceIsoClass g :=
    (lTopEquivRTopOpIsoClasses_apply_iff f g).2 hfg
  rw [h1, pre_functionSpaceIsoClass, pre_functionSpaceIsoClass]
  exact (lTopEquivRTopOpIsoClasses_apply_iff (u ≫ f) (opFunctor.map u ≫ g)).2 (hfg.precomp u)

/-- Canonical bijection `[Sᵒᵖ, C] ≃ [S, Cᵒᵖ]` induced by passing to opposite simplicial maps. -/
def opFunctorIsoClassesEquiv (S C : SSet.{v}) [C.Quasicategory] :
    FunctorIsoClasses S.op C ≃ FunctorIsoClasses S C.op where
  toFun z :=
    let g := Function.surjInv (functionSpaceIsoClass_surjective S.op C) z
    functionSpaceIsoClass (opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map g)
  invFun w :=
    let h := Function.surjInv (functionSpaceIsoClass_surjective S C.op) w
    functionSpaceIsoClass (opFunctor.map h ≫ opFunctorCompOpFunctorIso.hom.app C)
  left_inv z := by
    let : C.op.Quasicategory := quasicategory_op
    let g := Function.surjInv (functionSpaceIsoClass_surjective S.op C) z
    have hg : functionSpaceIsoClass g = z :=
      Function.surjInv_eq (functionSpaceIsoClass_surjective S.op C) z
    let h := Function.surjInv (functionSpaceIsoClass_surjective S C.op)
      (functionSpaceIsoClass (opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map g))
    have hh : AreHomotopic h (opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map g) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        (Function.surjInv_eq (functionSpaceIsoClass_surjective S C.op) _)
    have h1 : AreHomotopic (opFunctor.map h ≫ opFunctorCompOpFunctorIso.hom.app C) g := by
      have h2 := hh.op.comp_right (opFunctorCompOpFunctorIso.hom.app C)
      have h3 : opFunctor.map (opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map g) ≫
          opFunctorCompOpFunctorIso.hom.app C = g := by
        rw [Functor.map_comp, Category.assoc]
        have hnat : opFunctor.map (opFunctor.map g) ≫ opFunctorCompOpFunctorIso.hom.app C =
            opFunctorCompOpFunctorIso.hom.app S.op ≫ g :=
          opFunctorCompOpFunctorIso.hom.naturality g
        rw [hnat, ← Category.assoc]
        have hi : opFunctor.map (opFunctorCompOpFunctorIso.inv.app S) ≫
            opFunctorCompOpFunctorIso.hom.app S.op = 𝟙 S.op :=
          (opFunctorCompOpFunctorIso.app S.op).inv_hom_id
        rw [hi]; exact Category.id_comp g
      rwa [h3] at h2
    exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1).trans hg
  right_inv w := by
    let : C.op.Quasicategory := quasicategory_op
    let h := Function.surjInv (functionSpaceIsoClass_surjective S C.op) w
    have hh : functionSpaceIsoClass h = w :=
      Function.surjInv_eq (functionSpaceIsoClass_surjective S C.op) w
    let g := Function.surjInv (functionSpaceIsoClass_surjective S.op C)
      (functionSpaceIsoClass (opFunctor.map h ≫ opFunctorCompOpFunctorIso.hom.app C))
    have hg : AreHomotopic g (opFunctor.map h ≫ opFunctorCompOpFunctorIso.hom.app C) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        (Function.surjInv_eq (functionSpaceIsoClass_surjective S.op C) _)
    have h1 : AreHomotopic (opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map g) h := by
      have h2 := hg.op.comp_left (opFunctorCompOpFunctorIso.inv.app S)
      have h3 : opFunctorCompOpFunctorIso.inv.app S ≫
          opFunctor.map (opFunctor.map h ≫ opFunctorCompOpFunctorIso.hom.app C) = h := by
        rw [Functor.map_comp, ← Category.assoc]
        have hnat : opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map (opFunctor.map h) =
            h ≫ opFunctorCompOpFunctorIso.inv.app C.op :=
          (opFunctorCompOpFunctorIso.inv.naturality h).symm
        rw [hnat, Category.assoc]
        have hi : opFunctorCompOpFunctorIso.inv.app C.op ≫
            opFunctor.map (opFunctorCompOpFunctorIso.hom.app C) = 𝟙 C.op :=
          (opFunctorCompOpFunctorIso.app C.op).inv_hom_id
        rw [hi]; exact Category.comp_id h
      rwa [h3] at h2
    exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1).trans hh

theorem opFunctorIsoClassesEquiv_apply {S C : SSet.{v}} [C.Quasicategory] (g : S.op ⟶ C) :
    opFunctorIsoClassesEquiv S C (functionSpaceIsoClass g) =
      functionSpaceIsoClass (opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map g) := by
  let : C.op.Quasicategory := quasicategory_op
  let g' := Function.surjInv (functionSpaceIsoClass_surjective S.op C) (functionSpaceIsoClass g)
  have hg' : AreHomotopic g' g := (areHomotopic_iff_functionSpaceIsoClass_eq g' g).2
    (Function.surjInv_eq (functionSpaceIsoClass_surjective S.op C) _)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hg'.op.comp_left _)

theorem opFunctorIsoClassesEquiv_symm_apply {S C : SSet.{v}} [C.Quasicategory] (h : S ⟶ C.op) :
    (opFunctorIsoClassesEquiv S C).symm (functionSpaceIsoClass h) =
      functionSpaceIsoClass (opFunctor.map h ≫ opFunctorCompOpFunctorIso.hom.app C) := by
  let : C.op.Quasicategory := quasicategory_op
  let h' := Function.surjInv (functionSpaceIsoClass_surjective S C.op) (functionSpaceIsoClass h)
  have hh' : AreHomotopic h' h := (areHomotopic_iff_functionSpaceIsoClass_eq h' h).2
    (Function.surjInv_eq (functionSpaceIsoClass_surjective S C.op) _)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hh'.op.comp_right _)

/-- Canonical bijection `[S, LTop] ≃ [S, RTopᵒᵖ]`, natural in `S : SSet.{u + 2}`. -/
def lTopEquivRTopOpTargetIsoClasses (S : SSet.{u + 2}) :
    FunctorIsoClasses S (LTop.{u} : SSet.{u + 2}) ≃
      FunctorIsoClasses S (rTop.{u} : SSet.{u + 2}).op :=
  (lTopEquivRTopOpIsoClasses S).trans (opFunctorIsoClassesEquiv S rTop.{u})

theorem lTopEquivRTopOpTargetIsoClasses_naturality {T S : SSet.{u + 2}} (u : T ⟶ S)
    (z : FunctorIsoClasses S (LTop.{u} : SSet.{u + 2})) :
    lTopEquivRTopOpTargetIsoClasses T
        ((hoFunctor ⋙ isomorphismClasses).map ((pre u).app LTop.{u}) z) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre u).app (rTop.{u} : SSet.{u + 2}).op)
        (lTopEquivRTopOpTargetIsoClasses S z) := by
  obtain ⟨f, rfl⟩ := functionSpaceIsoClass_surjective S LTop.{u} z
  obtain ⟨g, hfg⟩ := exists_rTop_classifiesSameToposFibration f
  dsimp only [lTopEquivRTopOpTargetIsoClasses, Equiv.trans_apply]
  rw [lTopEquivRTopOpIsoClasses_naturality, (lTopEquivRTopOpIsoClasses_apply_iff f g).2 hfg,
    pre_functionSpaceIsoClass, opFunctorIsoClassesEquiv_apply, opFunctorIsoClassesEquiv_apply,
    pre_functionSpaceIsoClass]
  congr 1

end CanonicalBijection

/-! ### Section 6: Canonical Equivalence `LTop ≃ RTopᵒᵖ` by Passing to Adjoints -/

section CanonicalEquivalence

open ProperGeometricMorphisms

/-- Raw Yoneda representative of `[S, LTop] ≃ [S, RTopᵒᵖ]` obtained at `S = LTop.{u}`. -/
private def lTopToRTopOpRaw :
    (LTop.{u} : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  Function.surjInv (functionSpaceIsoClass_surjective LTop.{u} (rTop.{u} : SSet.{u + 2}).op)
    (lTopEquivRTopOpTargetIsoClasses LTop.{u} (functionSpaceIsoClass (𝟙 _)))

/-- Raw Yoneda inverse representative obtained at `S = (rTop.{u}).op`. -/
private def rTopOpToLTopRaw :
    (rTop.{u} : SSet.{u + 2}).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
  Function.surjInv (functionSpaceIsoClass_surjective (rTop.{u} : SSet.{u + 2}).op LTop.{u})
    ((lTopEquivRTopOpTargetIsoClasses (rTop.{u} : SSet.{u + 2}).op).symm
      (functionSpaceIsoClass (𝟙 _)))

private theorem lTopEquivRTopOpTargetIsoClasses_eq_postcomp_raw {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) :
    lTopEquivRTopOpTargetIsoClasses S (functionSpaceIsoClass f) =
      functionSpaceIsoClass (f ≫ lTopToRTopOpRaw.{u}) := by
  have h := lTopEquivRTopOpTargetIsoClasses_naturality f (functionSpaceIsoClass (𝟙 _))
  rw [pre_functionSpaceIsoClass, Category.comp_id] at h
  rw [h]
  have hraw : lTopEquivRTopOpTargetIsoClasses LTop.{u} (functionSpaceIsoClass (𝟙 _)) =
      functionSpaceIsoClass lTopToRTopOpRaw.{u} :=
    (Function.surjInv_eq (functionSpaceIsoClass_surjective LTop.{u} (rTop.{u} : SSet.{u + 2}).op) _).symm
  rw [hraw, pre_functionSpaceIsoClass]

private theorem lTopToRTopOpRaw_comp_rTopOpToLTopRaw :
    AreHomotopic (lTopToRTopOpRaw.{u} ≫ rTopOpToLTopRaw.{u}) (𝟙 _) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hinv : lTopEquivRTopOpTargetIsoClasses (rTop.{u} : SSet.{u + 2}).op
      (functionSpaceIsoClass rTopOpToLTopRaw.{u}) = functionSpaceIsoClass (𝟙 _) := by
    have h1 := Function.surjInv_eq
      (functionSpaceIsoClass_surjective (rTop.{u} : SSet.{u + 2}).op LTop.{u})
      ((lTopEquivRTopOpTargetIsoClasses (rTop.{u} : SSet.{u + 2}).op).symm
        (functionSpaceIsoClass (𝟙 _)))
    change lTopEquivRTopOpTargetIsoClasses _ (functionSpaceIsoClass rTopOpToLTopRaw.{u}) = _
    dsimp only [rTopOpToLTopRaw]
    rw [h1, Equiv.apply_symm_apply]
  have hr : functionSpaceIsoClass (rTopOpToLTopRaw.{u} ≫ lTopToRTopOpRaw.{u}) =
      functionSpaceIsoClass (𝟙 _) := by
    rw [← lTopEquivRTopOpTargetIsoClasses_eq_postcomp_raw, hinv]
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  apply (lTopEquivRTopOpTargetIsoClasses LTop.{u}).injective
  rw [lTopEquivRTopOpTargetIsoClasses_eq_postcomp_raw, lTopEquivRTopOpTargetIsoClasses_eq_postcomp_raw,
    Category.id_comp, Category.assoc, ← pre_functionSpaceIsoClass, hr, pre_functionSpaceIsoClass,
    Category.comp_id]

private theorem rTopOpToLTopRaw_comp_lTopToRTopOpRaw :
    AreHomotopic (rTopOpToLTopRaw.{u} ≫ lTopToRTopOpRaw.{u}) (𝟙 _) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  rw [← lTopEquivRTopOpTargetIsoClasses_eq_postcomp_raw]
  have h1 := Function.surjInv_eq
    (functionSpaceIsoClass_surjective (rTop.{u} : SSet.{u + 2}).op LTop.{u})
    ((lTopEquivRTopOpTargetIsoClasses (rTop.{u} : SSet.{u + 2}).op).symm
      (functionSpaceIsoClass (𝟙 _)))
  change lTopEquivRTopOpTargetIsoClasses _ (functionSpaceIsoClass rTopOpToLTopRaw.{u}) = _
  dsimp only [rTopOpToLTopRaw]
  rw [h1, Equiv.apply_symm_apply]

/-- Literal bijection between vertices of `LTop.{u}` and `rTop.{u}` (both are the ∞-topoi in
`largeCatInfinity.{u}`). -/
@[expose] def lTopVertexToRTop (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨x.1, (mem_rTop_vertex_iff x.1).2 ((mem_LTop_vertex_iff x.1).1 x.2)⟩

/-- Inverse literal bijection between vertices of `rTop.{u}` and `LTop.{u}`. -/
@[expose] def rTopVertexToLTop (y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨y.1, (mem_LTop_vertex_iff y.1).2 ((mem_rTop_vertex_iff y.1).1 y.2)⟩

@[simp]
theorem rTopVertexToLTop_lTopVertexToRTop (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    rTopVertexToLTop (lTopVertexToRTop x) = x := rfl

@[simp]
theorem lTopVertexToRTop_rTopVertexToLTop (y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    lTopVertexToRTop (rTopVertexToLTop y) = y := rfl

/-- Helper: two vertices of `rTop.{u}` whose underlying ∞-topoi are categorically equivalent are
isomorphic in `h(rTop.{u})`. -/
private theorem nonempty_rTop_iso_of_categoricalEquivalence
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : (catInfinity.vertexEquiv x.1).1 ⟶ (catInfinity.vertexEquiv y.1).1)
    (he : categoricalEquivalences e) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  have hx : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv x.1).1 :=
    (mem_rTop_vertex_iff x.1).1 x.2
  have hy : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv y.1).1 :=
    (mem_rTop_vertex_iff y.1).1 y.2
  obtain ⟨φ, hφ, -, -⟩ := exists_geometricMorphism_of_equivalence hx hy he
  let ed := catInfinityEdgeOf e
  have hmem : SSet.yonedaEquiv ed ∈ rTop.{u}.obj (op ⦋1⦌) :=
    (mem_rTop_catInfinityEdgeOf_iff e).2 ⟨hx, hy, φ.inverseImage, hφ ▸ φ.adjunction, φ.leftExact⟩
  let edR : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := ⟨SSet.yonedaEquiv ed, hmem⟩
  have hsrc : (rTop.{u} : SSet.{u + 2}).δ (1 : Fin 2) edR = x := by
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv ed) = x.1
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    exact ((catInfinity.edgeEquiv _ _).symm e).property.1
  have htgt : (rTop.{u} : SSet.{u + 2}).δ (0 : Fin 2) edR = y := by
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv ed) = y.1
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    exact ((catInfinity.edgeEquiv _ _).symm e).property.2
  have hiso : IsIso (HomotopyCategory.homMk (Edge.mk edR hsrc htgt)) := by
    have h1 : IsIso (HomotopyCategory.homMk (Edge.mk' edR)) := by
      rw [isIso_homMk_rTop_iff]
      have hEq : ∀ (A B : SmallQuasicategory.{u + 1}) (hA : A = catInfinity.vertexEquiv x.1)
          (hB : B = catInfinity.vertexEquiv y.1)
          (g : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B),
          g.val = ed → categoricalEquivalences (catInfinity.edgeEquiv A B g) := by
        rintro A B rfl rfl g hg
        have hge : g = (catInfinity.edgeEquiv _ _).symm e := Subtype.ext hg
        rw [hge, (catInfinity.edgeEquiv _ _).apply_symm_apply e]
        exact he
      exact hEq _ _ (congrArg catInfinity.vertexEquiv (congrArg Subtype.val hsrc))
        (congrArg catInfinity.vertexEquiv (congrArg Subtype.val htgt))
        (coherentEdgeOfSimplex edR.1) (Equiv.symm_apply_apply SSet.yonedaEquiv ed)
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' edR)).1 h1
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq rfl⟩
  exact ⟨asIso (HomotopyCategory.homMk (Edge.mk edR hsrc htgt))⟩

/-- Helper: two vertices of `LTop.{u}` whose underlying ∞-topoi are categorically equivalent are
isomorphic in `h(LTop.{u})`. -/
private theorem nonempty_lTop_iso_of_categoricalEquivalence
    {x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : (catInfinity.vertexEquiv x.1).1 ⟶ (catInfinity.vertexEquiv y.1).1)
    (he : categoricalEquivalences e) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  have hx : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv x.1).1 :=
    (mem_LTop_vertex_iff x.1).1 x.2
  have hy : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv y.1).1 :=
    (mem_LTop_vertex_iff y.1).1 y.2
  let : (catInfinity.vertexEquiv x.1).1.Quasicategory := (catInfinity.vertexEquiv x.1).2
  let : (catInfinity.vertexEquiv y.1).1.Quasicategory := (catInfinity.vertexEquiv y.1).2
  have hLTopMap {A B : SmallQuasicategory.{u + 1}} (hA : IsInfinityTopos.{u, u + 1} A.1)
      (hB : IsInfinityTopos.{u, u + 1} B.1) {k : A.1 ⟶ B.1} (hk : categoricalEquivalences k) :
      SSet.yonedaEquiv (catInfinityEdgeOf k) ∈ LTop.{u}.obj (op ⦋1⦌) := by
    let : A.1.Quasicategory := A.2
    let : B.1.Quasicategory := B.2
    obtain ⟨k', hk1, hk2⟩ := (categoricalEquivalences_iff_exists_inverse k).1 hk
    have hAdj : IsQuasicategoryLeftAdjoint k k' :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk1)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk2)
    have hLex : IsLeftExact k := by
      let : A.1.op.Quasicategory := quasicategory_op
      let : B.1.op.Quasicategory := quasicategory_op
      change IsKappaLeftExact k Cardinal.aleph0.{u + 1}
      rw [isKappaLeftExact_iff_op]
      exact isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff k).2 hk)
    exact (mem_LTop_catInfinityEdgeOf_iff k).2 ⟨hA, hB, fun {K} _ q hq ↦ hAdj.isColimitDiagram_comp q hq,
      fun K hK c hc ↦ (isLeftExact_iff_preservesFiniteLimits hA.exists_finiteLimitDiagram k).1 hLex hK hc⟩
  let edL : (LTop.{u} : SSet.{u + 2}) _⦋1⦌ := ⟨SSet.yonedaEquiv (catInfinityEdgeOf e), hLTopMap hx hy he⟩
  have hsrc : (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2) edL = x := by
    apply Subtype.ext; change (largeCatInfinity.{u}).δ (1 : Fin 2) _ = x.1
    rw [← stdSimplex.yonedaEquiv_δ_comp]; apply catInfinity.vertexEquiv.injective
    exact ((catInfinity.edgeEquiv _ _).symm e).property.1
  have htgt : (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2) edL = y := by
    apply Subtype.ext; change (largeCatInfinity.{u}).δ (0 : Fin 2) _ = y.1
    rw [← stdSimplex.yonedaEquiv_δ_comp]; apply catInfinity.vertexEquiv.injective
    exact ((catInfinity.edgeEquiv _ _).symm e).property.2
  have hIsoCat : IsIso (HomotopyCategory.homMk (Edge.mk edL.1 (congrArg Subtype.val hsrc)
      (congrArg Subtype.val htgt))) := by
    have h1 := (isIso_homMk_catInfinity_iff_categoricalEquivalences e).2 he
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h1
    refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq rfl⟩
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIsoCat
  -- Since `I.inv` is an isomorphism in `largeCatInfinity`, its underlying functor is a categorical
  -- equivalence, hence `I.inv.edge ∈ LTop.obj (op ⦋1⦌)`!
  have hInvIso : IsIso (HomotopyCategory.homMk I.inv) :=
    (isIso_homMk_iff_nonempty_invStruct I.inv).2 ⟨⟨_, I.invHomId, I.homInvId⟩⟩
  have hInvMem : I.inv.edge ∈ LTop.{u}.obj (op ⦋1⦌) := by
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        SSet.yonedaEquiv.symm I.inv.edge = catInfinityEdgeOf F :=
      ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hFCat : categoricalEquivalences F := by
      apply (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1
      obtain ⟨J⟩ := (isIso_homMk_iff_nonempty_invStruct I.inv).1 hInvIso
      refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨J.ofEq ?_⟩
      change I.inv.edge = SSet.yonedaEquiv (catInfinityEdgeOf F)
      rw [← hF, Equiv.apply_symm_apply]
    have hC : C = catInfinity.vertexEquiv y.1 := by
      have h := ((catInfinity.edgeEquiv C D).symm F).property.1
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        catInfinityEdgeOf F)) = C at h
      rw [← hF, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, I.inv.src_eq] at h
      exact h.symm
    have hD : D = catInfinity.vertexEquiv x.1 := by
      have h := ((catInfinity.edgeEquiv C D).symm F).property.2
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        catInfinityEdgeOf F)) = D at h
      rw [← hF, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, I.inv.tgt_eq] at h
      exact h.symm
    have hmemF := hLTopMap (hC ▸ hy) (hD ▸ hx) hFCat
    rwa [← hF, Equiv.apply_symm_apply] at hmemF
  have hTwoMem (σ : (largeCatInfinity.{u}) _⦋2⦌)
      (h2 : (largeCatInfinity.{u}).δ (2 : Fin 3) σ ∈ LTop.{u}.obj (op ⦋1⦌))
      (h0 : (largeCatInfinity.{u}).δ (0 : Fin 3) σ ∈ LTop.{u}.obj (op ⦋1⦌))
      (h1 : (largeCatInfinity.{u}).δ (1 : Fin 3) σ ∈ LTop.{u}.obj (op ⦋1⦌)) :
      σ ∈ LTop.{u}.obj (op ⦋2⦌) := by
    apply isVertexEdgeDetermined_LTop
    · intro i
      fin_cases i
      · change (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ ∈ _
        have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ =
            (largeCatInfinity.{u}).δ (1 : Fin 2) ((largeCatInfinity.{u}).δ (2 : Fin 3) σ) := by
          change _ = (largeCatInfinity.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.δ (2 : Fin 3)).op σ)
          rw [← Functor.map_comp_apply, ← op_comp]
          have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
              SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
            ext k; fin_cases k; rfl
          rw [hc]
        rw [hEq]; exact LTop.{u}.map (SimplexCategory.δ (1 : Fin 2)).op h2
      · change (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ ∈ _
        have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ =
            (largeCatInfinity.{u}).δ (0 : Fin 2) ((largeCatInfinity.{u}).δ (2 : Fin 3) σ) := by
          change _ = (largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.δ (2 : Fin 3)).op σ)
          rw [← Functor.map_comp_apply, ← op_comp]
          have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
            ext k; fin_cases k; rfl
          rw [hc]
        rw [hEq]; exact LTop.{u}.map (SimplexCategory.δ (0 : Fin 2)).op h2
      · change (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ ∈ _
        have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ =
            (largeCatInfinity.{u}).δ (0 : Fin 2) ((largeCatInfinity.{u}).δ (0 : Fin 3) σ) := by
          change _ = (largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 3)).op σ)
          rw [← Functor.map_comp_apply, ← op_comp]
          have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
            ext k; fin_cases k; rfl
          rw [hc]
        rw [hEq]; exact LTop.{u}.map (SimplexCategory.δ (0 : Fin 2)).op h0
    · intro α
      have hmono : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
      match h00 : α.toOrderHom 0, h01 : α.toOrderHom 1 with
      | 0, 0 =>
        have hc : α = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) ≫
            SimplexCategory.δ (2 : Fin 3) := by
          ext k; fin_cases k
          · change (α.toOrderHom 0 : ℕ) = _; rw [h00]; rfl
          · change (α.toOrderHom 1 : ℕ) = _; rw [h01]; rfl
        rw [hc, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact LTop.{u}.map _ (LTop.{u}.map _ h2)
      | 0, 1 =>
        have hc : α = SimplexCategory.δ (2 : Fin 3) := by
          ext k; fin_cases k
          · change (α.toOrderHom 0 : ℕ) = _; rw [h00]; rfl
          · change (α.toOrderHom 1 : ℕ) = _; rw [h01]; rfl
        rw [hc]; exact h2
      | 0, 2 =>
        have hc : α = SimplexCategory.δ (1 : Fin 3) := by
          ext k; fin_cases k
          · change (α.toOrderHom 0 : ℕ) = _; rw [h00]; rfl
          · change (α.toOrderHom 1 : ℕ) = _; rw [h01]; rfl
        rw [hc]; exact h1
      | 1, 1 =>
        have hc : α = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) ≫
            SimplexCategory.δ (2 : Fin 3) := by
          ext k; fin_cases k
          · change (α.toOrderHom 0 : ℕ) = _; rw [h00]; rfl
          · change (α.toOrderHom 1 : ℕ) = _; rw [h01]; rfl
        rw [hc, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact LTop.{u}.map _ (LTop.{u}.map _ h2)
      | 1, 2 =>
        have hc : α = SimplexCategory.δ (0 : Fin 3) := by
          ext k; fin_cases k
          · change (α.toOrderHom 0 : ℕ) = _; rw [h00]; rfl
          · change (α.toOrderHom 1 : ℕ) = _; rw [h01]; rfl
        rw [hc]; exact h0
      | 2, 2 =>
        have hc : α = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) ≫
            SimplexCategory.δ (0 : Fin 3) := by
          ext k; fin_cases k
          · change (α.toOrderHom 0 : ℕ) = _; rw [h00]; rfl
          · change (α.toOrderHom 1 : ℕ) = _; rw [h01]; rfl
        rw [hc, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact LTop.{u}.map _ (LTop.{u}.map _ h0)
      | 1, 0 => rw [h00, h01] at hmono; exact absurd hmono (by decide)
      | 2, 0 => rw [h00, h01] at hmono; exact absurd hmono (by decide)
      | 2, 1 => rw [h00, h01] at hmono; exact absurd hmono (by decide)
  have hIdMem (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : (Edge.id v.1).edge ∈ LTop.{u}.obj (op ⦋1⦌) :=
    LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op v.2
  have h1Mem : I.homInvId.simplex ∈ LTop.{u}.obj (op ⦋2⦌) :=
    hTwoMem I.homInvId.simplex (I.homInvId.d₂.symm ▸ edL.2) (I.homInvId.d₀.symm ▸ hInvMem)
      (I.homInvId.d₁.symm ▸ hIdMem x)
  have h2Mem : I.invHomId.simplex ∈ LTop.{u}.obj (op ⦋2⦌) :=
    hTwoMem I.invHomId.simplex (I.invHomId.d₂.symm ▸ hInvMem) (I.invHomId.d₀.symm ▸ edL.2)
      (I.invHomId.d₁.symm ▸ hIdMem y)
  have hiso : IsIso (HomotopyCategory.homMk (Edge.mk edL hsrc htgt)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨⟨Edge.mk ⟨I.inv.edge, hInvMem⟩ (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq),
        Edge.CompStruct.mk ⟨I.homInvId.simplex, h1Mem⟩ (Subtype.ext I.homInvId.d₂)
          (Subtype.ext I.homInvId.d₀) (Subtype.ext I.homInvId.d₁),
        Edge.CompStruct.mk ⟨I.invHomId.simplex, h2Mem⟩ (Subtype.ext I.invHomId.d₂)
          (Subtype.ext I.invHomId.d₀) (Subtype.ext I.invHomId.d₁)⟩⟩
  exact ⟨asIso (HomotopyCategory.homMk (Edge.mk edL hsrc htgt))⟩

/-- Any vertex `x` of `LTop.{u}` is mapped by `lTopToRTopOpRaw` to a vertex of `(rTop.{u}).op`
isomorphic to `opObjEquiv.symm (lTopVertexToRTop x)`. -/
private theorem nonempty_lTopToRTopOpRaw_vertex_iso (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (lTopToRTopOpRaw.{u}.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (opObjEquiv.symm (lTopVertexToRTop x))) := by
  let pt : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u} := SSet.const x
  let ptR : (Δ[0] : SSet.{u + 2}).op ⟶ rTop.{u} :=
    opFunctor.map (pt ≫ lTopToRTopOpRaw.{u}) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}
  have hSame : ClassifiesSameToposFibration pt ptR := by
    apply (lTopEquivRTopOpIsoClasses_apply_iff pt ptR).1
    apply (opFunctorIsoClassesEquiv (Δ[0] : SSet.{u + 2}) rTop.{u}).injective
    change lTopEquivRTopOpTargetIsoClasses (Δ[0] : SSet.{u + 2}) (functionSpaceIsoClass pt) = _
    rw [lTopEquivRTopOpTargetIsoClasses_eq_postcomp_raw, opFunctorIsoClassesEquiv_apply]
    congr 1
  -- Extract categorical equivalence of fibers at `0 ∈ Δ[0]`!
  let s0 : (Δ[0] : SSet.{u + 2}) ⟶ Δ[0] := 𝟙 _
  let y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ := opObjEquiv (lTopToRTopOpRaw.{u}.app (op ⦋0⦌) x)
  have hLfib : ∃ a : (SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.vertexEquiv x.1).1 ⟶
      pullback (lTopClassifiedProjection pt) s0, categoricalEquivalences a := by
    -- Evaluate `ClassifiesLargeCocartesianFibration.areEquivalentFunctors_edge` on `σ 0`!
    let e0 : (Δ[1] : SSet.{u + 2}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    have hCo := classifiesLargeCocartesianFibration_lTopClassifiedProjection pt
    have hLpt := isToposFibration_lTopClassifiedProjection pt
    have : InnerFibration (lTopClassifiedProjection pt) := hLpt.isCartesian.innerFibration
    have : InnerFibration (pullback.snd (lTopClassifiedProjection pt) (edgeEndpointPoint e0 0)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hLpt.isCartesian).innerFibration
    have : InnerFibration (pullback.snd (lTopClassifiedProjection pt) (edgeEndpointPoint e0 1)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hLpt.isCartesian).innerFibration
    have : InnerFibration (pullback.snd (lTopClassifiedProjection pt) s0) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hLpt.isCartesian).innerFibration
    obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge (lTopClassifiedProjection pt) e0).exists_isAssociatedLeft
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e0) hCo.1)
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        e0 ≫ pt ≫ LTop.{u}.ι = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hEq := hCo.areEquivalentFunctors_edge e0 hg hF
    obtain ⟨a, -, ha, -, -⟩ := hEq
    have hC : C = catInfinity.vertexEquiv x.1 := by
      have h1 := ((catInfinity.edgeEquiv C D).symm F).property.1
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        catInfinityEdgeOf F)) = C at h1
      rw [← hF, ← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.const_comp,
        SSet.yonedaEquiv_const] at h1
      exact h1.symm
    have hs : edgeEndpointPoint e0 0 = s0 := stdSimplex.isTerminalObj₀.hom_ext _ _
    let : (pullback (lTopClassifiedProjection pt) s0).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (lTopClassifiedProjection pt) s0)
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).Quasicategory :=
      (quasicategory_ulift_iff _).2 C.2
    obtain ⟨a', ha1, ha2⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
    have ha' : categoricalEquivalences a' :=
      (categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha2, ha1⟩
    exact ⟨eqToHom (congrArg (fun Z : SmallQuasicategory.{u + 1} ↦
        (SSet.uliftFunctor.{u + 2, u + 1}).obj Z.1) hC.symm) ≫ a' ≫
        eqToHom (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ Δ[0] ↦
          pullback (lTopClassifiedProjection pt) q) hs),
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ ha' (categoricalEquivalences.of_isIso _))⟩
  have hRfib : ∃ b : (SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.vertexEquiv y.1).1 ⟶
      pullback (rTopClassifiedProjection ptR) s0, categoricalEquivalences b := by
    have hCart := classifiesLargeCartesianFibration_rTopClassifiedProjection ptR
    obtain ⟨b, hb⟩ := hCart.exists_fiber_equivalence s0
    have hVert : ambientOppositeVertex (s0 ≫ oppositeOfClassifier (ptR ≫ rTop.{u}.ι)) =
        catInfinity.vertexEquiv y.1 := by
      have h1 : s0 ≫ oppositeOfClassifier (ptR ≫ rTop.{u}.ι) =
          (opFunctorCompOpFunctorIso.inv.app Δ[0] ≫ opFunctor.map (ptR ≫ rTop.{u}.ι)) ≫
            catInfinity.oppositeIso.hom := by
        rw [Category.id_comp, oppositeOfClassifier, ← Category.assoc]
      have h2 : SSet.yonedaEquiv (opFunctorCompOpFunctorIso.inv.app (Δ[0] : SSet.{u + 2}) ≫
          opFunctor.map (ptR ≫ rTop.{u}.ι)) = opObjEquiv.symm y.1 := by
        have hpt : pt.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
          change SSet.yonedaEquiv pt = x; exact SSet.yonedaEquiv_const x
        have hptR : ptR.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) = y := by
          dsimp only [ptR, y]
          change opObjEquiv (lTopToRTopOpRaw.{u}.app (op ⦋0⦌)
            (pt.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
          rw [hpt]
        change opObjEquiv.symm ((ptR.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))).1) = _
        rw [hptR]
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (s0 ≫ oppositeOfClassifier (ptR ≫ rTop.{u}.ι)))).unop = _
      rw [h1, SSet.yonedaEquiv_comp, h2, catInfinity.oppositeIso_vertex]
    exact ⟨eqToHom (congrArg (fun Z : SmallQuasicategory.{u + 1} ↦
        (SSet.uliftFunctor.{u + 2, u + 1}).obj Z.1) hVert.symm) ≫ b,
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        hb.categoricalEquivalences⟩
  obtain ⟨a, ha⟩ := hLfib
  obtain ⟨b, hb⟩ := hRfib
  obtain ⟨c, hc⟩ := hSame.exists_fiber_equivalence
    (isToposFibration_lTopClassifiedProjection pt).isCartesian
    (isToposFibration_rTopClassifiedProjection ptR).isCartesian s0
  have : InnerFibration (pullback.snd (rTopClassifiedProjection ptR) s0) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isToposFibration_rTopClassifiedProjection ptR).isCartesian).innerFibration
  let : (pullback (rTopClassifiedProjection ptR) s0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ s0)
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.vertexEquiv y.1).1).Quasicategory :=
    (quasicategory_ulift_iff _).2 (catInfinity.vertexEquiv y.1).2
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.vertexEquiv x.1).1).Quasicategory :=
    (quasicategory_ulift_iff _).2 (catInfinity.vertexEquiv x.1).2
  let : (catInfinity.vertexEquiv y.1).1.Quasicategory := (catInfinity.vertexEquiv y.1).2
  let : (catInfinity.vertexEquiv x.1).1.Quasicategory := (catInfinity.vertexEquiv x.1).2
  obtain ⟨b', hb1, hb2⟩ := (categoricalEquivalences_iff_exists_inverse b).1 hb
  have hb' : categoricalEquivalences b' :=
    (categoricalEquivalences_iff_exists_inverse b').2 ⟨b, hb2, hb1⟩
  let uLift := a ≫ c ≫ b'
  have huLift : categoricalEquivalences uLift :=
    categoricalEquivalences.comp_mem _ _ ha
      (categoricalEquivalences.comp_mem _ _ hc.categoricalEquivalences hb')
  obtain ⟨u0, hu0⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective uLift
  have hu0Cat : categoricalEquivalences u0 := by
    obtain ⟨vLift, hv1, hv2⟩ := (categoricalEquivalences_iff_exists_inverse uLift).1 huLift
    obtain ⟨v0, hv0⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective vLift
    refine (categoricalEquivalences_iff_exists_inverse u0).2 ⟨v0, ?_, ?_⟩
    · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      apply areHomotopic_of_uliftFunctor_map
      rw [Functor.map_comp, hu0, hv0, CategoryTheory.Functor.map_id]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv1
    · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      apply areHomotopic_of_uliftFunctor_map
      rw [Functor.map_comp, hu0, hv0, CategoryTheory.Functor.map_id]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv2
  obtain ⟨isoR⟩ := nonempty_rTop_iso_of_categoricalEquivalence (x := lTopVertexToRTop x) (y := y)
    u0 hu0Cat
  -- An isomorphism `lTopVertexToRTop x ≅ y` in `h(rTop)` gives an isomorphism `op(y) ≅ op(lTopVertexToRTop x)` in `h(rTopᵒᵖ)`!
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom isoR.hom
  have heIso : IsIso (HomotopyCategory.homMk e) := he.symm ▸ isoR.isIso_hom
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 heIso
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let opE := opEdge e
  have opEdgeId (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
      opEdge (Edge.id v) = Edge.id (opObjEquiv.symm v) := by
    apply Edge.ext
    simp only [opEdge_edge, Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
      show (0 : Fin 1).rev = 0 from rfl]
  let opTri {a b c : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} {f : Edge a b} {g : Edge b c} {h : Edge a c}
      (t : Edge.CompStruct f g h) : Edge.CompStruct (opEdge g) (opEdge f) (opEdge h) :=
    Edge.CompStruct.mk (opObjEquiv.symm t.simplex)
      (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl,
        t.d₀, opEdge_edge])
      (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl,
        t.d₂, opEdge_edge])
      (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl,
        t.d₁, opEdge_edge])
  have hOpIso : IsIso (HomotopyCategory.homMk opE) :=
    (isIso_homMk_iff_nonempty_invStruct opE).2
      ⟨⟨opEdge I.inv, by simpa only [opEdgeId] using opTri I.invHomId,
        by simpa only [opEdgeId] using opTri I.homInvId⟩⟩
  have hyEq : opObjEquiv.symm (HomotopyCategory.objEquiv (HomotopyCategory.mk y)) =
      lTopToRTopOpRaw.{u}.app (op ⦋0⦌) x :=
    Equiv.symm_apply_apply opObjEquiv _
  have hxEq : opObjEquiv.symm (HomotopyCategory.objEquiv (HomotopyCategory.mk (lTopVertexToRTop x))) =
      opObjEquiv.symm (lTopVertexToRTop x) := rfl
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hyEq.symm) ≪≫
    asIso (HomotopyCategory.homMk opE) ≪≫ eqToIso (congrArg HomotopyCategory.mk hxEq)⟩

private theorem exists_lTopToRTopOp :
    ∃ F : (LTop.{u} : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op,
      AreHomotopic lTopToRTopOpRaw.{u} F ∧
      ∀ x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        F.app (op ⦋0⦌) x = opObjEquiv.symm (lTopVertexToRTop x) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact exists_areHomotopic_of_vertices lTopToRTopOpRaw.{u}
    (fun x ↦ opObjEquiv.symm (lTopVertexToRTop x)) nonempty_lTopToRTopOpRaw_vertex_iso

/-- **HTT Corollary 6.3.1.8.** The canonical anti-equivalence of ∞-categories
`LTop.{u} ⟶ (rTop.{u}).op`, strictly preserving every underlying ∞-topos vertex and passing to
right adjoints on morphisms. -/
def lTopToRTopOp : (LTop.{u} : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  exists_lTopToRTopOp.{u}.choose

/-- `lTopToRTopOp` strictly preserves every underlying ∞-topos vertex. -/
theorem lTopToRTopOp_vertex (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    lTopToRTopOp.{u}.app (op ⦋0⦌) x = opObjEquiv.symm (lTopVertexToRTop x) :=
  exists_lTopToRTopOp.{u}.choose_spec.2 x

private theorem areHomotopic_lTopToRTopOpRaw_lTopToRTopOp :
    AreHomotopic lTopToRTopOpRaw.{u} lTopToRTopOp.{u} :=
  exists_lTopToRTopOp.{u}.choose_spec.1

/-- `lTopToRTopOp` represents the canonical bijection `lTopEquivRTopOpTargetIsoClasses` for every
simplicial set `S : SSet.{u + 2}`. -/
theorem lTopEquivRTopOpTargetIsoClasses_eq_postcomp {S : SSet.{u + 2}}
    (f : S ⟶ (LTop.{u} : SSet.{u + 2})) :
    lTopEquivRTopOpTargetIsoClasses S (functionSpaceIsoClass f) =
      functionSpaceIsoClass (f ≫ lTopToRTopOp.{u}) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  rw [lTopEquivRTopOpTargetIsoClasses_eq_postcomp_raw]
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    (areHomotopic_lTopToRTopOpRaw_lTopToRTopOp.comp_left f)

private theorem nonempty_rTopOpToLTopRaw_vertex_iso
    (y : (rTop.{u} : SSet.{u + 2}).op _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (rTopOpToLTopRaw.{u}.app (op ⦋0⦌) y) ≅
      HomotopyCategory.mk (rTopVertexToLTop (opObjEquiv y))) := by
  let x := rTopVertexToLTop (opObjEquiv y)
  have hL : AreHomotopic (lTopToRTopOp.{u} ≫ rTopOpToLTopRaw.{u}) (𝟙 _) :=
    ((areHomotopic_lTopToRTopOpRaw_lTopToRTopOp.symm.comp_right rTopOpToLTopRaw.{u}).trans
      lTopToRTopOpRaw_comp_rTopOpToLTopRaw)
  obtain ⟨H, hH⟩ := hL.exists_homotopy
  have hEdge : IsIso (HomotopyCategory.homMk
      (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)) := hH x
  have hx : lTopToRTopOp.{u}.app (op ⦋0⦌) x = y := by
    rw [lTopToRTopOp_vertex]
    change opObjEquiv.symm (lTopVertexToRTop (rTopVertexToLTop (opObjEquiv y))) = y
    rw [lTopVertexToRTop_rTopVertexToLTop, Equiv.symm_apply_apply]
  have hsrc : (lTopToRTopOp.{u} ≫ rTopOpToLTopRaw.{u}).app (op ⦋0⦌) x =
      rTopOpToLTopRaw.{u}.app (op ⦋0⦌) y := by
    change rTopOpToLTopRaw.{u}.app (op ⦋0⦌) (lTopToRTopOp.{u}.app (op ⦋0⦌) x) = _
    rw [hx]
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫
    asIso (HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x))⟩

private theorem exists_rTopOpToLTop :
    ∃ G : (rTop.{u} : SSet.{u + 2}).op ⟶ (LTop.{u} : SSet.{u + 2}),
      AreHomotopic rTopOpToLTopRaw.{u} G ∧
      ∀ y : (rTop.{u} : SSet.{u + 2}).op _⦋0⦌,
        G.app (op ⦋0⦌) y = rTopVertexToLTop (opObjEquiv y) :=
  exists_areHomotopic_of_vertices rTopOpToLTopRaw.{u}
    (fun y ↦ rTopVertexToLTop (opObjEquiv y)) nonempty_rTopOpToLTopRaw_vertex_iso

/-- Inverse anti-equivalence `(rTop.{u}).op ⟶ LTop.{u}`, strictly preserving every underlying
∞-topos vertex and passing to left-exact left adjoints on morphisms. -/
def rTopOpToLTop : (rTop.{u} : SSet.{u + 2}).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
  exists_rTopOpToLTop.{u}.choose

/-- `rTopOpToLTop` strictly preserves every underlying ∞-topos vertex. -/
theorem rTopOpToLTop_vertex (y : (rTop.{u} : SSet.{u + 2}).op _⦋0⦌) :
    rTopOpToLTop.{u}.app (op ⦋0⦌) y = rTopVertexToLTop (opObjEquiv y) :=
  exists_rTopOpToLTop.{u}.choose_spec.2 y

private theorem areHomotopic_rTopOpToLTopRaw_rTopOpToLTop :
    AreHomotopic rTopOpToLTopRaw.{u} rTopOpToLTop.{u} :=
  exists_rTopOpToLTop.{u}.choose_spec.1

/-- `lTopToRTopOp ≫ rTopOpToLTop` is homotopic to `𝟙 LTop.{u}`. -/
theorem areHomotopic_lTopToRTopOp_comp :
    AreHomotopic (lTopToRTopOp.{u} ≫ rTopOpToLTop.{u}) (𝟙 (LTop.{u} : SSet.{u + 2})) := by
  have h1 : AreHomotopic (lTopToRTopOp.{u} ≫ rTopOpToLTop.{u})
      (lTopToRTopOpRaw.{u} ≫ rTopOpToLTop.{u}) :=
    areHomotopic_lTopToRTopOpRaw_lTopToRTopOp.symm.comp_right rTopOpToLTop.{u}
  have h2 : AreHomotopic (lTopToRTopOpRaw.{u} ≫ rTopOpToLTop.{u})
      (lTopToRTopOpRaw.{u} ≫ rTopOpToLTopRaw.{u}) :=
    areHomotopic_rTopOpToLTopRaw_rTopOpToLTop.symm.comp_left lTopToRTopOpRaw.{u}
  exact h1.trans (h2.trans lTopToRTopOpRaw_comp_rTopOpToLTopRaw)

/-- `rTopOpToLTop ≫ lTopToRTopOp` is homotopic to `𝟙 (rTop.{u}).op`. -/
theorem areHomotopic_rTopOpToLTop_comp :
    AreHomotopic (rTopOpToLTop.{u} ≫ lTopToRTopOp.{u})
      (𝟙 (rTop.{u} : SSet.{u + 2}).op) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have h1 : AreHomotopic (rTopOpToLTop.{u} ≫ lTopToRTopOp.{u})
      (rTopOpToLTopRaw.{u} ≫ lTopToRTopOp.{u}) :=
    areHomotopic_rTopOpToLTopRaw_rTopOpToLTop.symm.comp_right lTopToRTopOp.{u}
  have h2 : AreHomotopic (rTopOpToLTopRaw.{u} ≫ lTopToRTopOp.{u})
      (rTopOpToLTopRaw.{u} ≫ lTopToRTopOpRaw.{u}) :=
    areHomotopic_lTopToRTopOpRaw_lTopToRTopOp.symm.comp_left rTopOpToLTopRaw.{u}
  exact h1.trans (h2.trans rTopOpToLTopRaw_comp_lTopToRTopOpRaw)

/-- **HTT Corollary 6.3.1.8 (equivalence `LTop ≃ RTopᵒᵖ`).** `lTopToRTopOp` is a categorical
equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_lTopToRTopOp :
    SimplicialMap.IsCategoricalEquivalence lTopToRTopOp.{u} := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
    ⟨rTopOpToLTop.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_lTopToRTopOp_comp,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopOpToLTop_comp⟩)

/-- `rTopOpToLTop` is a categorical equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_rTopOpToLTop :
    SimplicialMap.IsCategoricalEquivalence rTopOpToLTop.{u} := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
    ⟨lTopToRTopOp.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopOpToLTop_comp,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_lTopToRTopOp_comp⟩)

/-- Opposite presentation `(LTop.{u}).op ⟶ rTop.{u}` of the anti-equivalence. -/
@[expose] def lTopOpToRTop :
    (LTop.{u} : SSet.{u + 2}).op ⟶ (rTop.{u} : SSet.{u + 2}) :=
  opFunctor.map lTopToRTopOp.{u} ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}

/-- Opposite inverse presentation `rTop.{u} ⟶ (LTop.{u}).op`. -/
@[expose] def rTopToLTopOp :
    (rTop.{u} : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  opFunctorCompOpFunctorIso.inv.app rTop.{u} ≫ opFunctor.map rTopOpToLTop.{u}

theorem isCategoricalEquivalence_lTopOpToRTop :
    SimplicialMap.IsCategoricalEquivalence lTopOpToRTop.{u} :=
  .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    ((SSet.categoricalEquivalences_op_iff _).2 isCategoricalEquivalence_lTopToRTopOp.categoricalEquivalences)
    (categoricalEquivalences.of_isIso _))

theorem isCategoricalEquivalence_rTopToLTopOp :
    SimplicialMap.IsCategoricalEquivalence rTopToLTopOp.{u} :=
  .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    ((SSet.categoricalEquivalences_op_iff _).2 isCategoricalEquivalence_rTopOpToLTop.categoricalEquivalences))

/-- **HTT Corollary 6.3.1.8 (homotopy category of ∞-categories).** In any localization `L` of
`SSet.{u + 2}` at categorical equivalences (in particular `categoricalEquivalences.Q`), `LTop.{u}`
and `(rTop.{u}).op` are canonically isomorphic. -/
def lTopIsoRTopOpInLocalization {D : Type*} [Category D] (L : SSet.{u + 2} ⥤ D)
    [L.IsLocalization SSet.categoricalEquivalences.{u + 2}] :
    L.obj (LTop.{u} : SSet.{u + 2}) ≅ L.obj (rTop.{u} : SSet.{u + 2}).op := by
  haveI : IsIso (L.map lTopToRTopOp.{u}) :=
    Localization.inverts L SSet.categoricalEquivalences.{u + 2} _
      isCategoricalEquivalence_lTopToRTopOp.categoricalEquivalences
  exact asIso (L.map lTopToRTopOp.{u})

/-- Uniqueness up to homotopy: any map `F : LTop.{u} ⟶ (rTop.{u}).op` realizing the canonical
bijection `lTopEquivRTopOpTargetIsoClasses` is homotopic to `lTopToRTopOp`. -/
theorem areHomotopic_lTopToRTopOp_of_realizes
    (F : (LTop.{u} : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    (hF : ∀ (S : SSet.{u + 2}) (f : S ⟶ (LTop.{u} : SSet.{u + 2})),
      lTopEquivRTopOpTargetIsoClasses S (functionSpaceIsoClass f) =
        functionSpaceIsoClass (f ≫ F)) :
    AreHomotopic F lTopToRTopOp.{u} := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  have h1 := hF LTop.{u} (𝟙 _)
  have h2 := lTopEquivRTopOpTargetIsoClasses_eq_postcomp (𝟙 (LTop.{u} : SSet.{u + 2}))
  rw [Category.id_comp] at h1 h2
  exact h1.symm.trans h2

/-! ### Explicit Action on Morphisms: Passing to Adjoints -/

/-- The vertex of `LTop.{u}` corresponding to an ∞-topos `X : SSet.{u + 1}`. -/
@[expose] def lTopVertexOf {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨catInfinity.vertexEquiv.symm ⟨X, hX.quasicategory⟩,
    (mem_LTop_vertex_iff _).2 (by rw [Equiv.apply_symm_apply]; exact hX)⟩

/-- The vertex of `rTop.{u}` corresponding to an ∞-topos `X : SSet.{u + 1}`. -/
@[expose] def rTopVertexOf {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  lTopVertexToRTop (lTopVertexOf hX)

/-- The edge `Δ[1] ⟶ LTop.{u}` represented by the inverse image `φ.inverseImage : Y ⟶ X` of a
geometric morphism `φ : GeometricMorphism.{u, u + 1} X Y`. -/
def GeometricMorphism.lTopEdge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := by
  let C : SmallQuasicategory.{u + 1} := ⟨Y, φ.targetTopos.quasicategory⟩
  let D : SmallQuasicategory.{u + 1} := ⟨X, φ.sourceTopos.quasicategory⟩
  have hLTop : IsLTopMorphism.{u} φ.inverseImage :=
    ⟨fun {K} _ q hq ↦ φ.adjunction.isColimitDiagram_comp q hq,
     fun K hK c hc ↦
       let : Y.Quasicategory := φ.targetTopos.quasicategory
       let : X.Quasicategory := φ.sourceTopos.quasicategory
       (isLeftExact_iff_preservesFiniteLimits φ.targetTopos.exists_finiteLimitDiagram
         φ.inverseImage).1 φ.leftExact hK hc⟩
  have hmem : SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.inverseImage) ∈
      LTop.{u}.obj (op ⦋1⦌) :=
    (mem_LTop_catInfinityEdgeOf_iff (C := C) (D := D) φ.inverseImage).2
      ⟨φ.targetTopos, φ.sourceTopos, hLTop⟩
  exact SSet.yonedaEquiv.symm ⟨_, hmem⟩

@[simp]
theorem GeometricMorphism.lTopEdge_comp_ι {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    φ.lTopEdge ≫ LTop.{u}.ι =
      catInfinityEdgeOf (C := ⟨Y, φ.targetTopos.quasicategory⟩)
        (D := ⟨X, φ.sourceTopos.quasicategory⟩) φ.inverseImage := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv φ.lTopEdge).1 = _
  unfold GeometricMorphism.lTopEdge
  simp only [Equiv.apply_symm_apply]

/-- The edge `Δ[1] ⟶ rTop.{u}` represented by the pushforward `φ.pushforward : X ⟶ Y` of a
geometric morphism `φ : GeometricMorphism.{u, u + 1} X Y`. -/
def GeometricMorphism.rTopEdge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := by
  let C : SmallQuasicategory.{u + 1} := ⟨X, φ.sourceTopos.quasicategory⟩
  let D : SmallQuasicategory.{u + 1} := ⟨Y, φ.targetTopos.quasicategory⟩
  have hmem : SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.pushforward) ∈
      rTop.{u}.obj (op ⦋1⦌) :=
    (mem_rTop_catInfinityEdgeOf_iff (C := C) (D := D) φ.pushforward).2
      ⟨φ.sourceTopos, φ.targetTopos, φ.inverseImage, φ.adjunction, φ.leftExact⟩
  exact SSet.yonedaEquiv.symm ⟨_, hmem⟩

@[simp]
theorem GeometricMorphism.rTopEdge_comp_ι {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    φ.rTopEdge ≫ rTop.{u}.ι =
      catInfinityEdgeOf (C := ⟨X, φ.sourceTopos.quasicategory⟩)
        (D := ⟨Y, φ.targetTopos.quasicategory⟩) φ.pushforward := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv φ.rTopEdge).1 = _
  unfold GeometricMorphism.rTopEdge
  simp only [Equiv.apply_symm_apply]

/-- Equivalent functors between small quasicategories determine homotopic edges of `Cat∞`. -/
private theorem areHomotopic_catInfinityEdgeOf_of_areEquivalentFunctors
    {C D C' D' : SmallQuasicategory.{v}} {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (h : AreEquivalentFunctors F F') :
    AreHomotopic (catInfinityEdgeOf F) (catInfinityEdgeOf F') := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  let vC := catInfinity.vertexEquiv.symm C
  let vD := catInfinity.vertexEquiv.symm D
  let vC' := catInfinity.vertexEquiv.symm C'
  let vD' := catInfinity.vertexEquiv.symm D'
  let mkEdge {A B : SmallQuasicategory.{v}} (k : A.1 ⟶ B.1) :
      Edge (catInfinity.vertexEquiv.symm A) (catInfinity.vertexEquiv.symm B) :=
    LeftExactInfinityCategories.functorEdge k
  have hHomEq {A B E : SmallQuasicategory.{v}} (k₁ : A.1 ⟶ B.1) (k₂ : B.1 ⟶ E.1) (k₃ : A.1 ⟶ E.1)
      (hk : AreHomotopic k₃ (k₁ ≫ k₂)) :
      HomotopyCategory.homMk (mkEdge k₁) ≫ HomotopyCategory.homMk (mkEdge k₂) =
        HomotopyCategory.homMk (mkEdge k₃) := by
    let : E.1.Quasicategory := E.2
    let comp := (mkEdge k₁).compStruct (mkEdge k₂)
    rw [HomotopyCategory.homMk_comp_homMk comp]
    apply (LeftExactInfinityCategories.homMk_eq_iff_areHomotopic_edgeFunctor _ _).2
    have hcomp := LeftExactInfinityCategories.areHomotopic_edgeFunctor_of_compStruct comp
    have h1 := LeftExactInfinityCategories.edgeFunctor_functorEdge_eq k₁
    have h2 := LeftExactInfinityCategories.edgeFunctor_functorEdge_eq k₂
    have h3 := LeftExactInfinityCategories.edgeFunctor_functorEdge_eq k₃
    refine hcomp.trans ?_
    rw [h1, h2, h3]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h4 : AreHomotopic (k₁ ≫ k₂) k₃ := hk.symm
    exact (h4.comp_right _).comp_left _
  have hsqEq : HomotopyCategory.homMk (mkEdge F) ≫ HomotopyCategory.homMk (mkEdge b) =
      HomotopyCategory.homMk (mkEdge a) ≫ HomotopyCategory.homMk (mkEdge F') :=
    (hHomEq F b (a ≫ F') hab.symm).trans (hHomEq a F' (a ≫ F') (.refl _)).symm
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq
    (mkEdge F) (mkEdge a) (mkEdge b) (mkEdge F') hsqEq
  refine areHomotopic_of_pointwise_isIso s ?_ ?_ fun x ↦ ?_
  · exact hs.left.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)
  · exact hs.right.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)
  · generalize hx : stdSimplex.obj₀Equiv x = j
    fin_cases j
    · have hx0 : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (hx.trans (Equiv.apply_symm_apply _ 0).symm)
      subst hx0
      have hl : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v + 1})) ≫ s =
          catInfinityEdgeOf a :=
        hs.top.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)
      rw [hl]
      exact (isIso_homMk_catInfinity_iff_categoricalEquivalences a).2 ha
    · have hx1 : x = stdSimplex.obj₀Equiv.symm 1 :=
        stdSimplex.obj₀Equiv.injective (hx.trans (Equiv.apply_symm_apply _ 1).symm)
      subst hx1
      have hr : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v + 1})) ≫ s =
          catInfinityEdgeOf b :=
        hs.bottom.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)
      rw [hr]
      exact (isIso_homMk_catInfinity_iff_categoricalEquivalences b).2 hb

/-- For every geometric morphism `φ : GeometricMorphism.{u, u + 1} X Y`, the `LTop`-edge of
`φ.inverseImage` and the opposite of the `rTop`-edge of `φ.pushforward` classify the same topos
fibration over `Δ[1]` (namely, the lifted adjunction correspondence of `φ`). -/
theorem GeometricMorphism.classifiesSameToposFibration_edges {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    ClassifiesSameToposFibration φ.lTopEdge ((stdSimplex.opIso ⦋1⦌).hom ≫ φ.rTopEdge) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  obtain ⟨M, hML, hMR⟩ := φ.adjunction
  let : X.Quasicategory := φ.sourceTopos.quasicategory
  let : Y.Quasicategory := φ.targetTopos.quasicategory
  let p : U.obj M.total ⟶ (Δ[1] : SSet.{u + 2}) :=
    U.map M.projection ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom
  have hpCart : IsCartesianFibration p :=
    isCartesianFibration_comp (isCartesianFibration_uliftFunctor_map M.cartesian)
      (isCartesianFibration_of_isIso _)
  have hpCo : IsCocartesianFibration p := by
    change IsCartesianFibration (opFunctor.map (U.map M.projection ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom))
    rw [Functor.map_comp]
    refine isCartesianFibration_comp ?_ (isCartesianFibration_of_isIso _)
    let uliftOpIsoLocal (A : SSet.{u + 1}) : U.obj A.op ≅ (U.obj A).op :=
      NatIso.ofComponents (fun d ↦ Equiv.toIso
        { toFun := fun x ↦ opObjEquiv.symm (ULift.up (opObjEquiv x.down))
          invFun := fun x ↦ ULift.up (opObjEquiv.symm (opObjEquiv x).down)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)
    have hnat : opFunctor.map (U.map M.projection) =
        (uliftOpIsoLocal M.total).inv ≫ U.map (opFunctor.map M.projection) ≫
          (uliftOpIsoLocal (Δ[1] : SSet.{u + 1})).hom := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hnat]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp (isCartesianFibration_uliftFunctor_map M.cocartesian)
        (isCartesianFibration_of_isIso _))
  -- Build the fiber isomorphisms for `p` over `0` and `1`
  let : PreservesLimitsOfShape WalkingCospan U := by unfold U SSet.uliftFunctor; infer_instance
  let fibIso (i : Fin 2) : U.obj (correspondenceFiber M.projection i) ≅ correspondenceFiber p i := by
    have pb := (IsPullback.of_hasPullback M.projection
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])).map U
    have pb' : IsPullback (U.map (pullback.fst M.projection _))
        (U.map (pullback.snd M.projection _) ≫ (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
        p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) :=
      pb.of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌)
        (uliftStdIso.{u + 1, u + 2} ⦋1⦌) (by simp) (by simp) (by simp [p])
        (by apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; fin_cases i <;> rfl)
    exact pb'.isoPullback
  -- Every fiber of `p` is essentially `(u + 1)`-small
  have hSmall : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1],
      IsEssentiallySmallQuasicategory.{u + 1} (pullback p s) := fun s ↦ by
    have hs : s = SSet.const (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv (SSet.yonedaEquiv s))) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
    rw [hs]
    generalize hidx : stdSimplex.obj₀Equiv (SSet.yonedaEquiv s) = j
    fin_cases j
    · exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
        ⟨⟨Y, inferInstance⟩, U.map M.source ≫ (fibIso 0).hom,
          .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
            (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence)
            (categoricalEquivalences.of_isIso _))⟩
    · exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
        ⟨⟨X, inferInstance⟩, U.map M.target ≫ (fibIso 1).hom,
          .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
            (categoricalEquivalences_uliftFunctor_map M.targetEquivalence)
            (categoricalEquivalences.of_isIso _))⟩
  -- `p` is classified as a coCartesian fibration by `χL` and as a Cartesian fibration by `χR`
  obtain ⟨χL, hχL⟩ := (exists_classifiesLargeCocartesianFibration_iff hpCo).2 hSmall
  obtain ⟨ψR, hψR⟩ := (exists_classifiesLargeCartesianFibration_iff hpCart).2 hSmall
  obtain ⟨χR, rfl⟩ := exists_eq_oppositeOfClassifier ψR
  -- Extract associated left and right of `IntervalCorrespondence.ofEdge p (𝟙 Δ[1])`:
  have : InnerFibration p := hpCart.innerFibration
  have : InnerFibration (pullback.snd p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u + 2})) 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hpCart).innerFibration
  have : InnerFibration (pullback.snd p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u + 2})) 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hpCart).innerFibration
  obtain ⟨gL, hgL⟩ := (IntervalCorrespondence.ofEdge p (𝟙 (Δ[1] : SSet.{u + 2}))).exists_isAssociatedLeft
    (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hpCo)
  obtain ⟨gR, hgR⟩ := (IntervalCorrespondence.ofEdge p (𝟙 (Δ[1] : SSet.{u + 2}))).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hpCart)
  -- `gL` is equivalent to `U.map φ.inverseImage` and `gR` is equivalent to `U.map φ.pushforward`
  -- because `p` is the projection of `M_U` (built in `isQuasicategoryLeftAdjoint_uliftFunctor_map`)!
  let hAdjU := LargeUniverseToposSheaves.isQuasicategoryLeftAdjoint_uliftFunctor_map φ.adjunction
  -- Wait: let's check `AreEquivalentFunctors gL (U.map φ.inverseImage)` and `AreEquivalentFunctors gR (U.map φ.pushforward)` directly!
  let M_U : IntervalCorrespondence (U.obj Y) (U.obj X) :=
    { total := U.obj M.total
      projection := p
      source := U.map M.source ≫ (fibIso 0).hom
      target := U.map M.target ≫ (fibIso 1).hom
      sourceEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence) (categoricalEquivalences.of_isIso _)
      targetEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.targetEquivalence) (categoricalEquivalences.of_isIso _) }
  have hMU_L : M_U.IsAssociatedLeft (U.map φ.inverseImage) := by
    obtain ⟨cyl, hcocart⟩ := hML
    -- Lift `cyl` via `U` (same 10 lines as `isQuasicategoryLeftAdjoint_uliftFunctor_map`)!
    let prodIso (A : SSet.{u + 1}) : U.obj A ⊗ (Δ[1] : SSet.{u + 2}) ≅ U.obj (A ⊗ (Δ[1] : SSet.{u + 1})) :=
      (Iso.refl _ ⊗ᵢ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).symm) ≪≫ Functor.Monoidal.μIso U A _
    refine ⟨⟨(prodIso Y).hom ≫ U.map cyl.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · change ((prodIso Y).hom ≫ U.map cyl.hom) ≫ U.map M.projection ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom = _
      rw [Category.assoc, ← U.map_comp_assoc, cyl.over]
      dsimp only [prodIso]
      rw [Iso.trans_hom, Category.assoc, Functor.Monoidal.μIso_hom, Functor.Monoidal.μ_snd_assoc]
      change (𝟙 (U.obj Y) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ snd _ _ ≫ _ = _
      rw [tensorHom_snd_assoc, Iso.inv_hom_id, Category.comp_id]
    · have h0 : IntervalCorrespondence.intervalFace (U.obj Y) 0 ≫ (prodIso Y).hom =
          U.map (IntervalCorrespondence.intervalFace Y 0) := by
        apply (cancel_mono (prodIso Y).inv).1; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        symm
        change U.map (lift (𝟙 Y) _) ≫ Functor.OplaxMonoidal.δ U Y _ ≫ (𝟙 _ ⊗ₘ (uliftStdIso _).hom) = _
        rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
        apply CartesianMonoidalCategory.hom_ext <;> [simp; (rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]; rfl)]
      rw [← Category.assoc, h0, ← U.map_comp, cyl.atSource]
      change U.map (M.source ≫ pullback.fst _ _) = (U.map M.source ≫ (fibIso 0).hom) ≫ pullback.fst p _
      rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← U.map_comp]
    · have h1 : IntervalCorrespondence.intervalFace (U.obj Y) 1 ≫ (prodIso Y).hom =
          U.map (IntervalCorrespondence.intervalFace Y 1) := by
        apply (cancel_mono (prodIso Y).inv).1; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        symm
        change U.map (lift (𝟙 Y) _) ≫ Functor.OplaxMonoidal.δ U Y _ ≫ (𝟙 _ ⊗ₘ (uliftStdIso _).hom) = _
        rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
        apply CartesianMonoidalCategory.hom_ext <;> [simp; (rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]; rfl)]
      rw [← Category.assoc, h1, ← U.map_comp, cyl.atTarget]
      change U.map (φ.inverseImage ≫ M.target ≫ pullback.fst _ _) =
        U.map φ.inverseImage ≫ (U.map M.target ≫ (fibIso 1).hom) ≫ pullback.fst p _
      rw [Category.assoc, IsPullback.isoPullback_hom_fst, U.map_comp, U.map_comp]
    · obtain ⟨y₀, rfl⟩ := ULift.up_surjective y
      have hEdge : IntervalCorrespondence.intervalEdge (ULift.up.{u + 2} y₀) ≫ (prodIso Y).hom =
          (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map (IntervalCorrespondence.intervalEdge y₀) := by
        apply (cancel_mono (prodIso Y).inv).1; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        symm
        change (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map (lift _ (𝟙 _)) ≫
          Functor.OplaxMonoidal.δ U Y _ ≫ (𝟙 _ ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) = _
        rw [← Category.assoc (U.map _), Functor.OplaxMonoidal.lift_δ]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst]; rfl
        · simp only [Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc, U.map_id]
          rw [Category.id_comp, Iso.inv_hom_id]
      rw [← Category.assoc, hEdge, Category.assoc, ← U.map_comp]
      let uliftOpIsoLocal (A : SSet.{u + 1}) : U.obj A.op ≅ (U.obj A).op :=
        NatIso.ofComponents (fun d ↦ Equiv.toIso
          { toFun := fun z ↦ opObjEquiv.symm (ULift.up (opObjEquiv z.down))
            invFun := fun z ↦ ULift.up (opObjEquiv.symm (opObjEquiv z).down)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)
      have hBase : IsCartesianEdge (U.map (opFunctor.map M.projection))
          ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
            U.map (opEdgeMap (IntervalCorrespondence.intervalEdge y₀ ≫ cyl.hom))) :=
        HigherToposTheory.AdjunctionUniverseLift.isCartesianEdge_ulift.{u + 1, u + 2}
          (opFunctor.map M.projection) _ (hcocart y₀)
      have hEdgeOp : opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          U.map (IntervalCorrespondence.intervalEdge y₀ ≫ cyl.hom)) ≫
          (uliftOpIsoLocal M.total).inv =
          (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
            U.map (opEdgeMap (IntervalCorrespondence.intervalEdge y₀ ≫ cyl.hom)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      have hPbOp : IsPullback (uliftOpIsoLocal M.total).inv
          (opFunctor.map p) (U.map (opFunctor.map M.projection))
          (opFunctor.map (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
            (uliftOpIsoLocal (Δ[1] : SSet.{u + 1})).inv) :=
        IsPullback.of_horiz_isIso ⟨by
          dsimp only [p]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl⟩
      change IsCartesianEdge (opFunctor.map p) _
      exact isCartesianEdge_of_isPullback hPbOp _ (hEdgeOp.symm ▸ hBase)
  have hMU_R : M_U.IsAssociatedRight (U.map φ.pushforward) := by
    obtain ⟨cyl, hcart⟩ := hMR
    let prodIso (A : SSet.{u + 1}) : U.obj A ⊗ (Δ[1] : SSet.{u + 2}) ≅ U.obj (A ⊗ (Δ[1] : SSet.{u + 1})) :=
      (Iso.refl _ ⊗ᵢ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).symm) ≪≫ Functor.Monoidal.μIso U A _
    refine ⟨⟨(prodIso X).hom ≫ U.map cyl.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change ((prodIso X).hom ≫ U.map cyl.hom) ≫ U.map M.projection ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom = _
      rw [Category.assoc, ← U.map_comp_assoc, cyl.over]
      dsimp only [prodIso]
      rw [Iso.trans_hom, Category.assoc, Functor.Monoidal.μIso_hom, Functor.Monoidal.μ_snd_assoc]
      change (𝟙 (U.obj X) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ snd _ _ ≫ _ = _
      rw [tensorHom_snd_assoc, Iso.inv_hom_id, Category.comp_id]
    · have h0 : IntervalCorrespondence.intervalFace (U.obj X) 0 ≫ (prodIso X).hom =
          U.map (IntervalCorrespondence.intervalFace X 0) := by
        apply (cancel_mono (prodIso X).inv).1; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        symm
        change U.map (lift (𝟙 X) _) ≫ Functor.OplaxMonoidal.δ U X _ ≫ (𝟙 _ ⊗ₘ (uliftStdIso _).hom) = _
        rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
        apply CartesianMonoidalCategory.hom_ext <;> [simp; (rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]; rfl)]
      rw [← Category.assoc, h0, ← U.map_comp, cyl.atSource]
      change U.map (φ.pushforward ≫ M.source ≫ pullback.fst _ _) =
        U.map φ.pushforward ≫ (U.map M.source ≫ (fibIso 0).hom) ≫ pullback.fst p _
      rw [Category.assoc, IsPullback.isoPullback_hom_fst, U.map_comp, U.map_comp]
    · have h1 : IntervalCorrespondence.intervalFace (U.obj X) 1 ≫ (prodIso X).hom =
          U.map (IntervalCorrespondence.intervalFace X 1) := by
        apply (cancel_mono (prodIso X).inv).1; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        symm
        change U.map (lift (𝟙 X) _) ≫ Functor.OplaxMonoidal.δ U X _ ≫ (𝟙 _ ⊗ₘ (uliftStdIso _).hom) = _
        rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
        apply CartesianMonoidalCategory.hom_ext <;> [simp; (rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]; rfl)]
      rw [← Category.assoc, h1, ← U.map_comp, cyl.atTarget]
      change U.map (M.target ≫ pullback.fst _ _) = (U.map M.target ≫ (fibIso 1).hom) ≫ pullback.fst p _
      rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← U.map_comp]
    · obtain ⟨x₀, rfl⟩ := ULift.up_surjective x
      have hEdge : IntervalCorrespondence.intervalEdge (ULift.up.{u + 2} x₀) ≫ (prodIso X).hom =
          (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map (IntervalCorrespondence.intervalEdge x₀) := by
        apply (cancel_mono (prodIso X).inv).1; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        symm
        change (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map (lift _ (𝟙 _)) ≫
          Functor.OplaxMonoidal.δ U X _ ≫ (𝟙 _ ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) = _
        rw [← Category.assoc (U.map _), Functor.OplaxMonoidal.lift_δ]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst]; rfl
        · simp only [Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc, U.map_id]
          rw [Category.id_comp, Iso.inv_hom_id]
      rw [← Category.assoc, hEdge, Category.assoc, ← U.map_comp]
      exact isCartesianEdge_comp (U.map M.projection) (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom _
        (HigherToposTheory.AdjunctionUniverseLift.isCartesianEdge_ulift.{u + 1, u + 2} M.projection _ (hcart x₀))
        (isCartesianEdge_of_isIso _ _)
  -- Compare `M_U` with `strictSectionIntervalCorrespondence p`, hence with `IntervalCorrespondence.ofEdge p (𝟙 Δ[1])`:
  let : InnerFibration p := hpCart.innerFibration
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : (U.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  let : (correspondenceFiber p 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : (correspondenceFiber p 1).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u + 2})) 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u + 2})) 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  have hMU_R_strict : ∃ gR₀, (strictSectionIntervalCorrespondence p).IsAssociatedRight gR₀ ∧
      AreEquivalentFunctors (U.map φ.pushforward) gR₀ := by
    obtain ⟨gR₀, hgR₀⟩ := (strictSectionIntervalCorrespondence p).exists_isAssociatedRight hpCart
    refine ⟨gR₀, hgR₀, M_U.target, M_U.source, M_U.targetEquivalence, M_U.sourceEquivalence, ?_⟩
    obtain ⟨H, hH⟩ := hgR₀
    let N : IntervalCorrespondence (correspondenceFiber p 0) (U.obj X) :=
      { total := U.obj M.total
        projection := p
        source := 𝟙 _
        target := M_U.target
        sourceEquivalence := categoricalEquivalences.id_mem _
        targetEquivalence := M_U.targetEquivalence }
    obtain ⟨G, hG⟩ := hMU_R
    have hN1 : N.IsAssociatedRight (U.map φ.pushforward ≫ M_U.source) := by
      refine ⟨⟨G.hom, G.over, ?_, G.atTarget⟩, hG⟩
      change IntervalCorrespondence.intervalFace (U.obj X) 0 ≫ G.hom =
        (U.map φ.pushforward ≫ M_U.source) ≫ 𝟙 _ ≫ pullback.fst _ _
      rw [G.atSource, Category.id_comp]; rfl
    have hN2 : N.IsAssociatedRight (M_U.target ≫ gR₀) := by
      refine ⟨⟨M_U.target ▷ _ ≫ H.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
      · have hHover : H.hom ≫ p = snd _ _ := H.over
        change (M_U.target ▷ _ ≫ H.hom) ≫ p = _
        rw [Category.assoc, hHover, whiskerRight_snd]
      · have hH0 : IntervalCorrespondence.intervalFace _ 0 ≫ H.hom =
            gR₀ ≫ pullback.fst p _ := by
          simpa only [IntervalCorrespondence.sourceInclusion, strictSectionIntervalCorrespondence,
            Category.id_comp] using H.atSource
        change IntervalCorrespondence.intervalFace _ 0 ≫ M_U.target ▷ _ ≫ H.hom =
          (M_U.target ≫ gR₀) ≫ 𝟙 _ ≫ pullback.fst _ _
        rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hH0, Category.id_comp,
          Category.assoc]
        simp only [M_U, Category.assoc]
      · have hH1 : IntervalCorrespondence.intervalFace _ 1 ≫ H.hom = pullback.fst p _ := by
          simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
            Category.id_comp] using H.atTarget
        change IntervalCorrespondence.intervalFace _ 1 ≫ M_U.target ▷ _ ≫ H.hom =
          M_U.target ≫ pullback.fst _ _
        rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hH1]
      · rw [← Category.assoc, intervalEdge_naturality_local]; exact hH _
    exact N.areHomotopic_of_isAssociatedRight hpCart hN1 hN2
  have hMU_L_strict : ∃ gL₀, (strictSectionIntervalCorrespondence p).IsAssociatedLeft gL₀ ∧
      AreEquivalentFunctors (U.map φ.inverseImage) gL₀ := by
    obtain ⟨gL₀, hgL₀⟩ := (strictSectionIntervalCorrespondence p).exists_isAssociatedLeft hpCo
    refine ⟨gL₀, hgL₀, M_U.source, M_U.target, M_U.sourceEquivalence, M_U.targetEquivalence, ?_⟩
    -- Dual of the above via `opposite`!
    obtain ⟨G, hG⟩ := hMU_L
    obtain ⟨H, hH⟩ := hgL₀
    let N : IntervalCorrespondence (U.obj Y) (correspondenceFiber p 1) :=
      { total := U.obj M.total
        projection := p
        source := M_U.source
        target := 𝟙 _
        sourceEquivalence := M_U.sourceEquivalence
        targetEquivalence := categoricalEquivalences.id_mem _ }
    have hN1 : N.IsAssociatedLeft (U.map φ.inverseImage ≫ M_U.target) := by
      refine ⟨⟨G.hom, G.over, G.atSource, ?_⟩, hG⟩
      change IntervalCorrespondence.intervalFace (U.obj Y) 1 ≫ G.hom =
        (U.map φ.inverseImage ≫ M_U.target) ≫ 𝟙 _ ≫ pullback.fst _ _
      rw [G.atTarget, Category.id_comp]; rfl
    have hN2 : N.IsAssociatedLeft (M_U.source ≫ gL₀) := by
      refine ⟨⟨M_U.source ▷ _ ≫ H.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
      · have hHover : H.hom ≫ p = snd _ _ := H.over
        change (M_U.source ▷ _ ≫ H.hom) ≫ p = _
        rw [Category.assoc, hHover, whiskerRight_snd]
      · have hH0 : IntervalCorrespondence.intervalFace _ 0 ≫ H.hom = pullback.fst p _ := by
          simpa only [IntervalCorrespondence.sourceInclusion, strictSectionIntervalCorrespondence,
            Category.id_comp] using H.atSource
        change IntervalCorrespondence.intervalFace _ 0 ≫ M_U.source ▷ _ ≫ H.hom =
          M_U.source ≫ pullback.fst _ _
        rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hH0]
      · have hH1 : IntervalCorrespondence.intervalFace _ 1 ≫ H.hom = gL₀ ≫ pullback.fst p _ := by
          simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
            Category.id_comp] using H.atTarget
        change IntervalCorrespondence.intervalFace _ 1 ≫ M_U.source ▷ _ ≫ H.hom =
          (M_U.source ≫ gL₀) ≫ 𝟙 _ ≫ pullback.fst _ _
        rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, hH1, Category.id_comp,
          Category.assoc]
        simp only [M_U, Category.assoc]
      · rw [← Category.assoc, intervalEdge_naturality_local]; exact hH _
    let : (correspondenceFiber p 1).op.Quasicategory := quasicategory_op
    exact areHomotopic_of_op_local (N.opposite.areHomotopic_of_isAssociatedRight
      ((N.isCartesianFibration_opposite_iff).2 hpCo)
      ((N.isAssociatedRight_opposite_iff _).2 hN1)
      ((N.isAssociatedRight_opposite_iff _).2 hN2))
  -- Now compare `χL` with `φ.lTopEdge ≫ LTop.ι`!
  obtain ⟨CL, DL, FL, hFL⟩ : ∃ (CL DL : SmallQuasicategory.{u + 1}) (FL : CL.1 ⟶ DL.1),
      (𝟙 (Δ[1] : SSet.{u + 2})) ≫ χL = catInfinityEdgeOf FL :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hEqL1 : AreEquivalentFunctors gL (U.map FL) :=
    hχL.areEquivalentFunctors_edge (𝟙 _) hgL hFL
  obtain ⟨gL₀, hgL₀, hEqL0⟩ := hMU_L_strict
  have hEqL_id : AreEquivalentFunctors gL gL₀ := by
    have hStrict := (isAssociatedLeft_ofEdge_iff_strictSection p (𝟙 _) gL).1 hgL
    let eTot : pullback p (𝟙 (Δ[1] : SSet.{u + 2})) ≅ U.obj M.total := asIso (pullback.fst p (𝟙 _))
    have heTot : eTot.hom ≫ p = pullback.snd p (𝟙 _) := by
      change pullback.fst p (𝟙 _) ≫ p = _; rw [pullback.condition, Category.comp_id]
    -- Transport `gL` along `eTot` to `strictSectionIntervalCorrespondence p`, then use uniqueness!
    let fibE (i : Fin 2) : correspondenceFiber (pullback.snd p (𝟙 _)) i ≅ correspondenceFiber p i :=
      asIso (pullback.map _ _ _ _ eTot.hom (𝟙 _) (𝟙 _) (by simp [heTot]) (by simp))
    have hAssocL : (strictSectionIntervalCorrespondence p).IsAssociatedLeft
        ((fibE 0).inv ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 0).hom ≫ gL ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 1).inv) ≫ (fibE 1).hom) := by
      obtain ⟨G, hG⟩ := hStrict
      refine ⟨⟨(fibE 0).inv ▷ _ ≫ G.hom ≫ eTot.hom, ?_, ?_, ?_⟩, fun z ↦ ?_⟩
      · have hGover : G.hom ≫ pullback.snd p (𝟙 _) = snd _ _ := G.over
        change ((fibE 0).inv ▷ _ ≫ G.hom ≫ eTot.hom) ≫ p = _
        rw [Category.assoc, Category.assoc, heTot, hGover, whiskerRight_snd]
      · have hG0 : IntervalCorrespondence.intervalFace _ 0 ≫ G.hom = pullback.fst _ _ := by
          simpa only [IntervalCorrespondence.sourceInclusion, strictSectionIntervalCorrespondence,
            Category.id_comp] using G.atSource
        change IntervalCorrespondence.intervalFace _ 0 ≫ (fibE 0).inv ▷ _ ≫ G.hom ≫ eTot.hom =
          𝟙 _ ≫ pullback.fst _ _
        rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, ← Category.assoc _ G.hom,
          hG0, Category.id_comp]
        have hf0 : (fibE 0).hom ≫ pullback.fst p _ = pullback.fst _ _ ≫ eTot.hom := pullback.lift_fst _ _ _
        rw [← hf0, Iso.inv_hom_id_assoc]
      · have hG1 : IntervalCorrespondence.intervalFace _ 1 ≫ G.hom =
            ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 0).hom ≫ gL ≫
              (SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 1).inv) ≫ pullback.fst _ _ := by
          simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
            Category.id_comp] using G.atTarget
        change IntervalCorrespondence.intervalFace _ 1 ≫ (fibE 0).inv ▷ _ ≫ G.hom ≫ eTot.hom =
          _ ≫ 𝟙 _ ≫ pullback.fst _ _
        rw [← Category.assoc, intervalFace_naturality_local, Category.assoc, ← Category.assoc _ G.hom,
          hG1, Category.id_comp, Category.assoc, Category.assoc]
        have hf1 : (fibE 1).hom ≫ pullback.fst p _ = pullback.fst _ _ ≫ eTot.hom := pullback.lift_fst _ _ _
        rw [← hf1]
        simp only [Category.assoc]
      · rw [← Category.assoc, intervalEdge_naturality_local, ← Category.assoc]
        have hpb : IsPullback eTot.inv p (pullback.snd p (𝟙 _)) (𝟙 _) :=
          IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, heTot]⟩
        apply isCocartesianEdge_of_isPullback hpb
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        exact hG _
    let : (correspondenceFiber p 1).op.Quasicategory := quasicategory_op
    have hHom := areHomotopic_of_op_local ((strictSectionIntervalCorrespondence p).opposite.areHomotopic_of_isAssociatedRight
      (((strictSectionIntervalCorrespondence p).isCartesianFibration_opposite_iff).2 hpCo)
      (((strictSectionIntervalCorrespondence p).isAssociatedRight_opposite_iff _).2 hAssocL)
      (((strictSectionIntervalCorrespondence p).isAssociatedRight_opposite_iff _).2 hgL₀))
    exact (AreEquivalentFunctors.of_iso ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 0).symm ≪≫ fibE 0)
      ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 1).symm ≪≫ fibE 1) (by simp)).trans
      (.of_areHomotopic hHom)
  let : CL.1.Quasicategory := CL.2
  let : DL.1.Quasicategory := DL.2
  let : (U.obj CL.1).Quasicategory := (quasicategory_ulift_iff _).2 CL.2
  let : (U.obj DL.1).Quasicategory := (quasicategory_ulift_iff _).2 DL.2
  have hFL_equiv : AreEquivalentFunctors FL φ.inverseImage :=
    .of_ulift (hEqL1.symm.trans (hEqL_id.trans hEqL0.symm))
  have hχL_hom : AreHomotopic χL (φ.lTopEdge ≫ LTop.{u}.ι) := by
    rw [GeometricMorphism.lTopEdge_comp_ι, ← Category.id_comp χL, hFL]
    exact areHomotopic_catInfinityEdgeOf_of_areEquivalentFunctors hFL_equiv
  -- Now compare `χR` with `((stdSimplex.opIso ⦋1⦌).hom ≫ φ.rTopEdge) ≫ rTop.ι`!
  have hopId : opEdgeMap (𝟙 (Δ[1] : SSet.{u + 2})) = (stdSimplex.opIso ⦋1⦌).inv := by
    rw [opEdgeMap, CategoryTheory.Functor.map_id, Category.comp_id]
  obtain ⟨CR, DR, FR, hFR⟩ : ∃ (CR DR : SmallQuasicategory.{u + 1}) (FR : CR.1 ⟶ DR.1),
      opEdgeMap (𝟙 (Δ[1] : SSet.{u + 2})) ≫ χR = catInfinityEdgeOf FR :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hEqR1 : AreEquivalentFunctors gR (U.map FR) :=
    hψR.areEquivalentFunctors_edge (𝟙 _) hgR hFR
  obtain ⟨gR₀, hgR₀, hEqR0⟩ := hMU_R_strict
  have hEqR_id : AreEquivalentFunctors gR gR₀ := by
    have hStrict := (isAssociatedRight_ofEdge_iff_strictSection p (𝟙 _) gR).1 hgR
    have hPbEquiv : CartesianFibrationsEquivalent (pullback.snd p (𝟙 (Δ[1] : SSet.{u + 2}))) p :=
      .of_iso (asIso (pullback.fst p (𝟙 _))) (by rw [asIso_hom, pullback.condition, Category.comp_id])
    have hS := areEquivalentFunctors_associatedRight_of_cartesianFibrationsEquivalent
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hpCart) hpCart
      hPbEquiv hStrict hgR₀
    exact (AreEquivalentFunctors.of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 1).symm
      (SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 _) 0).symm (by simp)).trans hS
  let : CR.1.Quasicategory := CR.2
  let : DR.1.Quasicategory := DR.2
  let : (U.obj CR.1).Quasicategory := (quasicategory_ulift_iff _).2 CR.2
  let : (U.obj DR.1).Quasicategory := (quasicategory_ulift_iff _).2 DR.2
  have hFR_equiv : AreEquivalentFunctors FR φ.pushforward :=
    .of_ulift (hEqR1.symm.trans (hEqR_id.trans hEqR0.symm))
  have hχR_hom : AreHomotopic χR (((stdSimplex.opIso ⦋1⦌).hom ≫ φ.rTopEdge) ≫ rTop.{u}.ι) := by
    have h1 : AreHomotopic ((stdSimplex.opIso ⦋1⦌).inv ≫ χR) (φ.rTopEdge ≫ rTop.{u}.ι) := by
      rw [← hopId, hFR, GeometricMorphism.rTopEdge_comp_ι]
      exact areHomotopic_catInfinityEdgeOf_of_areEquivalentFunctors hFR_equiv
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h1.comp_left (stdSimplex.opIso ⦋1⦌).hom
  -- Conclude `ClassifiesSameToposFibration φ.lTopEdge ((stdSimplex.opIso ⦋1⦌).hom ≫ φ.rTopEdge)`!
  have hCoFinal : ClassifiesLargeCocartesianFibration p (φ.lTopEdge ≫ LTop.{u}.ι) :=
    hχL.of_areHomotopic hχL_hom
  have hCartFinal : ClassifiesLargeCartesianFibration p
      (oppositeOfClassifier (((stdSimplex.opIso ⦋1⦌).hom ≫ φ.rTopEdge) ≫ rTop.{u}.ι)) :=
    hψR.of_areHomotopic (areHomotopic_oppositeOfClassifier_iff.2 hχR_hom)
  exact (classifiesSameToposFibration_iff_exists_toposFibration _ _).2
    ⟨_, p, hCoFinal.isToposFibration_iff_factorsThrough_LTop.2 ⟨φ.lTopEdge, rfl⟩,
      hCoFinal, hCartFinal⟩

/-- **Explicit action of `lTopToRTopOp` on geometric morphisms (passing to right adjoints).**
For every geometric morphism `φ : GeometricMorphism.{u, u + 1} X Y`, `lTopToRTopOp` sends the
`LTop`-edge of `φ.inverseImage` to an edge homotopic in `(rTop.{u}).op` to the opposite of the
`rTop`-edge of `φ.pushforward`. -/
theorem lTopToRTopOp_geometricMorphism_edge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    AreHomotopic (φ.lTopEdge ≫ lTopToRTopOp.{u}) (opEdgeMap φ.rTopEdge) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  rw [← lTopEquivRTopOpTargetIsoClasses_eq_postcomp]
  dsimp only [lTopEquivRTopOpTargetIsoClasses, Equiv.trans_apply]
  rw [(lTopEquivRTopOpIsoClasses_apply_iff _ _).2 φ.classifiesSameToposFibration_edges,
    opFunctorIsoClassesEquiv_apply]
  congr 1

/-- **Explicit action of `rTopOpToLTop` on geometric morphisms (passing to left adjoints).**
For every geometric morphism `φ : GeometricMorphism.{u, u + 1} X Y`, `rTopOpToLTop` sends the
opposite of the `rTop`-edge of `φ.pushforward` to an edge homotopic in `LTop.{u}` to the
`LTop`-edge of `φ.inverseImage`. -/
theorem rTopOpToLTop_geometricMorphism_edge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    AreHomotopic (opEdgeMap φ.rTopEdge ≫ rTopOpToLTop.{u}) φ.lTopEdge := by
  have h1 := (lTopToRTopOp_geometricMorphism_edge φ).symm.comp_right rTopOpToLTop.{u}
  have h2 := areHomotopic_lTopToRTopOp_comp.{u}.comp_left φ.lTopEdge
  rw [Category.comp_id] at h2
  exact h1.trans (by simpa only [Category.assoc] using h2)

/-- **Explicit action of `lTopToRTopOp` on every edge of `LTop.{u}`.**
Every edge `e : Δ[1] ⟶ LTop.{u}` represents a left-exact colimit-preserving functor `F : C ⟶ D`;
the image edge `opEdgeMap (e ≫ lTopToRTopOp)` in `rTop.{u}` represents a geometric morphism
`G : D ⟶ C` equivalent to any right adjoint of `F` (so `F` is left adjoint to a functor
equivalent to `G`). -/
theorem lTopToRTopOp_edge_isAdjoint (e : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :
    let F := catInfinityOneSimplexFunctor (SSet.yonedaEquiv (e ≫ LTop.{u}.ι))
    let eR : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
      opEdgeMap (e ≫ lTopToRTopOp.{u}) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}
    let G := edgeFunctor (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))
    ∃ G' : _ ⟶ _, IsQuasicategoryLeftAdjoint F G' ∧ AreEquivalentFunctors G' G := by
  intro F eR G
  obtain ⟨C, D, F₀, hF₀⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F₀ : C.1 ⟶ D.1),
      e ≫ LTop.{u}.ι = catInfinityEdgeOf F₀ := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hmem : SSet.yonedaEquiv (catInfinityEdgeOf F₀) ∈ LTop.{u}.obj (op ⦋1⦌) := by
    rw [← hF₀, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv e).property
  obtain ⟨hC, hD, hCol, hFin⟩ := (mem_LTop_catInfinityEdgeOf_iff F₀).1 hmem
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  obtain ⟨G₀, hAdj₀⟩ := PresentableAdjointFunctor.exists_rightAdjoint_of_preservesSmallColimits_inAmbient.{u, u + 1}
    F₀ (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hC)
    (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hD) hCol
  have hLex₀ : IsLeftExact F₀ :=
    (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F₀).2
      fun K hK c hc ↦ hFin K c hc
  let φ : GeometricMorphism.{u, u + 1} D.1 C.1 := ⟨hD, hC, G₀, F₀, hAdj₀, hLex₀⟩
  have heEq : e = φ.lTopEdge := by
    apply (cancel_mono LTop.{u}.ι).1
    rw [hF₀, GeometricMorphism.lTopEdge_comp_ι]
  have hHom : AreHomotopic eR φ.rTopEdge := by
    let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    have h1 := lTopToRTopOp_geometricMorphism_edge φ
    rw [← heEq] at h1
    have h2 := (h1.op.comp_left (stdSimplex.opIso.{u + 2} ⦋1⦌).inv).comp_right
      (opFunctorCompOpFunctorIso.hom.app rTop.{u})
    have hrhs : ((stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (opEdgeMap φ.rTopEdge)) ≫
        opFunctorCompOpFunctorIso.hom.app rTop.{u} = φ.rTopEdge := by
      have hop : opEdgeMap (opEdgeMap φ.rTopEdge) =
          φ.rTopEdge ≫ opFunctorCompOpFunctorIso.inv.app rTop.{u} := by
        have hinv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
            opFunctorCompOpFunctorIso.inv.app Δ[1] := by
          ext ⟨⟨n⟩⟩ x
          apply stdSimplex.ext
          intro i
          change ((x : (Δ[1] : SSet.{u + 2}) _⦋n⦌) i.rev.rev).rev.rev = (x : (Δ[1] : SSet.{u + 2}) _⦋n⦌) i
          rw [Fin.rev_rev, Fin.rev_rev]
        dsimp only [opEdgeMap]
        rw [Functor.map_comp, ← Category.assoc, hinv]
        exact (opFunctorCompOpFunctorIso.inv.naturality φ.rTopEdge).symm
      change opEdgeMap (opEdgeMap φ.rTopEdge) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u} = _
      rw [hop, Category.assoc]
      exact (congrArg (φ.rTopEdge ≫ ·) (opFunctorCompOpFunctorIso.app rTop.{u}).inv_hom_id).trans
        (Category.comp_id _)
    rwa [hrhs] at h2
  have hHomCat : AreHomotopic (eR ≫ rTop.{u}.ι) (catInfinityEdgeOf G₀) := by
    have h := hHom.comp_right rTop.{u}.ι
    rwa [GeometricMorphism.rTopEdge_comp_ι] at h
  -- Identify `eR ≫ rTop.ι` with `catInfinityEdgeOf G`
  have hGEdge : eR ≫ rTop.{u}.ι =
      catInfinityEdgeOf (C := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))))
        (D := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι)))) G := by
    change eR ≫ rTop.{u}.ι = ((catInfinity.edgeEquiv _ _).symm
      (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))))).val
    rw [Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hEqG : AreEquivalentFunctors G₀ G :=
    (AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic (hGEdge ▸ hHomCat)).symm
  -- Identify `F` with `F₀` up to `eqToHom` on domain and codomain, and transport `hAdj₀` to `F`!
  have hFsrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ LTop.{u}.ι))) = C := by
    rw [hF₀, ← stdSimplex.yonedaEquiv_δ_comp]
    exact ((catInfinity.edgeEquiv C D).symm F₀).property.1
  have hFtgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ LTop.{u}.ι))) = D := by
    rw [hF₀, ← stdSimplex.yonedaEquiv_δ_comp]
    exact ((catInfinity.edgeEquiv C D).symm F₀).property.2
  have hF_eq : F = eqToHom (congrArg Subtype.val hFsrc) ≫ F₀ ≫ eqToHom (congrArg Subtype.val hFtgt).symm := by
    have hEqEdge (A B : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D)
        (g : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
        (hg : g.val = ((catInfinity.edgeEquiv C D).symm F₀).val) :
        catInfinity.edgeEquiv A B g =
          eqToHom (congrArg Subtype.val hA) ≫ F₀ ≫ eqToHom (congrArg Subtype.val hB).symm := by
      subst hA hB
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have hge : g = (catInfinity.edgeEquiv _ _).symm F₀ := Subtype.ext hg
      rw [hge, Equiv.apply_symm_apply]
    exact hEqEdge _ _ hFsrc hFtgt _ ((Equiv.symm_apply_apply SSet.yonedaEquiv _).trans hF₀)
  let G' := eqToHom (congrArg Subtype.val hFtgt) ≫ G₀ ≫ eqToHom (congrArg Subtype.val hFsrc).symm
  refine ⟨G', ?_, ?_⟩
  · have hTrans : ∀ (A B : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D),
        IsQuasicategoryLeftAdjoint
          (eqToHom (congrArg Subtype.val hA) ≫ F₀ ≫ eqToHom (congrArg Subtype.val hB).symm)
          (eqToHom (congrArg Subtype.val hB) ≫ G₀ ≫ eqToHom (congrArg Subtype.val hA).symm) := by
      rintro A B rfl rfl
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hAdj₀
    rw [hF_eq]
    exact hTrans _ _ hFsrc hFtgt
  · have hEqG' : AreEquivalentFunctors G' G₀ :=
      ⟨eqToHom (congrArg Subtype.val hFtgt), eqToHom (congrArg Subtype.val hFsrc),
        categoricalEquivalences.of_isIso _, categoricalEquivalences.of_isIso _, by
        dsimp only [G']
        rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact .refl _⟩
    exact hEqG'.trans hEqG

end CanonicalEquivalence

end

end HigherToposTheory
