module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.UniversalFiberTransport
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Terminal shift comparison following
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

Using the forward classifier map `f : Z ⟶ pullback ambientUniversalProjection.hom χ`
of `TransposedTriangle.classifierTriangles` (rather than an inverse map over the base),
each pullback fiber over a vertex `x` of `S`—and in particular each
`correspondenceFiber` at the four corners of the shift transport square—maps to the
chosen `modelAt χ x` on homotopy categories by lifting the projection
`f ≫ pullback.fst _ χ` to the universal fiber over `x` and composing with the
homotopy-category inverse to `universalFiberInclusion`. These functors are
categorical equivalences and carry canonical factorizations of that projection of `f`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false

section

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{v}} (a : A ⟶ B) (b : B ⟶ C) :
    mapHomotopyCategory (a ≫ b) = mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp a b)

/-- Lift `universalFiberInclusion y` to the strict fiber of `ambientUniversalProjection` over `y`. -/
private def universalFiberLift (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}) :
    (SSet.uliftFunctor.{v + 1, v}).obj (coherentNerveVertexEquiv
      ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv y)).unop.1 ⟶
      pullback ambientUniversalProjection.{v}.hom y :=
  pullback.lift (universalFiberInclusion y) (stdSimplex.isTerminalObj₀.from _)
    (universalFiberInclusion_comp y)

private theorem universalFiberLift_fst
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}) :
    universalFiberLift y ≫ pullback.fst ambientUniversalProjection.{v}.hom y =
      universalFiberInclusion y :=
  pullback.lift_fst _ _ _

private instance isEquivalence_universalFiberLift
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}) :
    (mapHomotopyCategory (universalFiberLift y)).IsEquivalence := by
  let C := (coherentNerveVertexEquiv ambientOppositeQuasicategories.{v}
    (SSet.yonedaEquiv y)).unop
  let : ((SSet.uliftFunctor.{v + 1, v}).obj C.1).Quasicategory :=
    (quasicategory_ulift_iff C.1).2 C.2
  let : InnerFibration (pullback.snd ambientUniversalProjection.{v}.hom y) :=
    (isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{v}.hom y)
      isCartesianFibration_ambientUniversalProjection).innerFibration
  let : (pullback ambientUniversalProjection.{v}.hom y).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd ambientUniversalProjection.{v}.hom y)
  exact isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categoricalEquivalences_lift_universalFiberInclusion y)

/-- Lift any map `g : A ⟶ ambientUniversalProjection.left` over a point `y` into the
strict universal fiber over `y`. -/
private def universalPointLift {A : SSet.{v + 1}}
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (g : A ⟶ ambientUniversalProjection.{v}.left)
    (hg : g ≫ ambientUniversalProjection.{v}.hom = stdSimplex.isTerminalObj₀.from A ≫ y) :
    A ⟶ pullback ambientUniversalProjection.{v}.hom y :=
  pullback.lift g (stdSimplex.isTerminalObj₀.from A) hg

private theorem universalPointLift_fst {A : SSet.{v + 1}}
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (g : A ⟶ ambientUniversalProjection.{v}.left)
    (hg : g ≫ ambientUniversalProjection.{v}.hom = stdSimplex.isTerminalObj₀.from A ≫ y) :
    universalPointLift y g hg ≫ pullback.fst ambientUniversalProjection.{v}.hom y = g :=
  pullback.lift_fst _ _ _

/-- The actual functor from `HomotopyCategory A` to the model ∞-category classified by `y`,
obtained by lifting `g` to the universal fiber and applying the inverse to
`universalFiberInclusion` on homotopy categories. -/
private def universalPointFunctor {A : SSet.{v + 1}}
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (g : A ⟶ ambientUniversalProjection.{v}.left)
    (hg : g ≫ ambientUniversalProjection.{v}.hom = stdSimplex.isTerminalObj₀.from A ≫ y) :
    HomotopyCategory A ⥤
      HomotopyCategory ((SSet.uliftFunctor.{v + 1, v}).obj (coherentNerveVertexEquiv
        ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv y)).unop.1) :=
  mapHomotopyCategory (universalPointLift y g hg) ⋙
    (mapHomotopyCategory (universalFiberLift y)).inv

private theorem universalPointFunctor_congr {A : SSet.{v + 1}}
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    {g₁ g₂ : A ⟶ ambientUniversalProjection.{v}.left} (h : g₁ = g₂)
    (hg₁ : g₁ ≫ ambientUniversalProjection.{v}.hom = stdSimplex.isTerminalObj₀.from A ≫ y)
    (hg₂ : g₂ ≫ ambientUniversalProjection.{v}.hom = stdSimplex.isTerminalObj₀.from A ≫ y) :
    universalPointFunctor y g₁ hg₁ = universalPointFunctor y g₂ hg₂ := by
  subst h
  rfl

private def universalPointFunctorLiftIso {A : SSet.{v + 1}}
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (g : A ⟶ ambientUniversalProjection.{v}.left)
    (hg : g ≫ ambientUniversalProjection.{v}.hom = stdSimplex.isTerminalObj₀.from A ≫ y) :
    universalPointFunctor y g hg ⋙ mapHomotopyCategory (universalFiberLift y) ≅
      mapHomotopyCategory (universalPointLift y g hg) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (mapHomotopyCategory (universalPointLift y g hg))
      (mapHomotopyCategory (universalFiberLift y)).asEquivalence.counitIso ≪≫
    Functor.rightUnitor _

private def universalPointFunctorInclusionIso {A : SSet.{v + 1}}
    (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (g : A ⟶ ambientUniversalProjection.{v}.left)
    (hg : g ≫ ambientUniversalProjection.{v}.hom = stdSimplex.isTerminalObj₀.from A ≫ y) :
    universalPointFunctor y g hg ⋙ mapHomotopyCategory (universalFiberInclusion y) ≅
      mapHomotopyCategory g :=
  Functor.isoWhiskerLeft (universalPointFunctor y g hg)
    (eqToIso (by rw [← universalFiberLift_fst y, mapHomotopyCategory_comp_eq])) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (universalPointFunctorLiftIso y g hg)
      (mapHomotopyCategory (pullback.fst ambientUniversalProjection.{v}.hom y)) ≪≫
    eqToIso (by rw [← mapHomotopyCategory_comp_eq, universalPointLift_fst])

end

section
variable {S Z : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v})
  {q : Z ⟶ S} {f : Z ⟶ pullback ambientUniversalProjection.{v}.hom χ}

private abbrev universalPoint (x : S _⦋0⦌) :
    (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v} :=
  SSet.const (χ.app (op ⦋0⦌) x)

private theorem fiberProjection_over (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (hw : j ≫ q = t ≫ SSet.const x) :
    (j ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ) ≫
        ambientUniversalProjection.{v}.hom =
      stdSimplex.isTerminalObj₀.from A ≫ universalPoint χ x := by
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc f, hf,
    ← Category.assoc, hw, Category.assoc, SSet.const_comp]
  exact congrArg (· ≫ universalPoint χ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Lift the projection `j ≫ f ≫ pullback.fst _ χ` on an arbitrary pullback fiber `A`
over `x` to the universal fiber over `universalPoint χ x`. -/
private def fiberUniversalLift (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    A ⟶ pullback ambientUniversalProjection.{v}.hom (universalPoint χ x) :=
  universalPointLift (universalPoint χ x)
    (j ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ)
    (fiberProjection_over χ hf x pb.w)

private theorem fiberUniversalLift_fst (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    fiberUniversalLift χ hf x pb ≫
        pullback.fst ambientUniversalProjection.{v}.hom (universalPoint χ x) =
      j ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ :=
  universalPointLift_fst _ _ _

/-- The actual functor on an arbitrary pullback fiber `A` over `x` to `modelAt χ x`,
using the forward classifier map `f` and the inverse to `universalFiberInclusion`
on homotopy categories. -/
private def fiberCornerFunctor (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    HomotopyCategory A ⥤ HomotopyCategory (modelAt χ x) :=
  universalPointFunctor (universalPoint χ x)
    (j ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ)
    (fiberProjection_over χ hf x pb.w)

private theorem fiberCornerFunctor_eq (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    fiberCornerFunctor χ hf x pb =
      mapHomotopyCategory (fiberUniversalLift χ hf x pb) ⋙
        (mapHomotopyCategory (universalFiberLift (universalPoint χ x))).inv :=
  rfl

private theorem fiberCornerFunctor_eq_of_over (hf : f ≫ pullback.snd _ χ = q)
    {m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v}}
    (hm : m.left = f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x))
    (hg : (j ≫ m.left) ≫ ambientUniversalProjection.{v}.hom =
      stdSimplex.isTerminalObj₀.from A ≫ universalPoint χ x) :
    fiberCornerFunctor χ hf x pb =
      universalPointFunctor (universalPoint χ x) (j ≫ m.left) hg :=
  universalPointFunctor_congr (universalPoint χ x) (congrArg (j ≫ ·) hm.symm) _ hg

/-- Reuse `TransportCorners.modelEquiv` and `UniversalFiberTransport` to show that
`fiberUniversalLift` is a categorical equivalence for any pullback fiber `A`. -/
private theorem categoricalEquivalences_fiberUniversalLift
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    categoricalEquivalences (fiberUniversalLift χ hf x pb) := by
  obtain ⟨d, hd, hdw⟩ := modelEquiv χ x
  let π : pullback (pullback.snd ambientUniversalProjection.{v}.hom χ)
      (SSet.const x : Δ[0] ⟶ S) ⟶
      pullback ambientUniversalProjection.{v}.hom (universalPoint χ x) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst ambientUniversalProjection.{v}.hom χ)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, SSet.const_comp]
        exact congrArg (· ≫ universalPoint χ x) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hdπ : d ≫ π = universalFiberLift (universalPoint χ x) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hdw, modelIn,
        pullback.lift_fst, universalFiberLift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hπ : categoricalEquivalences π :=
    categoricalEquivalences.of_precomp d π hd
      (hdπ.symm ▸ categoricalEquivalences_lift_universalFiberInclusion (universalPoint χ x))
  have hp := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{v}.hom χ)
    isCartesianFibration_ambientUniversalProjection
  have hb := categoricalEquivalences_baseChangeMap_of_categoricalFibrations
    hq.categoricalFibrations_of_arbitrary_base hp.categoricalFibrations_of_arbitrary_base
    hf he.categoricalEquivalences (SSet.const x : Δ[0] ⟶ S)
  have hfac : fiberUniversalLift χ hf x pb =
      pb.isoPullback.hom ≫ baseChangeMap hf (SSet.const x) ≫ π := by
    apply pullback.hom_ext
    · rw [fiberUniversalLift_fst, Category.assoc, Category.assoc, pullback.lift_fst,
        ← Category.assoc (baseChangeMap hf _), baseChangeMap_fst,
        ← Category.assoc pb.isoPullback.hom, ← Category.assoc pb.isoPullback.hom,
        pb.isoPullback_hom_fst, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfac]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hb hπ)

private theorem isEquivalence_fiberCornerFunctor
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    (fiberCornerFunctor χ hf x pb).IsEquivalence := by
  let : InnerFibration t := (isCartesianFibration_of_isPullback pb hq).innerFibration
  let : A.Quasicategory := quasicategory_of_innerFibration t
  let : InnerFibration
      (pullback.snd ambientUniversalProjection.{v}.hom (universalPoint χ x)) :=
    (isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{v}.hom (universalPoint χ x))
      isCartesianFibration_ambientUniversalProjection).innerFibration
  let : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ x)).Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd ambientUniversalProjection.{v}.hom (universalPoint χ x))
  have hu : (mapHomotopyCategory (fiberUniversalLift χ hf x pb)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_fiberUniversalLift χ hq hf he x pb)
  let e₁ := @Functor.asEquivalence _ _ _ _
    (mapHomotopyCategory (fiberUniversalLift χ hf x pb)) hu
  let e₂ := (mapHomotopyCategory (universalFiberLift (universalPoint χ x))).inv.asEquivalence
  exact (e₁.trans e₂).isEquivalence_functor

private def fiberCornerEquivalence
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    HomotopyCategory A ≌ HomotopyCategory (modelAt χ x) :=
  letI := isEquivalence_fiberCornerFunctor χ hq hf he x pb
  (fiberCornerFunctor χ hf x pb).asEquivalence

/-- Factorization of `fiberUniversalLift` through `fiberCornerFunctor` and `universalFiberLift`. -/
private def fiberCornerLiftIso (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    fiberCornerFunctor χ hf x pb ⋙
        mapHomotopyCategory (universalFiberLift (universalPoint χ x)) ≅
      mapHomotopyCategory (fiberUniversalLift χ hf x pb) :=
  universalPointFunctorLiftIso _ _ _

/-- Actual factorization of the projection `j ≫ f ≫ pullback.fst _ χ` through
`fiberCornerFunctor` and `universalFiberInclusion`. -/
private def fiberCornerInclusionIso (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    fiberCornerFunctor χ hf x pb ⋙
        mapHomotopyCategory (universalFiberInclusion (universalPoint χ x)) ≅
      mapHomotopyCategory (j ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ) :=
  universalPointFunctorInclusionIso _ _ _

/-- Actual factorization of `j ≫ f` in `pullback ambientUniversalProjection.hom χ`
through `fiberCornerFunctor` and `modelIn χ x`. -/
private def fiberCornerModelInIso (hf : f ≫ pullback.snd _ χ = q)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    fiberCornerFunctor χ hf x pb ⋙ mapHomotopyCategory (modelIn χ x) ≅
      mapHomotopyCategory (j ≫ f) := by
  let ι : pullback ambientUniversalProjection.{v}.hom (universalPoint χ x) ⟶
      pullback ambientUniversalProjection.{v}.hom χ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const x)
      (by rw [pullback.condition, Category.assoc, SSet.const_comp])
  have h₁ : universalFiberLift (universalPoint χ x) ≫ ι = modelIn χ x := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, universalFiberLift_fst, modelIn, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const, SSet.comp_const,
        modelIn, pullback.lift_snd]
  have h₂ : fiberUniversalLift χ hf x pb ≫ ι = j ≫ f := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, fiberUniversalLift_fst, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const, SSet.comp_const,
        Category.assoc, hf, pb.w, SSet.comp_const]
  exact Functor.isoWhiskerLeft (fiberCornerFunctor χ hf x pb)
      (eqToIso (by rw [← h₁, mapHomotopyCategory_comp_eq])) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (fiberCornerLiftIso χ hf x pb) (mapHomotopyCategory ι) ≪≫
    eqToIso (by rw [← mapHomotopyCategory_comp_eq, h₂])

/-- Arbitrary pullback fiber equivalence together with its actual factorization
by the projection of `f`. -/
private theorem actualFiberCorner
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    (x : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const x)) :
    let F := fiberCornerFunctor χ hf x pb
    let u := fiberUniversalLift χ hf x pb
    F.IsEquivalence ∧
      u ≫ pullback.fst ambientUniversalProjection.{v}.hom (universalPoint χ x) =
        j ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ ∧
      categoricalEquivalences u ∧
      F = mapHomotopyCategory u ⋙
        (mapHomotopyCategory (universalFiberLift (universalPoint χ x))).inv ∧
      Nonempty (F ⋙ mapHomotopyCategory (universalFiberInclusion (universalPoint χ x)) ≅
        mapHomotopyCategory (j ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ)) ∧
      Nonempty (F ⋙ mapHomotopyCategory (modelIn χ x) ≅ mapHomotopyCategory (j ≫ f)) :=
  ⟨isEquivalence_fiberCornerFunctor χ hq hf he x pb,
    fiberUniversalLift_fst χ hf x pb,
    categoricalEquivalences_fiberUniversalLift χ hq hf he x pb,
    rfl,
    ⟨fiberCornerInclusionIso χ hf x pb⟩,
    ⟨fiberCornerModelInIso χ hf x pb⟩⟩

/-! ### Specialization to correspondence fibers -/

private theorem correspondencePoint {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]}
    {b : Δ[1] ⟶ S} (pbM : IsPullback s g q b) (i : Fin 2) :
    IsPullback (pullback.fst g (pt i) ≫ s) (pullback.snd g (pt i)) q
      (SSet.const (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
  have pb := (IsPullback.of_hasPullback g (pt i)).paste_horiz pbM
  rw [pt, SSet.const_comp] at pb
  exact pb

private def correspondenceUniversalLift (hf : f ≫ pullback.snd _ χ = q)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    correspondenceFiber g i ⟶
      pullback ambientUniversalProjection.{v}.hom
        (universalPoint χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :=
  fiberUniversalLift χ hf _ (correspondencePoint pbM i)

private theorem correspondenceUniversalLift_fst (hf : f ≫ pullback.snd _ χ = q)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    correspondenceUniversalLift χ hf pbM i ≫
        pullback.fst ambientUniversalProjection.{v}.hom
          (universalPoint χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) =
      (pullback.fst g (pt i) ≫ s) ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ :=
  fiberUniversalLift_fst χ hf _ (correspondencePoint pbM i)

/-- The actual functor on `correspondenceFiber g i` to `modelAt` for an arbitrary
pullback `IsPullback s g q b` over an edge `b : Δ[1] ⟶ S`. -/
private def correspondenceCornerFunctor (hf : f ≫ pullback.snd _ χ = q)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    HomotopyCategory (correspondenceFiber g i) ⥤
      HomotopyCategory (modelAt χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :=
  fiberCornerFunctor χ hf _ (correspondencePoint pbM i)

private theorem isEquivalence_correspondenceCornerFunctor
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    (correspondenceCornerFunctor χ hf pbM i).IsEquivalence :=
  isEquivalence_fiberCornerFunctor χ hq hf he _ (correspondencePoint pbM i)

private def correspondenceCornerEquivalence
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    HomotopyCategory (correspondenceFiber g i) ≌
      HomotopyCategory (modelAt χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :=
  fiberCornerEquivalence χ hq hf he _ (correspondencePoint pbM i)

private def correspondenceCornerLiftIso (hf : f ≫ pullback.snd _ χ = q)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    correspondenceCornerFunctor χ hf pbM i ⋙
        mapHomotopyCategory (universalFiberLift
          (universalPoint χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))) ≅
      mapHomotopyCategory (correspondenceUniversalLift χ hf pbM i) :=
  fiberCornerLiftIso χ hf _ (correspondencePoint pbM i)

private def correspondenceCornerInclusionIso (hf : f ≫ pullback.snd _ χ = q)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    correspondenceCornerFunctor χ hf pbM i ⋙
        mapHomotopyCategory (universalFiberInclusion
          (universalPoint χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))) ≅
      mapHomotopyCategory
        ((pullback.fst g (pt i) ≫ s) ≫ f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ) :=
  fiberCornerInclusionIso χ hf _ (correspondencePoint pbM i)

private def correspondenceCornerModelInIso (hf : f ≫ pullback.snd _ χ = q)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2) :
    correspondenceCornerFunctor χ hf pbM i ⋙
        mapHomotopyCategory (modelIn χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) ≅
      mapHomotopyCategory ((pullback.fst g (pt i) ≫ s) ≫ f) :=
  fiberCornerModelInIso χ hf _ (correspondencePoint pbM i)

private theorem correspondenceCornerFunctor_eq_of_over (hf : f ≫ pullback.snd _ χ = q)
    {m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v}}
    (hm : m.left = f ≫ pullback.fst ambientUniversalProjection.{v}.hom χ)
    {M : SSet.{v + 1}} {s : M ⟶ Z} {g : M ⟶ Δ[1]} {b : Δ[1] ⟶ S}
    (pbM : IsPullback s g q b) (i : Fin 2)
    (hg : ((pullback.fst g (pt i) ≫ s) ≫ m.left) ≫ ambientUniversalProjection.{v}.hom =
      stdSimplex.isTerminalObj₀.from _ ≫
        universalPoint χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :
    correspondenceCornerFunctor χ hf pbM i =
      universalPointFunctor
        (universalPoint χ (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
        ((pullback.fst g (pt i) ≫ s) ≫ m.left) hg :=
  fiberCornerFunctor_eq_of_over χ hf hm _ (correspondencePoint pbM i) hg

end

/-! ### Row correspondence fibers of the terminal shift square -/

section
variable {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
  {f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ}

private def rowUniversalLift (hf : f ≫ pullback.snd _ χ = q)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    correspondenceFiber g i ⟶
      pullback ambientUniversalProjection.{u + 1}.hom (universalPoint χ (node e k i)) :=
  fiberUniversalLift χ hf (node e k i) (rowPoint q e k g w i)

private theorem rowUniversalLift_fst (hf : f ≫ pullback.snd _ χ = q)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    rowUniversalLift q e χ hf k g w i ≫
        pullback.fst ambientUniversalProjection.{u + 1}.hom (universalPoint χ (node e k i)) =
      intoTotal q e k g i ≫ f ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom χ :=
  fiberUniversalLift_fst χ hf (node e k i) (rowPoint q e k g w i)

/-- The actual functor on `correspondenceFiber g i` to `modelAt χ (node e k i)`
for row `k` of the shift square, using the forward classifier map `f`. -/
private def rowCornerFunctor (hf : f ≫ pullback.snd _ χ = q)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    HomotopyCategory (correspondenceFiber g i) ⥤ HomotopyCategory (modelAt χ (node e k i)) :=
  fiberCornerFunctor χ hf (node e k i) (rowPoint q e k g w i)

private theorem isEquivalence_rowCornerFunctor
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    (rowCornerFunctor q e χ hf k g w i).IsEquivalence :=
  isEquivalence_fiberCornerFunctor χ hq hf he (node e k i) (rowPoint q e k g w i)

private def rowCornerEquivalence
    (hq : IsCartesianFibration q) (hf : f ≫ pullback.snd _ χ = q)
    (he : SimplicialMap.IsCategoricalEquivalence f)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    HomotopyCategory (correspondenceFiber g i) ≌ HomotopyCategory (modelAt χ (node e k i)) :=
  fiberCornerEquivalence χ hq hf he (node e k i) (rowPoint q e k g w i)

private def rowCornerLiftIso (hf : f ≫ pullback.snd _ χ = q)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    rowCornerFunctor q e χ hf k g w i ⋙
        mapHomotopyCategory (universalFiberLift (universalPoint χ (node e k i))) ≅
      mapHomotopyCategory (rowUniversalLift q e χ hf k g w i) :=
  fiberCornerLiftIso χ hf (node e k i) (rowPoint q e k g w i)

private def rowCornerInclusionIso (hf : f ≫ pullback.snd _ χ = q)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    rowCornerFunctor q e χ hf k g w i ⋙
        mapHomotopyCategory (universalFiberInclusion (universalPoint χ (node e k i))) ≅
      mapHomotopyCategory
        (intoTotal q e k g i ≫ f ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom χ) :=
  fiberCornerInclusionIso χ hf (node e k i) (rowPoint q e k g w i)

private def rowCornerModelInIso (hf : f ≫ pullback.snd _ χ = q)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2) :
    rowCornerFunctor q e χ hf k g w i ⋙ mapHomotopyCategory (modelIn χ (node e k i)) ≅
      mapHomotopyCategory (intoTotal q e k g i ≫ f) :=
  fiberCornerModelInIso χ hf (node e k i) (rowPoint q e k g w i)

private theorem rowCornerFunctor_eq_of_over (hf : f ≫ pullback.snd _ χ = q)
    {m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1}}
    (hm : m.left = f ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom χ)
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
    (i : Fin 2)
    (hg : (intoTotal q e k g i ≫ m.left) ≫ ambientUniversalProjection.{u + 1}.hom =
      stdSimplex.isTerminalObj₀.from _ ≫ universalPoint χ (node e k i)) :
    rowCornerFunctor q e χ hf k g w i =
      universalPointFunctor (universalPoint χ (node e k i)) (intoTotal q e k g i ≫ m.left) hg :=
  fiberCornerFunctor_eq_of_over χ hf hm (node e k i) (rowPoint q e k g w i) hg

end

/-- Using the forward classifier map `f` of `TransposedTriangle.classifierTriangles`,
supply the four corner functors on the shift transport correspondence fibers to
`modelAt`, prove that they are equivalences, and record their actual factorizations
by the projection `m.left = f ≫ pullback.fst _ χ` of that very `f`. -/
private theorem cellCorners
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsCartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e) :
    let χ := inverseImages X
    let P := transport q e H h
    let r := pullback.snd q (row e 1)
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1}),
      ∃ (hf : f ≫ pullback.snd _ χ = q),
        SimplicialMap.IsCategoricalEquivalence f ∧
        m.left = f ≫ pullback.fst _ χ ∧
        (∀ t : Δ[2] ⟶ Z, ReadsTransposedTriangle (q ≫ χ) ambientLabel
          ambientMarkedEvaluation.diagram m t) ∧
        (∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
          IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
            (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m d))))) ∧
        (∀ i : Fin 2,
          let c₁ := rowCornerFunctor q e χ hf 1 r rfl i
          let u₁ := rowUniversalLift q e χ hf 1 r rfl i
          c₁.IsEquivalence ∧
          categoricalEquivalences u₁ ∧
          u₁ ≫ pullback.fst _ (universalPoint χ (node e 1 i)) =
            intoTotal q e 1 r i ≫ m.left ∧
          c₁ = mapHomotopyCategory u₁ ⋙
            (mapHomotopyCategory (universalFiberLift (universalPoint χ (node e 1 i)))).inv ∧
          Nonempty (c₁ ⋙ mapHomotopyCategory
              (universalFiberInclusion (universalPoint χ (node e 1 i))) ≅
            mapHomotopyCategory (intoTotal q e 1 r i ≫ m.left)) ∧
          Nonempty (c₁ ⋙ mapHomotopyCategory (modelIn χ (node e 1 i)) ≅
            mapHomotopyCategory (intoTotal q e 1 r i ≫ f))) ∧
        (∀ i : Fin 2,
          let c₀ := rowCornerFunctor q e χ hf 0 (P ≫ r) (transport_proj q e H h) i
          let u₀ := rowUniversalLift q e χ hf 0 (P ≫ r) (transport_proj q e H h) i
          c₀.IsEquivalence ∧
          categoricalEquivalences u₀ ∧
          u₀ ≫ pullback.fst _ (universalPoint χ (node e 0 i)) =
            intoTotal q e 0 (P ≫ r) i ≫ m.left ∧
          c₀ = mapHomotopyCategory u₀ ⋙
            (mapHomotopyCategory (universalFiberLift (universalPoint χ (node e 0 i)))).inv ∧
          Nonempty (c₀ ⋙ mapHomotopyCategory
              (universalFiberInclusion (universalPoint χ (node e 0 i))) ≅
            mapHomotopyCategory (intoTotal q e 0 (P ≫ r) i ≫ m.left)) ∧
          Nonempty (c₀ ⋙ mapHomotopyCategory (modelIn χ (node e 0 i)) ≅
            mapHomotopyCategory (intoTotal q e 0 (P ≫ r) i ≫ f))) := by
  intro χ P r
  obtain ⟨f, m, hf, he, hm, ht, hi⟩ := classifierTriangles hclass
  refine ⟨f, m, hf, he, hm, ht, hi, ?_, ?_⟩
  · intro i
    refine ⟨isEquivalence_rowCornerFunctor q e χ hq hf he 1 r rfl i,
      categoricalEquivalences_fiberUniversalLift χ hq hf he (node e 1 i) (rowPoint q e 1 r rfl i),
      (rowUniversalLift_fst q e χ hf 1 r rfl i).trans (congrArg (intoTotal q e 1 r i ≫ ·) hm.symm),
      rfl,
      ⟨rowCornerInclusionIso q e χ hf 1 r rfl i ≪≫
        eqToIso (congrArg mapHomotopyCategory (congrArg (intoTotal q e 1 r i ≫ ·) hm.symm))⟩,
      ⟨rowCornerModelInIso q e χ hf 1 r rfl i⟩⟩
  · intro i
    have hw := transport_proj q e H h
    refine ⟨isEquivalence_rowCornerFunctor q e χ hq hf he 0 (P ≫ r) hw i,
      categoricalEquivalences_fiberUniversalLift χ hq hf he (node e 0 i)
        (rowPoint q e 0 (P ≫ r) hw i),
      (rowUniversalLift_fst q e χ hf 0 (P ≫ r) hw i).trans
        (congrArg (intoTotal q e 0 (P ≫ r) i ≫ ·) hm.symm),
      rfl,
      ⟨rowCornerInclusionIso q e χ hf 0 (P ≫ r) hw i ≪≫
        eqToIso (congrArg mapHomotopyCategory
          (congrArg (intoTotal q e 0 (P ≫ r) i ≫ ·) hm.symm))⟩,
      ⟨rowCornerModelInIso q e χ hf 0 (P ≫ r) hw i⟩⟩

-- Moving witness: on the universal fiber classifying Δ[1], `fiberCornerFunctor` separates
-- two objects even up to isomorphism in the target homotopy category.
example :
    let C₁ : SmallQuasicategory.{0} := ⟨(Δ[1] : SSet.{0}), inferInstance⟩
    let x₀ : (ambientOppositeCatInfinity.{0}) _⦋0⦌ :=
      (coherentNerveVertexEquiv ambientOppositeQuasicategories.{0}).symm (op C₁)
    let S := (Δ[0] : SSet.{1})
    let s₀ : S _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let χ : S ⟶ ambientOppositeCatInfinity.{0} := SSet.const x₀
    let Z := pullback ambientUniversalProjection.{0}.hom χ
    let q : Z ⟶ S := pullback.snd ambientUniversalProjection.{0}.hom χ
    let pb : IsPullback (𝟙 Z) q q (SSet.const s₀) :=
      (stdSimplex.isTerminalObj₀.hom_ext (SSet.const s₀) (𝟙 S)).symm ▸ IsPullback.of_id_fst
    let F := fiberCornerFunctor χ (f := 𝟙 Z) (Category.id_comp q) s₀ pb
    ∃ a b : HomotopyCategory Z, ¬ Nonempty (F.obj a ≅ F.obj b) := by
  intro C₁ x₀ S s₀ χ Z q pb F
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{0}.hom χ)
      isCartesianFibration_ambientUniversalProjection
  have hF : F.IsEquivalence :=
    isEquivalence_fiberCornerFunctor χ hq (Category.id_comp q) (.of_isIso (𝟙 Z)) s₀ pb
  have hmodel : modelAt χ s₀ = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) := by
    have hconst : (SSet.const (χ.app (op ⦋0⦌) s₀) : Δ[0] ⟶ _) = SSet.const x₀ :=
      (SSet.const_comp s₀ χ).symm.trans (SSet.comp_const (SSet.const s₀) x₀)
    dsimp only [modelAt]
    rw [hconst, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have noIso : ∀ (M : SSet.{1}), M = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) →
      ∀ (G : HomotopyCategory Z ⥤ HomotopyCategory M), G.IsEquivalence →
      ∃ a b : HomotopyCategory Z, ¬ Nonempty (G.obj a ≅ G.obj b) := by
    rintro _ rfl G hG
    let : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})).Quasicategory :=
      (quasicategory_ulift_iff (Δ[1] : SSet.{0})).2 inferInstance
    let v₀ : HomotopyCategory ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) :=
      HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 0))
    let v₁ : HomotopyCategory ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) :=
      HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 1))
    refine ⟨G.objPreimage v₀, G.objPreimage v₁, ?_⟩
    rintro ⟨iso⟩
    have isov : v₀ ≅ v₁ := (G.objObjPreimageIso v₀).symm ≪≫ iso ≪≫ G.objObjPreimageIso v₁
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom isov.inv
    have h0 : (Δ[1] : SSet.{0}).δ 1 e.edge.down = stdSimplex.obj₀Equiv.symm 1 :=
      congrArg ULift.down e.src_eq
    have h1 : (Δ[1] : SSet.{0}).δ 0 e.edge.down = stdSimplex.obj₀Equiv.symm 0 :=
      congrArg ULift.down e.tgt_eq
    let w : (Δ[1] : SSet.{0}) ⟶ Δ[1] := SSet.yonedaEquiv.symm e.edge.down
    have hw1 : (stdSimplex.δ (1 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 1 := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge.down (1 : Fin 2)
      rw [h0, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    have hw0 : (stdSimplex.δ (0 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 0 := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge.down (0 : Fin 2)
      rw [h1, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    rcases stdSimplex_one_edge_eq_id_or_const w with hw | ⟨k, hw⟩
    · rw [hw, Category.comp_id, stdSimplex.δ_one_eq_const] at hw1
      exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hw1)
    · rw [hw, SSet.comp_const] at hw1 hw0
      exact (by decide : (1 : Fin 2) ≠ 0)
        (stdSimplex.obj₀Equiv.symm.injective (hw1.symm.trans hw0))
  exact noIso (modelAt χ s₀) hmodel F hF

end
end HigherToposTheory.ShiftSection
