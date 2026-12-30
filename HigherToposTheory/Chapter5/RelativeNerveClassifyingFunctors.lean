module

public import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import all HigherToposTheory.Chapter3.CatInfinityOpposite
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability

/-!
# The functor that classifies a relative nerve

For a diagram `F` of ∞-categories, indexed by a small category `C`, the coCartesian fibration
`N_F(C) ⟶ N(C)` is classified by `N(F) : N(C) ⟶ Cat_∞`
(`RelativeNerve.classifiesCocartesianFibration_relativeNerveProjection`). This is
[HTT Proposition 3.2.5.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=222) (3) (April 9,
2017, printed p. 204, PDF p. 222) for `ClassifiesCocartesianFibration`, the corrected form of
Definition 3.3.2.2.

## Method

`RelativeNerve.isCartesianClassifiedBy_opposite_relativeNerve` says that the opposite of the
relative nerve is classified by the opposite of `N(Fᵒᵖ)`, where `Fᵒᵖ(c) = F(c)ᵒᵖ`. The functor
`N(Fᵒᵖ)` is homotopic to `N(F)` followed by `C ↦ Cᵒᵖ`
(`RelativeNerve.areHomotopic_strictQuasicategoryDiagramNerve_comp_catInfinityOpposite`), because
the two simplicial functors from `C` to the realized form of `Cat_∞` are equal.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open MarkedSSet in
private theorem cartesianFibrationsEquivalent_of_marked {S : SSet.{u}} {X Y : MarkedSSetOver S}
    (hX : markedAnodyne.rlp X.hom) (hY : markedAnodyne.rlp Y.hom) (f : X ⟶ Y)
    (hf : IsCartesianEquivalence f) :
    CartesianFibrationsEquivalent X.hom.hom Y.hom.hom := by
  obtain ⟨hp, hmX⟩ := (rlp_markedAnodyne_toSharp_iff X.left X.hom.hom).1 hX
  obtain ⟨hq, hmY⟩ := (rlp_markedAnodyne_toSharp_iff Y.left Y.hom.hom).1 hY
  have w : f.left.hom ≫ Y.hom.hom = X.hom.hom := congrArg Hom.hom (Over.w f)
  have he (e : (Δ[1] : SSet.{u}) ⟶ X.left.obj) (he : IsCartesianEdge X.hom.hom e) :
      IsCartesianEdge Y.hom.hom (e ≫ f.left.hom) :=
    (hmY _).1 (f.left.map_mem ((hmX e).2 he))
  exact ⟨f.left.hom, w, he, ((cartesianFibrationEquivalence_tfae hp hq f.left.hom w he).out 1 2).2
    fun s ↦ SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      ((cartesianEquivalence_iff_underlying_vertexFibers hX hY f).1 hf s)⟩

/-- The classification of a Cartesian fibration by a marked equivalence implies the classification
by an equivalence of Cartesian fibrations. -/
theorem IsCartesianClassifiedBy.classifiesLargeCartesianFibration {X S : SSet.{u + 1}} {p : X ⟶ S}
    {b : S ⟶ ambientOppositeCatInfinity.{u}} (h : IsCartesianClassifiedBy p b) :
    ClassifiesLargeCartesianFibration p b := by
  obtain ⟨hp, e, he⟩ := h
  refine ⟨hp, ?_⟩
  have pb := IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u}.hom
    (MarkedSSet.sharp.map b)
  have h₁ := cartesianFibrationsEquivalent_of_marked (MarkedSSet.rlp_markedAnodyne_naturalHom hp)
    (MarkedSSet.markedAnodyne.rlp.of_isPullback pb
      rlp_markedAnodyne_ambientMarkedUniversalProjection) e he
  have pb' := pb.map MarkedSSet.forget
  exact h₁.trans (.of_iso pb'.isoPullback pb'.isoPullback_hom_snd)

namespace RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- The unit `Cat∞ → Sing |Cat∞|` carries the opposite functor to `f ↦ fᵒᵖ` on the points of the
mapping spaces. -/
private theorem homPointEquiv_unit_opposite {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    catInfinity.homPointEquiv C D f ≫ cgGeometricRealizationAdjunction.unit.app _ ≫
        cgSingular.map (realizationOpIso.hom.app _ ≫
          cgGeometricRealization.map (oppositeMappingMap C D)) =
      catInfinity.homPointEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)
        (opFunctor.map f) ≫ cgGeometricRealizationAdjunction.unit.app _ := by
  let p := catInfinity.homPointEquiv C D f
  let η := cgGeometricRealizationAdjunction.{u + 1}.unit
  let R := cgGeometricRealization.{u + 1}
  rw [← homPointEquiv_oppositeMappingMap]
  change p ≫ _ = (Functor.LaxMonoidal.ε opFunctor ≫ opFunctor.map p ≫ oppositeMappingMap C D) ≫ _
  have h₁ := η.naturality p
  have h₂ := η.naturality (Functor.LaxMonoidal.ε opFunctor ≫ opFunctor.map p ≫
    oppositeMappingMap C D)
  change p ≫ η.app _ = η.app _ ≫ cgSingular.map (R.map p) at h₁
  change (Functor.LaxMonoidal.ε opFunctor ≫ opFunctor.map p ≫ oppositeMappingMap C D) ≫ η.app _ =
    η.app _ ≫ cgSingular.map (R.map _) at h₂
  rw [← Category.assoc, h₁, h₂, Category.assoc, ← Functor.map_comp, ← Category.assoc,
    realizationOp_naturality, realizationOp_one, Category.assoc]
  simp only [Functor.map_comp]
  rfl

private theorem strictQuasicategoryDiagramEnriched_opposite (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    strictQuasicategoryDiagramEnriched F hF ≫ catInfinityUnit ≫ singularOpposite =
      strictQuasicategoryDiagramEnriched (F ⋙ opFunctor) (fun c ↦ @quasicategory_op _ (hF c)) ≫
        catInfinityUnit := by
  refine EnrichedFunctor.ext SSet.{u + 1} (fun x ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro f
  let f' : (AsSmall.down.{u, u, u + 1}.obj x : C) ⟶ AsSmall.down.{u, u, u + 1}.obj y :=
    AsSmall.down.{u, u, u + 1}.map f
  exact congrArg (fun k : 𝟙_ SSet.{u + 1} ⟶ _ ↦ k.app d PUnit.unit)
    (homPointEquiv_unit_opposite (C := ⟨F.obj _, hF _⟩) (D := ⟨F.obj _, hF _⟩) (F.map f'))

/-- For a strict diagram `F` of ∞-categories, `N(F)` followed by `C ↦ Cᵒᵖ` is homotopic to the
nerve of the diagram of the opposite ∞-categories. -/
theorem areHomotopic_strictQuasicategoryDiagramNerve_comp_catInfinityOpposite (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    AreHomotopic (strictQuasicategoryDiagramNerve F hF ≫ catInfinityOpposite)
      (strictQuasicategoryDiagramNerve (F ⋙ opFunctor)
        (fun c ↦ @quasicategory_op _ (hF c))) := by
  have hF' (c : C) : (F.obj c).op.Quasicategory := @quasicategory_op _ (hF c)
  obtain ⟨g, hg₁, -⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityUnit_equivalence.{u}
  have h₁ : AreHomotopic (simplicialNerveFunctor.map catInfinityUnit.{u} ≫ g) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg₁
  have h₂ := (catInfinityOpposite_unit.{u}.comp_left (strictQuasicategoryDiagramNerve F hF)
    ).comp_right g
  have h₃ : strictQuasicategoryDiagramNerve F hF ≫ simplicialNerveFunctor.map catInfinityUnit ≫
      simplicialNerveFunctor.map singularOpposite =
        strictQuasicategoryDiagramNerve (F ⋙ opFunctor) hF' ≫
          simplicialNerveFunctor.map catInfinityUnit := by
    simp only [strictQuasicategoryDiagramNerve, Category.assoc, ← Functor.map_comp]
    rw [strictQuasicategoryDiagramEnriched_opposite]
  rw [h₃] at h₂
  have h₄ := h₁.comp_left (strictQuasicategoryDiagramNerve F hF ≫ catInfinityOpposite)
  have h₅ := h₁.comp_left (strictQuasicategoryDiagramNerve (F ⋙ opFunctor) hF')
  simp only [Category.assoc, Category.comp_id] at h₂ h₄ h₅
  exact h₄.symm.trans (h₂.trans h₅)

/-- **HTT Proposition 3.2.5.21 (3)** with the corrected Definition 3.3.2.2: for a strict diagram `F`
of ∞-categories, the coCartesian fibration `N_F(C) ⟶ N(C)` is classified by `N(F)`. -/
theorem classifiesCocartesianFibration_relativeNerveProjection (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    ClassifiesCocartesianFibration (relativeNerveProjection F)
      (strictQuasicategoryDiagramNerve F hF) := by
  have hp := isCocartesianFibration_relativeNerveProjection hF
  have h : ClassifiesCartesianFibration (S := (nerve C).op)
      (opFunctor.map (relativeNerveProjection F)) (strictQuasicategoryDiagramOppositeNerve F hF) :=
    (classifiesCartesianFibration_iff hp).2
      (isCartesianClassifiedBy_opposite_relativeNerve F hF).classifiesLargeCartesianFibration
  exact ⟨hp, h.of_areHomotopic
    ((areHomotopic_strictQuasicategoryDiagramNerve_comp_catInfinityOpposite F hF).symm.op.comp_right
      _)⟩

end RelativeNerve

end

end HigherToposTheory
