module

public import HigherToposTheory.Chapter6.SliceClassifyingTopos
public import HigherToposTheory.Chapter6.SlicewiseEquivalences

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceInverseImages
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.ReflectiveTopos
import Mathlib.CategoryTheory.Adjunction.Unique
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Étale geometric morphisms in a commutative triangle

[HTT Corollary 6.3.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637): let
`f : X ⟶ Y`, `g : Y ⟶ Z` and `h ≃ g ∘ f` be geometric morphisms of ∞-topoi, where `g` is étale.
Then `f` is étale if and only if `h` is étale. The ∞-topoi are in `SSet.{u + 1}` and have small
colimits indexed by `SSet.{u}`.

- `IsEtaleInverseImage.of_comp`: if `g^*` and `f^* ∘ g^*` are étale inverse images, then so is
  `f^*`.
- `GeometricMorphism.isEtale_iff_of_comp`: the corollary, for `h^* ≃ f^* ∘ g^*`.
- `GeometricMorphism.isEtale_iff_of_comp_pushforward`: the corollary for `h_* ≃ g_* ∘ f_*`.
- `GeometricMorphism.isEtale_comp_iff`: the case `h = g ∘ f`.

## The proof

The composite of étale morphisms is treated in `SlicewiseEquivalences`. For the converse, let
`Y = Z_{/V}`, and let `h_!` be the left adjoint of `h^*`. The section `1 ⟶ h^*(V)` given by `f^*` is
adjunct to an arrow `h_!(1) ⟶ V`, that is, to an object of `Z_{/V}`. Since `1` is final in `X` and
`Z_{/V} ⟶ Z` is a right fibration, `h_!` lifts to a functor `b : X ⟶ Z_{/V}` which sends `1` to this
object. With `h_!` also `b` is a slicewise equivalence, so its right adjoint `b^*` is an étale
inverse image. The inverse images `b^*` and `f^*` have the same restriction to `Z` and the same
section of `V`, so they are equivalent by the universal property of `Z_{/V}`
([HTT Proposition 6.3.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636)).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

section Units

variable {A X : SSet.{u}} [A.Quasicategory] [X.Quasicategory] {l : A ⟶ X} {r₁ r₂ : X ⟶ A}

private theorem exists_adjunction_unit {r : X ⟶ A} (η : AdjunctionUnitTransformation l r)
    (hη : η.IsUnit) : ∃ adj : mapHomotopyCategory l ⊣ mapHomotopyCategory r,
      ∀ a : A _⦋0⦌, adj.unit.app (HomotopyCategory.mk a) = homMk (homEdge η a) := by
  obtain ⟨adj, h⟩ := hη.hasPointwiseCounit.exists_adjunction
  refine ⟨adj, fun a ↦ (h a).trans (congrArg homMk (Edge.ext ?_))⟩
  exact SSet.yonedaEquiv.symm.injective ((η.component_yoneda a).trans (homEdge_yoneda η a).symm)

/-- Composition with the unit is bijective on morphisms of the homotopy category. -/
private theorem bijective_unit {r : X ⟶ A} (η : AdjunctionUnitTransformation l r)
    (hη : η.IsUnit) (a : A _⦋0⦌) (x : X _⦋0⦌) : Function.Bijective
      fun g : HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x ↦
        (homMk (homEdge η a) ≫ (mapHomotopyCategory r).map g :
          HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x)) := by
  obtain ⟨adj, hadj⟩ := exists_adjunction_unit η hη
  refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ ?_))
    (adj.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk x)).bijective
  exact (congrArg (· ≫ _) (hadj a).symm).trans (adj.homEquiv_unit ..).symm

/-- **Right adjoints are unique, compatibly with the units.** Let `η₁` be the unit of an adjunction
`l ⊣ r₁` and let `η₂ : 𝟙 ⟶ l ≫ r₂` be a transformation with the universal property of a unit in the
homotopy category. Then there is an equivalence `H : r₁ ⟶ r₂` with `η₁ ≫ H l = η₂`. -/
private theorem exists_homotopy_of_units (η₁ : AdjunctionUnitTransformation l r₁) (h₁ : η₁.IsUnit)
    (η₂ : AdjunctionUnitTransformation l r₂)
    (h₂ : ∀ (a : A _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x ↦
        (homMk (homEdge η₂ a) ≫ (mapHomotopyCategory r₂).map g :
          HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r₂.app (op ⦋0⦌) x))) :
    ∃ H : SSet.Homotopy r₁ r₂, (∀ x, IsIso (homMk (homEdge H x))) ∧
      ∀ a : A _⦋0⦌, (homMk (homEdge η₁ a) ≫ homMk (homEdge H (l.app (op ⦋0⦌) a)) :
        HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r₂.app (op ⦋0⦌) (l.app (op ⦋0⦌) a))) =
          homMk (homEdge η₂ a) := by
  obtain ⟨ε, hε, hbij⟩ := exists_counit η₁ h₁
  let K₁ : SSet.Homotopy r₁ (r₁ ≫ l ≫ r₂) := homotopyPrecomp r₁ η₂
  let K₂ : SSet.Homotopy (r₁ ≫ l ≫ r₂) r₂ := homotopyPostcomp r₂ ε
  obtain ⟨H, hH⟩ := exists_homotopy_comp K₁ K₂
  let L := mapHomotopyCategory l
  let R := mapHomotopyCategory r₂
  have hH' (x : X _⦋0⦌) : homMk (homEdge H x) =
      homMk (homEdge η₂ (r₁.app (op ⦋0⦌) x)) ≫ R.map (homMk (homEdge ε x)) := by
    rw [← hH]
    exact congrArg₂ (· ≫ ·) (congrArg homMk (homEdge_homotopyPrecomp r₁ η₂ x))
      (congrArg homMk (homEdge_homotopyPostcomp r₂ ε x))
  have key (a : A _⦋0⦌) (x : X _⦋0⦌)
      (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r₁.app (op ⦋0⦌) x)) :
      g ≫ homMk (homEdge H x) = homMk (homEdge η₂ a) ≫ R.map (L.map g ≫ homMk (homEdge ε x)) := by
    obtain ⟨g, rfl⟩ := exists_homMk_eq g
    refine (congrArg (homMk g ≫ ·) (hH' x)).trans (Eq.trans ?_
      (congrArg (homMk (homEdge η₂ a) ≫ ·)
        (R.map_comp (L.map (homMk g)) (homMk (homEdge ε x)))).symm)
    have h : homMk g ≫ homMk (homEdge η₂ (r₁.app (op ⦋0⦌) x)) =
        homMk (homEdge η₂ a) ≫ R.map (L.map (homMk g)) := homEdge_naturality η₂ g
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))
  have hb (a : A _⦋0⦌) (x : X _⦋0⦌) : Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r₁.app (op ⦋0⦌) x) ↦
        g ≫ homMk (homEdge H x) :=
    Eq.mpr (congrArg Function.Bijective (funext fun g ↦ key a x g)) ((h₂ a x).comp (hbij a x))
  refine ⟨H, fun x ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨s, hs⟩ := (hb (r₂.app (op ⦋0⦌) x) x).2 (𝟙 _)
    refine ⟨s, (hb (r₁.app (op ⦋0⦌) x) x).1 ?_, hs⟩
    change (_ ≫ s) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, show s ≫ _ = _ from hs, Category.comp_id, Category.id_comp]
  · refine (key a _ _).trans ((congrArg (fun g ↦ homMk (homEdge η₂ a) ≫ R.map g) (hε a)).trans ?_)
    exact (congrArg (homMk (homEdge η₂ a) ≫ ·) (R.map_id _)).trans (Category.comp_id _)

/-- Right adjoints of the same functor are homotopic. -/
private theorem areHomotopic_of_rightAdjoints (h₁ : IsQuasicategoryLeftAdjoint l r₁)
    (h₂ : IsQuasicategoryLeftAdjoint l r₂) : AreHomotopic r₁ r₂ := by
  obtain ⟨η₁, hη₁⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h₁
  obtain ⟨η₂, hη₂⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h₂
  obtain ⟨H, hH, -⟩ := exists_homotopy_of_units η₁ hη₁ η₂ (bijective_unit η₂ hη₂)
  exact areHomotopic_of_homotopy H hH

/-- Left adjoints of the same functor are homotopic. -/
private theorem areHomotopic_of_leftAdjoints {l' : A ⟶ X} {r : X ⟶ A}
    (h : IsQuasicategoryLeftAdjoint l r) (h' : IsQuasicategoryLeftAdjoint l' r) :
    AreHomotopic l l' := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).1 h
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l' r).1 h'
  obtain ⟨adj, -⟩ := η.exists_adjunction_postcompose hη A
  obtain ⟨adj', -⟩ := η'.exists_adjunction_postcompose hη' A
  let i := (adj.leftAdjointUniq adj').app (HomotopyCategory.mk (functionSpaceVertexEquiv A A (𝟙 A)))
  have hv (a : A ⟶ X) : ((ihom A).map a).app (op ⦋0⦌) (functionSpaceVertexEquiv A A (𝟙 A)) =
      functionSpaceVertexEquiv A X a := by
    rw [functionSpaceVertexEquiv_post, Category.id_comp]
  exact (areHomotopic_iff_nonempty_iso _ _).2 ⟨eqToIso (congrArg HomotopyCategory.mk (hv l).symm) ≪≫
    i ≪≫ eqToIso (congrArg HomotopyCategory.mk (hv l'))⟩

/-- The unit of a composite of two adjunctions. -/
private theorem exists_composite_unit {B : SSet.{u}} [B.Quasicategory] {k : B ⟶ A} {s : A ⟶ B}
    (θ : AdjunctionUnitTransformation k s) (hθ : θ.IsUnit) (η₁ : AdjunctionUnitTransformation l r₁)
    (h₁ : η₁.IsUnit) : ∃ ζ : AdjunctionUnitTransformation (k ≫ l) (r₁ ≫ s),
      (∀ b : B _⦋0⦌, homMk (homEdge ζ b) = homMk (homEdge θ b) ≫
        homMk ((homEdge η₁ (k.app (op ⦋0⦌) b)).map s)) ∧
      ∀ (b : B _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
        fun g : HomotopyCategory.mk ((k ≫ l).app (op ⦋0⦌) b) ⟶ HomotopyCategory.mk x ↦
          (homMk (homEdge ζ b) ≫ (mapHomotopyCategory (r₁ ≫ s)).map g :
            HomotopyCategory.mk b ⟶ HomotopyCategory.mk ((r₁ ≫ s).app (op ⦋0⦌) x)) := by
  let K : SSet.Homotopy (k ≫ s) ((k ≫ l) ≫ r₁ ≫ s) := homotopyPrecomp k (homotopyPostcomp s η₁)
  obtain ⟨ζ, hζ⟩ := exists_homotopy_comp θ K
  have hζ' (b : B _⦋0⦌) : homMk (homEdge ζ b) = homMk (homEdge θ b) ≫
      homMk ((homEdge η₁ (k.app (op ⦋0⦌) b)).map s) := by
    rw [← hζ]
    exact congrArg (homMk (homEdge θ b) ≫ ·) (congrArg homMk
      ((homEdge_homotopyPrecomp k (homotopyPostcomp s η₁) b).trans
        (homEdge_homotopyPostcomp s η₁ (k.app (op ⦋0⦌) b))))
  refine ⟨ζ, hζ', fun b x ↦ ?_⟩
  refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ ?_))
    ((bijective_unit θ hθ b (r₁.app (op ⦋0⦌) x)).comp
      (bijective_unit η₁ h₁ (k.app (op ⦋0⦌) b) x))
  obtain ⟨g, rfl⟩ := exists_homMk_eq g
  refine (congrArg (· ≫ _) (hζ' b)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (homMk (homEdge θ b) ≫ ·) ((mapHomotopyCategory s).map_comp
    (homMk (homEdge η₁ (k.app (op ⦋0⦌) b))) (homMk (g.map r₁))).symm

end Units

/-! ### Comparison of inverse image functors on a slice -/

section Sections

variable {X T : SSet.{u + 1}} {V : X _⦋0⦌}

private theorem const_curry {S K C : SSet.{u}} (h : S ⊗ K ⟶ C) (k : K _⦋0⦌) (B : SSet.{u}) :
    (SSet.const k : B ⟶ K) ≫ curry h =
      SSet.const (functionSpaceVertexEquiv S C (lift (𝟙 S) (SSet.const k) ≫ h)) := by
  rw [SSet.const_comp, ← curry_vertex, Equiv.apply_symm_apply]

private theorem nonempty_iso_of_areHomotopic_const {Y : SSet.{u}} [Y.Quasicategory] {a b : Y _⦋0⦌}
    (h : AreHomotopic (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const b)) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  have hc (z : Y _⦋0⦌) :
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z := by
    simp
  obtain ⟨e⟩ := h.nonempty_iso_app (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hc a).symm) ≪≫ e ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hc b))⟩

/-- Two inverse image functors `F` and `G` on the slice over `V` are homotopic if their restrictions
to `X` are homotopic and the homotopy `H` identifies their sections `1 ⟶ F(V)` and `1 ⟶ G(V)`. -/
private theorem areHomotopic_of_sections [X.Quasicategory] [(sliceOver V).Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (hT : IsInfinityTopos.{u, u + 1} T)
    {r : X ⟶ sliceOver V} (hr : IsInverseImageFunctor r)
    (η : AdjunctionUnitTransformation (sliceProj V) r) (hη : η.IsUnit)
    (α : Edge (sliceOne V) (r.app (op ⦋0⦌) V)) (hα : α.edge = (homEdge η (sliceOne V)).edge)
    {F G : sliceOver V ⟶ T} (hF : IsInverseImageFunctor F) (hG : IsInverseImageFunctor G)
    (H : SSet.Homotopy (r ≫ F) (r ≫ G)) (hH : ∀ x, IsIso (homMk (homEdge H x)))
    (k : HomotopyCategory.mk (F.app (op ⦋0⦌) (sliceOne V)) ⟶
      HomotopyCategory.mk (G.app (op ⦋0⦌) (sliceOne V)))
    (hk : homMk (α.map F) ≫ homMk (homEdge H V) = k ≫ homMk (α.map G)) : AreHomotopic F G := by
  have := hT.quasicategory_ambient
  have := functorSimplicialSet_quasicategory (sliceOver V) T
  have := quasicategory_inverseImageFunctors (sliceOver V) T
  have ho : IsFinal (sliceOver V) (sliceOne V) := isFinal_overcategoryVertex_id V
  let Φ := sectionComparison hr α ho T
  have hΦ : categoricalEquivalences Φ :=
    categoricalEquivalences_sectionComparison hX hT hr η hη α hα ho
  have : (sectionPairs V T).Quasicategory := quasicategory_sectionPairs hT V
  obtain ⟨k, rfl⟩ := exists_homMk_eq k
  obtain ⟨σ, hσ⟩ := exists_square_of_comp_eq _ _ _ _ hk
  let pt : SSet.{u + 1} := Δ[0]
  have hval {F : sliceOver V ⟶ T} (hF : IsInverseImageFunctor F) :
      (inverseImageFunctors (sliceOver V) T).ι.app (op ⦋0⦌) (inverseImageVertex hF) =
        functionSpaceVertexEquiv _ T F := inverseImageVertex_val hF
  have hres {F : sliceOver V ⟶ T} (hF : IsInverseImageFunctor F) :
      (((SSet.const (inverseImageVertex hF) : pt ⟶ _) ≫ Φ) ≫ pullback.snd _ _) ≫
        (inverseImageFunctors X T).ι = SSet.const (functionSpaceVertexEquiv X T (r ≫ F)) := by
    rw [Category.assoc, Category.assoc, sectionComparison_snd_assoc, inverseImageRestriction_ι,
      ← Category.assoc, SSet.const_comp, SSet.const_comp, hval hF, functionSpaceVertexEquiv_pre]
  have hsec {F : sliceOver V ⟶ T} (hF : IsInverseImageFunctor F) :
      (((SSet.const (inverseImageVertex hF) : pt ⟶ _) ≫ Φ) ≫ pullback.fst _ _) ≫
        (pointedObjects T).ι = SSet.const (functionSpaceVertexEquiv _ T
          (SSet.yonedaEquiv.symm (α.map F).edge)) := by
    rw [Category.assoc, Category.assoc, sectionComparison_fst_assoc,
      inverseImagePointedEvaluation_ι, ← Category.assoc, SSet.const_comp, SSet.const_comp,
      hval hF, functionSpaceVertexEquiv_pre, SSet.yonedaEquiv_symm_comp]
    rfl
  have hend (i : Fin 2) {B : SSet.{u + 1}} (h : (Δ[1] : SSet.{u + 1}) ⟶ B) :
      lift (𝟙 pt) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ snd pt (Δ[1] : SSet.{u + 1}) ≫ h =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ h := by
    rw [lift_snd_assoc]
  have hΦFG : AreHomotopic ((SSet.const (inverseImageVertex hF) : pt ⟶ _) ≫ Φ)
      ((SSet.const (inverseImageVertex hG) : pt ⟶ _) ≫ Φ) := by
    refine areHomotopic_sectionPairs hT (snd _ _ ≫ curry H.h) (snd _ _ ≫ curry σ) ?_ ?_ ?_ ?_ ?_
      fun x a ↦ ⟨_, _, homEdge H a, hH a, ?_⟩
    · refine (hend 0 _).trans ((const_curry _ _ _).trans (Eq.trans ?_ (hres hF).symm))
      exact congrArg (fun f ↦ SSet.const (functionSpaceVertexEquiv X T f)) H.h₀
    · refine (hend 1 _).trans ((const_curry _ _ _).trans (Eq.trans ?_ (hres hG).symm))
      exact congrArg (fun f ↦ SSet.const (functionSpaceVertexEquiv X T f)) H.h₁
    · refine (hend 0 _).trans ((const_curry _ _ _).trans (Eq.trans ?_ (hsec hF).symm))
      exact congrArg (fun f ↦ SSet.const (functionSpaceVertexEquiv _ T f)) hσ.left.symm
    · refine (hend 1 _).trans ((const_curry _ _ _).trans (Eq.trans ?_ (hsec hG).symm))
      exact congrArg (fun f ↦ SSet.const (functionSpaceVertexEquiv _ T f)) hσ.right.symm
    · rw [Category.assoc, Category.assoc]
      refine congrArg (snd _ _ ≫ ·) ?_
      refine (comp_evalAtVertex _ _).trans (Eq.trans ?_ (comp_evalAtVertex _ _).symm)
      rw [uncurry_curry, uncurry_curry]
      exact hσ.bottom.symm.trans (homEdge_yoneda H V)
    · rw [lift_snd_assoc, Category.id_comp, comp_evalAtVertex, uncurry_curry]
      exact homEdge_yoneda H a
  rw [SSet.const_comp, SSet.const_comp] at hΦFG
  obtain ⟨e⟩ := nonempty_iso_of_areHomotopic_const hΦFG
  have : (mapHomotopyCategory Φ).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences Φ hΦ
      ).isEquivalence_mapHomotopyCategory
  let e₁ : HomotopyCategory.mk (inverseImageVertex hF) ≅
      HomotopyCategory.mk (inverseImageVertex hG) := (mapHomotopyCategory Φ).preimageIso e
  exact (areHomotopic_iff_nonempty_iso F G).2
    ⟨eqToIso (congrArg HomotopyCategory.mk (hval hF).symm) ≪≫
      (mapHomotopyCategory (inverseImageFunctors (sliceOver V) T).ι).mapIso e₁ ≪≫
        eqToIso (congrArg HomotopyCategory.mk (hval hG))⟩

end Sections

/-! ### Étale inverse images of the slice -/

section Converse

variable {X T : SSet.{u + 1}} {V : X _⦋0⦌}

private theorem isInverseImageFunctor_of_categoricalEquivalences {Y Z : SSet.{u + 1}}
    [Y.Quasicategory] [Z.Quasicategory] {e : Y ⟶ Z} (he : categoricalEquivalences e) :
    IsInverseImageFunctor e :=
  ⟨fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq,
    isLeftExact_of_isCategoricalEquivalence (.of_categoricalEquivalences _ he)⟩

private theorem exists_homotopy_inverse_functor {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ e' : B ⟶ A, categoricalEquivalences e' ∧ AreHomotopic (e ≫ e') (𝟙 A) ∧
      AreHomotopic (e' ≫ e) (𝟙 B) := by
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨e', (categoricalEquivalences_iff_exists_inverse e').2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem homMk_eq_eqToHom_comp {Y : SSet.{u}} {x x' z : Y _⦋0⦌} (a : Edge x z)
    (b : Edge x' z) (h : x = x') (he : a.edge = b.edge) :
    homMk a = eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk b := by
  subst h
  rw [Edge.ext he, eqToHom_refl, Category.id_comp]

private theorem homMk_ofEq {Y K : SSet.{u}} {r : K ⟶ Y} {x : Y _⦋0⦌} {k k' : K _⦋0⦌}
    (a : Edge x (r.app (op ⦋0⦌) k)) (h : k = k') :
    homMk (a.ofEq rfl (congrArg (r.app (op ⦋0⦌)) h)) =
      homMk a ≫ eqToHom (congrArg (fun k ↦ HomotopyCategory.mk (r.app (op ⦋0⦌) k)) h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- A slicewise equivalence `b : T ⟶ Y` of ∞-topoi has a right adjoint, which is an étale inverse
image and the inverse image of a geometric morphism. -/
private theorem exists_rightAdjoint_of_slicewiseEquivalence {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (hT : IsInfinityTopos.{u, u + 1} T) {b : T ⟶ Y}
    (hb : IsSlicewiseEquivalence b) : ∃ G : Y ⟶ T, IsQuasicategoryLeftAdjoint b G ∧
      IsInverseImageFunctor G ∧ IsEtaleInverseImage G := by
  have := hY.quasicategory_ambient
  have := hT.quasicategory_ambient
  obtain ⟨t, ht⟩ := hT.connectivityAmbient.exists_isFinal
  obtain ⟨e, he, heb⟩ := hb.exists_equivalence_overcategory ht
  obtain ⟨π, hπ, -⟩ := hY.exists_geometricMorphism_slice (b.app (op ⦋0⦌) t)
  have := π.sourceTopos.quasicategory_ambient
  obtain ⟨e', he', h₁, h₂⟩ := exists_homotopy_inverse_functor he
  have hG : IsQuasicategoryLeftAdjoint b (π.inverseImage ≫ e') := by
    have h := isQuasicategoryLeftAdjoint_comp e _ e' _
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂) hπ
    rwa [heb] at h
  exact ⟨_, hG, (IsInverseImageFunctor.of_geometricMorphism π).comp
    (isInverseImageFunctor_of_categoricalEquivalences he'), hb.isEtaleInverseImage hG ht⟩

/-- An inverse image functor `F` on the slice over `V` is étale if its restriction to `X` is. -/
private theorem isEtaleInverseImage_of_slice (hT : IsInfinityTopos.{u, u + 1} T)
    (π : GeometricMorphism.{u, u + 1} (sliceOver V) X)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj V) π.inverseImage) {F : sliceOver V ⟶ T}
    (hF : IsInverseImageFunctor F) (h : IsEtaleInverseImage (π.inverseImage ≫ F)) :
    IsEtaleInverseImage F := by
  let r := π.inverseImage
  have hX := π.targetTopos
  have hA := π.sourceTopos
  have := hX.quasicategory_ambient
  have := hA.quasicategory_ambient
  have := hT.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  let α : Edge (sliceOne V) (r.app (op ⦋0⦌) V) := (homEdge η (sliceOne V)).ofEq rfl
    (congrArg (r.app (op ⦋0⦌)) (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V)))
  have ho : IsFinal (sliceOver V) (sliceOne V) := isFinal_overcategoryVertex_id V
  obtain ⟨t, ht⟩ := hT.connectivityAmbient.exists_isFinal
  obtain ⟨L, hL, hLs⟩ := h.exists_slicewiseEquivalence
  obtain ⟨ζ, hζ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  -- the isomorphism of final objects
  obtain ⟨tT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨tF⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (hF.isFinal ho)
    ).isTerminal_homotopyCategory
  let j : HomotopyCategory.mk t ≅ HomotopyCategory.mk (F.app (op ⦋0⦌) (sliceOne V)) :=
    tT.uniqueUpToIso tF
  -- the arrow `L(t) ⟶ V` adjunct to the section
  obtain ⟨a, ha⟩ := (bijective_unit ζ hζ t V).2 (j.hom ≫ homMk (α.map F))
  obtain ⟨a, rfl⟩ := exists_homMk_eq a
  have ha : homMk (homEdge ζ t) ≫ homMk (a.map (r ≫ F)) = j.hom ≫ homMk (α.map F) := ha
  -- the lift of `L` to the slice
  obtain ⟨b, hb, rfl⟩ : ∃ b : T ⟶ sliceOver V,
      b.app (op ⦋0⦌) t = overcategoryVertex a ∧ b ≫ sliceProj V = L := by
    have hl := ht.rightAnodyneExtensions_point (sliceProj V)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _))
    have sq : CommSq (SSet.const (overcategoryVertex a)) (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ T)
        (sliceProj V) L := ⟨by
      rw [SSet.const_comp, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex]⟩
    obtain ⟨⟨b, hb₁, hb₂⟩⟩ := (hl.sq_hasLift sq).exists_lift
    refine ⟨b, ?_, hb₂⟩
    rw [SSet.const_comp] at hb₁
    exact (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv hb₁).trans (SSet.yonedaEquiv_const _))
  have hbs : IsSlicewiseEquivalence b :=
    (isSlicewiseEquivalence_simplicialOvercategoryProjection _).comp_iff.1 hLs
  obtain ⟨G, hbG, hG, hGe⟩ := exists_rightAdjoint_of_slicewiseEquivalence hA hT hbs
  refine hGe.of_areHomotopic (AreHomotopic.symm ?_)
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hbG
  obtain ⟨ζ', hζ', hbij⟩ := exists_composite_unit θ hθ η hη
  obtain ⟨H, hH, hζH⟩ := exists_homotopy_of_units ζ hζ ζ' hbij
  -- the morphism from `b(t) = (L(t) ⟶ V)` to the final object of the slice
  obtain ⟨w, hw⟩ : ∃ w : Edge (b.app (op ⦋0⦌) t) (sliceOne V),
      (homMk (w.map (sliceProj V)) ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V))) :
        HomotopyCategory.mk _ ⟶ HomotopyCategory.mk V) = homMk a := by
    obtain ⟨tA⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ho).isTerminal_homotopyCategory
    obtain ⟨w, -⟩ := exists_homMk_eq (tA.from (HomotopyCategory.mk (b.app (op ⦋0⦌) t)))
    refine ⟨w, Eq.trans ?_ ((overEdge_comp_homMk V w).trans ?_)⟩
    · refine congrArg (homMk (w.map (sliceProj V)) ≫ ·) ?_
      exact (homMk_eq_eqToHom_comp _ (Edge.id V)
        (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V))
        (overVertexEdgeStruct_overcategoryVertex (Edge.id V))).trans
          ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id V)).trans (Category.comp_id _)) |>.symm
    · refine congrArg homMk (Edge.ext ?_)
      exact (congrArg (fun v ↦ (overVertexEdgeStruct V v).edge) hb).trans
        (overVertexEdgeStruct_overcategoryVertex a)
  refine areHomotopic_of_sections hX hT (IsInverseImageFunctor.of_geometricMorphism π) η hη α rfl
    hF hG H hH (j.inv ≫ homMk (homEdge θ t) ≫ homMk (w.map G)) ?_
  have hr : homMk (homEdge η (b.app (op ⦋0⦌) t)) ≫ homMk (a.map r) = homMk w ≫ homMk α := by
    have h₁ : homMk w ≫ homMk (homEdge η (sliceOne V)) =
        homMk (homEdge η (b.app (op ⦋0⦌) t)) ≫ homMk (w.map (sliceProj V ≫ r)) :=
      homEdge_naturality η w
    have h₂ : homMk (a.map r) = homMk (w.map (sliceProj V ≫ r)) ≫ eqToHom (congrArg
        (fun x ↦ HomotopyCategory.mk (r.app (op ⦋0⦌) x))
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V))) := by
      have h := congrArg (mapHomotopyCategory r).map hw.symm
      rw [Functor.map_comp, eqToHom_map] at h
      exact h
    have h₃ : homMk α = homMk (homEdge η (sliceOne V)) ≫ eqToHom (congrArg
        (fun x ↦ HomotopyCategory.mk (r.app (op ⦋0⦌) x))
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V))) :=
      homMk_ofEq (r := r) (homEdge η (sliceOne V))
        (simplicialOvercategoryProjection_overcategoryVertex (Edge.id V))
    rw [h₂, h₃, ← Category.assoc, ← Category.assoc, h₁]
  have hG' : homMk ((homEdge η (b.app (op ⦋0⦌) t)).map G) ≫ homMk (a.map (r ≫ G)) =
      homMk (w.map G) ≫ homMk (α.map G) :=
    ((mapHomotopyCategory G).map_comp _ _).symm.trans
      ((congrArg (mapHomotopyCategory G).map hr).trans ((mapHomotopyCategory G).map_comp _ _))
  have hHa : homMk (a.map (r ≫ F)) ≫ homMk (homEdge H V) =
      homMk (homEdge H ((b ≫ sliceProj V).app (op ⦋0⦌) t)) ≫ homMk (a.map (r ≫ G)) :=
    homEdge_naturality H a
  have key : (j.hom ≫ homMk (α.map F)) ≫ homMk (homEdge H V) =
      homMk (homEdge θ t) ≫ homMk (w.map G) ≫ homMk (α.map G) := by
    refine (congrArg (· ≫ homMk (homEdge H V)) ha.symm).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (homMk (homEdge ζ t) ≫ ·) hHa).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ homMk (a.map (r ≫ G))) ((hζH t).trans (hζ' t))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (homMk (homEdge θ t) ≫ ·) hG')
  rw [← cancel_epi j.hom, ← Category.assoc, key]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **Cancellation of étale inverse images.** Let `g : Z ⟶ Y` and `g ≫ f : Z ⟶ X` be étale inverse
images, where `X`, `Y` and `Z` are ∞-topoi and `f : Y ⟶ X` preserves small colimits and finite
limits. Then `f` is an étale inverse image. -/
theorem IsEtaleInverseImage.of_comp {X Y Z : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y) (hZ : IsInfinityTopos.{u, u + 1} Z) {g : Z ⟶ Y} {f : Y ⟶ X}
    (hg : IsEtaleInverseImage g) (hf : IsInverseImageFunctor f)
    (hgf : IsEtaleInverseImage (g ≫ f)) : IsEtaleInverseImage f := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  have := hZ.quasicategory_ambient
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨V, e, he, hV⟩ := hg
  obtain ⟨V, rfl⟩ : ∃ v : Z _⦋0⦌, SSet.const v = V :=
    ⟨SSet.yonedaEquiv V, (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)⟩
  obtain ⟨π, hπ, -⟩ := hZ.exists_geometricMorphism_slice V
  have := π.sourceTopos.quasicategory_ambient
  obtain ⟨e', he', h₁, -⟩ := exists_homotopy_inverse_functor he
  have hee : AreHomotopic (e ≫ e' ≫ f) f := by
    have := h₁.comp_right f
    rwa [Category.assoc, Category.id_comp] at this
  -- the functor on the slice
  have hF : IsEtaleInverseImage (e' ≫ f) := by
    refine isEtaleInverseImage_of_slice hX π hπ
      ((isInverseImageFunctor_of_categoricalEquivalences he').comp hf) (hgf.of_areHomotopic ?_)
    have h₂ := (areHomotopic_of_rightAdjoints hV hπ).comp_right (e' ≫ f)
    rw [Category.assoc] at h₂
    exact (hee.comp_left g).symm.trans h₂
  have heE : IsEtaleInverseImage e := by
    obtain ⟨e₁, h₃, h₄⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have hadj := isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₄)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₃)
    exact (IsSlicewiseEquivalence.of_categoricalEquivalences
      ((categoricalEquivalences_iff_exists_inverse e₁).2 ⟨e, h₄, h₃⟩)).isEtaleInverseImage hadj
        (isFinal_overcategoryVertex_id V)
  exact (heE.comp hF ht).of_areHomotopic hee

end Converse

/-! ### Étale geometric morphisms -/

section Topoi

variable {X Y Z : SSet.{u + 1}}

/-- **[HTT Corollary 6.3.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637).** Let
`f : X ⟶ Y`, `g : Y ⟶ Z` and `h : X ⟶ Z` be geometric morphisms of ∞-topoi with
`h^* ≃ f^* ∘ g^*`, where `g` is étale. Then `f` is étale if and only if `h` is étale. -/
theorem GeometricMorphism.isEtale_iff_of_comp (f : GeometricMorphism.{u, u + 1} X Y)
    (g : GeometricMorphism.{u, u + 1} Y Z) (h : GeometricMorphism.{u, u + 1} X Z)
    (hfg : AreHomotopic h.inverseImage (g.inverseImage ≫ f.inverseImage)) (hg : g.IsEtale) :
    f.IsEtale ↔ h.IsEtale := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  obtain ⟨t, ht⟩ := f.sourceTopos.connectivityAmbient.exists_isFinal
  refine ⟨fun hf ↦ IsEtaleInverseImage.of_areHomotopic (hg.comp hf ht) hfg.symm, fun hh ↦ ?_⟩
  exact IsEtaleInverseImage.of_comp f.sourceTopos f.targetTopos g.targetTopos hg
    (.of_geometricMorphism f) (IsEtaleInverseImage.of_areHomotopic hh hfg)

/-- **HTT Corollary 6.3.5.9**, for a triangle of direct images `h_* ≃ g_* ∘ f_*`, as in the
source. -/
theorem GeometricMorphism.isEtale_iff_of_comp_pushforward (f : GeometricMorphism.{u, u + 1} X Y)
    (g : GeometricMorphism.{u, u + 1} Y Z) (h : GeometricMorphism.{u, u + 1} X Z)
    (hfg : AreHomotopic h.pushforward (f.pushforward ≫ g.pushforward)) (hg : g.IsEtale) :
    f.IsEtale ↔ h.IsEtale := by
  have := f.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  refine isEtale_iff_of_comp f g h ?_ hg
  exact areHomotopic_of_leftAdjoints (h.adjunction.of_areHomotopic_right hfg)
    (f.comp g).adjunction

/-- For an étale geometric morphism `g`, the geometric morphism `f` is étale if and only if the
composite of `f` and `g` is étale. -/
theorem GeometricMorphism.isEtale_comp_iff (f : GeometricMorphism.{u, u + 1} X Y)
    {g : GeometricMorphism.{u, u + 1} Y Z} (hg : g.IsEtale) : (f.comp g).IsEtale ↔ f.IsEtale :=
  (isEtale_iff_of_comp f g (f.comp g) (.refl _) hg).symm

end Topoi

end

end HigherToposTheory
