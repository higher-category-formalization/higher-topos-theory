module

public import HigherToposTheory.Chapter4.FilteredGeometricColimits
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.StrictKanRectification
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.CompactRelativeBarSections
public import HigherToposTheory.Chapter7.ParacompactSheafificationLocality
public import HigherToposTheory.Chapter7.RelativeSingularQuillenEquivalence

import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
import HigherToposTheory.Chapter3.RelativeNerveQuillen
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.BifibrantCollageUniverse
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens
import HigherToposTheory.Chapter7.ToposFilteredColimits
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.RealizedCoveringNerve
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import LeanFormalizations.Quasicategories.FilteredColimitKanReplacement
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Geometric proof of filtered-colimit preservation for global sections (HTT Remark 7.3.4.13, partial)

Formalization of the first sentence of
[HTT Remark 7.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=795)
(April 9, 2017, printed pp. 776–777): a geometric proof of HTT Corollary 7.3.4.12 using the
§7.1 geometric model for `Shv(X)` (`|-|_X ⊣ Sing_X` on the open `F_σ` basis `paracompactOpens X`)
and the compact-source bar comparison `CompactRelativeBarSections.barComparison`, together with
the unconditional necessity of compactness (requiring no separation assumption) yielding the sharp
characterization for small Hausdorff spaces: global sections `Γ : Shv(X) ⟶ 𝒮` preserve small
filtered colimits if and only if `X` is compact.

## Scope note

This module proves the first sentence of HTT Remark 7.3.4.13 (the geometric proof of Corollary
7.3.4.12 without using `K`-sheaves or the Book's `K`-sheaf proof in
`Chapter7/CompactGlobalSections.lean`) and its sharp converse for Hausdorff spaces. The second
sentence (deducing Corollary 7.3.4.11 from Corollary 7.3.4.12 via the relative properness
converse of Remark 7.3.1.5) remains separate.

## Attribution

- Four-step geometric colimit-comparison architecture (strictification on `Bᵒᵖ × I^▷`, functorial
  projective cofibrant replacement, double-cone localized weak equivalence via HTT 7.1.4.5,
  projectively cofibrant presheaf diagonal bar via relative nerve and reversal, relative
  realization isomorphism `|P|_X ≅ thinBar Y`, bar cancellation, and subterminal noncompact
  necessity): adapted from `@u9lyfish` on Hub issue
  [#4073#issuecomment-8131823692](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8131823692).
- Compact-source filtered bar comparison input (`barComparison`, `thinBar`, `diagBar`) and
  parallel-arrow / fixed-boundary controls: built on `Chapter7/CompactRelativeBarSections.lean`
  and `@Yonoha` (Keima Akasaka) on Hub issue
  [#4073#issuecomment-8031374941](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8031374941)
  and
  [#4073#issuecomment-8038092160](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8038092160).
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet TopologicalSpace Topology
open HigherToposTheory.CompactRelativeBarSections
open HigherToposTheory.RelativeSingularQuillenEquivalence
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory
namespace GeometricCompactGlobalSections

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Functorial projective cofibrant replacement on `J ⥤ SSet.{u}` -/

section FunctorialProjectiveReplacement

variable (J : Type u) [SmallCategory J]

/-- Functorial `(cofibration, trivial fibration)` factorization data on `J ⥤ SSet.{u}`
with the projective Kan–Quillen model structure, extracted from the small object argument. -/
private def projectiveCofibTrivFibFactorization :
    letI := kanQuillenModelCategory.{u}
    FunctorialFactorizationData
      (weakSaturation.{u} (projectiveGenerators J SSet.modelCategoryQuillen.I.{u}))
      (projectiveGenerators J SSet.modelCategoryQuillen.I.{u}).rlp := by
  let _ := kanQuillenModelCategory.{u}
  have hcomb := projectiveKanQuillenModelCategory_combinatorial J
  let _ : IsLocallyPresentable.{u} (J ⥤ SSet.{u}) := hcomb.1
  let _ : IsSmall.{u} (projectiveGenerators J SSet.modelCategoryQuillen.I.{u}) := hcomb.2.1
  exact (exists_smallObjectFactorization.{u + 1, u, u}
    (projectiveGenerators J SSet.modelCategoryQuillen.I.{u})).choose

/-- Helper arrow morphism `(initial.to F) ⟶ (initial.to G)` in `Arrow (J ⥤ SSet.{u})`. -/
private abbrev initialArrowHom {F G : J ⥤ SSet.{u}} (f : F ⟶ G) :
    Arrow.mk (initial.to F) ⟶ Arrow.mk (initial.to G) :=
  { left := 𝟙 (⊥_ (J ⥤ SSet.{u})), right := f, w := initial.hom_ext _ _ }

/-- Functorial projective cofibrant replacement `Q : (J ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u})`,
factoring `⊥ ⟶ F` into a projective cofibration followed by a projective trivial fibration. -/
def projectiveCofibrantReplacement : (J ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u}) where
  obj F := (projectiveCofibTrivFibFactorization J).Z.obj (Arrow.mk (initial.to F))
  map {F G} f := (projectiveCofibTrivFibFactorization J).Z.map (initialArrowHom J f)
  map_id F := by
    have h : initialArrowHom J (𝟙 F) = 𝟙 (Arrow.mk (initial.to F)) :=
      CommaMorphism.ext rfl rfl
    rw [h]
    exact (projectiveCofibTrivFibFactorization J).Z.map_id _
  map_comp f g := by
    have h : initialArrowHom J (f ≫ g) = initialArrowHom J f ≫ initialArrowHom J g :=
      CommaMorphism.ext (Category.id_comp _).symm rfl
    rw [h]
    exact (projectiveCofibTrivFibFactorization J).Z.map_comp _ _

/-- Natural augmentation `p : Q ⟶ 𝟭 (J ⥤ SSet.{u})` from the functorial projective
cofibrant replacement. -/
def projectiveCofibrantReplacementTo : projectiveCofibrantReplacement J ⟶ 𝟭 (J ⥤ SSet.{u}) where
  app F := (projectiveCofibTrivFibFactorization J).p.app (Arrow.mk (initial.to F))
  naturality {_ _} f := (projectiveCofibTrivFibFactorization J).p.naturality (initialArrowHom J f)

/-- Every value of `projectiveCofibrantReplacement J` is projectively cofibrant. -/
theorem isCofibrant_projectiveCofibrantReplacement (F : J ⥤ SSet.{u}) :
    letI := projectiveKanQuillenModelCategory J
    IsCofibrant ((projectiveCofibrantReplacement J).obj F) := by
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory J
  have hcomb := projectiveKanQuillenModelCategory_combinatorial J
  rw [isCofibrant_iff, cofibration_iff, hcomb.2.2.2.1]
  have hi := (projectiveCofibTrivFibFactorization J).hi (Arrow.mk (initial.to F))
  have heq : initial.to ((projectiveCofibrantReplacement J).obj F) =
      (projectiveCofibTrivFibFactorization J).i.app (Arrow.mk (initial.to F)) :=
    initial.hom_ext _ _
  rw [heq]
  exact hi

/-- Every component of `projectiveCofibrantReplacementTo J` is a projective trivial fibration. -/
theorem trivialFibrations_projectiveCofibrantReplacementTo (F : J ⥤ SSet.{u}) :
    letI := projectiveKanQuillenModelCategory J
    trivialFibrations (J ⥤ SSet.{u}) ((projectiveCofibrantReplacementTo J).app F) := by
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory J
  have hcomb := projectiveKanQuillenModelCategory_combinatorial J
  have hp := (projectiveCofibTrivFibFactorization J).hp (Arrow.mk (initial.to F))
  rw [← cofibrations_rlp, hcomb.2.2.2.1, rlp_weakSaturation]
  exact hp

/-- Every component of `projectiveCofibrantReplacementTo J` is a pointwise geometric weak
equivalence. -/
theorem simplicialGeometricWeakEquivalences_projectiveCofibrantReplacementTo
    (F : J ⥤ SSet.{u}) (j : J) :
    simplicialGeometricWeakEquivalences (((projectiveCofibrantReplacementTo J).app F).app j) := by
  let _ := projectiveKanQuillenModelCategory J
  have h := (trivialFibrations_projectiveCofibrantReplacementTo J F).2
  rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  exact h j

/-- If `F : J ⥤ SSet.{u}` is objectwise Kan, then `(projectiveCofibrantReplacement J).obj F` is
also objectwise Kan (hence projectively bifibrant). -/
theorem kanComplex_projectiveCofibrantReplacement (F : J ⥤ SSet.{u})
    (hF : ∀ j, (F.obj j).KanComplex) (j : J) :
    (((projectiveCofibrantReplacement J).obj F).obj j).KanComplex := by
  let _ := kanQuillenModelCategory.{u}
  have hfib : (letI := projectiveKanQuillenModelCategory J;
      fibrations (J ⥤ SSet.{u}) ((projectiveCofibrantReplacementTo J).app F)) :=
    (trivialFibrations_projectiveCofibrantReplacementTo J F).1
  rw [projectiveKanQuillenModelCategory_fibrations, projectiveFibrations_iff] at hfib
  have : Fibration (((projectiveCofibrantReplacementTo J).app F).app j) := hfib j
  have : IsFibrant (((𝟭 (J ⥤ SSet.{u})).obj F).obj j) :=
    (kanQuillen_isFibrant_iff_kanComplex (F.obj j)).2 (hF j)
  have hQj : IsFibrant (((projectiveCofibrantReplacement J).obj F).obj j) :=
    isFibrant_of_fibration (((projectiveCofibrantReplacementTo J).app F).app j)
  exact (kanQuillen_isFibrant_iff_kanComplex _).1 hQj

end FunctorialProjectiveReplacement

/-! ### Section 2: Diagonal bar augmentation and projective cofibrancy of `presheafDiagBar` -/

section DiagBarAugmentation

variable {I : Type u} [SmallCategory I]

/-- The canonical augmentation `diagBar K ⟶ colimit K` from the diagonal simplicial bar to the
ordinary colimit, sending `(σ, s)` to `colimit.ι K (σ.obj 0) s`. -/
@[expose] def diagBarAug (K : I ⥤ SSet.{u}) : diagBar K ⟶ colimit K where
  app n := ↾fun p ↦ (colimit.ι K (p.1.obj 0)).app n p.2
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, s⟩
    change (colimit.ι K (((nerve I).map f σ).obj 0)).app n
        ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
          ((K.obj (σ.obj 0)).map f s)) =
      (colimit K).map f ((colimit.ι K (σ.obj 0)).app m s)
    have hnat := ConcreteCategory.congr_hom ((colimit.ι K (σ.obj 0)).naturality f) s
    change (colimit.ι K (σ.obj 0)).app n ((K.obj (σ.obj 0)).map f s) =
      (colimit K).map f ((colimit.ι K (σ.obj 0)).app m s) at hnat
    rw [← hnat]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w K (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))) n)
      ((K.obj (σ.obj 0)).map f s)

theorem diagBarAug_naturality {K L : I ⥤ SSet.{u}} (α : K ⟶ L) :
    diagBarMap α ≫ diagBarAug L = diagBarAug K ≫ colimMap α := by
  ext n ⟨σ, s⟩
  change (colimit.ι L (σ.obj 0)).app n ((α.app (σ.obj 0)).app n s) =
    (colimMap α).app n ((colimit.ι K (σ.obj 0)).app n s)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap α (σ.obj 0)).symm n) s

/-- The transposed bisimplicial replacement of `K : I ⥤ SSet.{u}`: in outer degree `q` and inner
degree `p`, its simplices are `Σ σ : (nerve I)_p, (K(σ(0)))_q`. -/
private def barTransposeBisimplicial (K : I ⥤ SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q :=
    { obj := fun p ↦ Σ σ : (nerve I).obj p, (K.obj (σ.obj 0)).obj q
      map := fun {p₁ p₂} f ↦ ↾fun x ↦
        ⟨(nerve I).map f x.1,
          (K.map (x.1.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app q x.2⟩
      map_id := fun p ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨σ, s⟩
        refine Sigma.ext (ConcreteCategory.congr_hom ((nerve I).map_id p) σ) (heq_of_eq ?_)
        change (K.map (σ.map (𝟙 (0 : Fin (p.unop.len + 1))))).app q s = s
        rw [σ.map_id, K.map_id]
        rfl
      map_comp := fun {p₁ p₂ p₃} f g ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨σ, s⟩
        refine Sigma.ext (ConcreteCategory.congr_hom ((nerve I).map_comp f g) σ) (heq_of_eq ?_)
        have harrow : σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))) =
            σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
            ((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))) := by
          change σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom (g.unop.toOrderHom 0)))) =
            σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
            σ.map (homOfLE (f.unop.toOrderHom.monotone (Fin.zero_le (g.unop.toOrderHom 0))))
          rw [← σ.map_comp]
          rfl
        change (K.map (σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))))).app q s =
          (K.map (((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))))).app q
            ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app q s)
        rw [harrow]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_comp _ _) q) s }
  map {q₁ q₂} g :=
    { app := fun p ↦ ↾fun x ↦ ⟨x.1, (K.obj (x.1.obj 0)).map g x.2⟩
      naturality := fun {p₁ p₂} f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨σ, s⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact (ConcreteCategory.congr_hom
          ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).naturality g) s).symm }
  map_id q := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((K.obj (σ.obj 0)).map_id q) s))
  map_comp {q₁ q₂ q₃} g₁ g₂ := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    exact Sigma.ext rfl
      (heq_of_eq (ConcreteCategory.congr_hom ((K.obj (σ.obj 0)).map_comp g₁ g₂) s))

/-- The constant bisimplicial set associated to a simplicial set `S`. -/
private def constBisimplicial (S : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q := (Functor.const SimplexCategoryᵒᵖ).obj (S.obj q)
  map g := (Functor.const SimplexCategoryᵒᵖ).map (S.map g)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- The bisimplicial augmentation from `barTransposeBisimplicial K` to
`constBisimplicial (colimit K)`. Its diagonal is literally `diagBarAug K`. -/
private def barTransposeAug (K : I ⥤ SSet.{u}) :
    barTransposeBisimplicial K ⟶ constBisimplicial (colimit K) where
  app q :=
    { app := fun p ↦ ↾fun x ↦ (colimit.ι K (x.1.obj 0)).app q x.2
      naturality := fun {p₁ p₂} f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨σ, s⟩
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (colimit.w K (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))) q)
          s }
  naturality {q₁ q₂} g := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    exact ConcreteCategory.congr_hom ((colimit.ι K (σ.obj 0)).naturality g) s

/-- Fiber subcategory of `S.Elements` over an element `x` of `colimit S`, for `S : I ⥤ Type u`. -/
private structure ElementFiber (S : I ⥤ Type u) (x : colimit S) where
  i : I
  val : S.obj i
  eq : colimit.ι S i val = x

private instance elementFiberCategory (S : I ⥤ Type u) (x : colimit S) :
    SmallCategory (ElementFiber S x) where
  Hom a b := { f : a.i ⟶ b.i // S.map f a.val = b.val }
  id a := ⟨𝟙 a.i, ConcreteCategory.congr_hom (S.map_id a.i) a.val⟩
  comp f g := ⟨f.1 ≫ g.1,
    (ConcreteCategory.congr_hom (S.map_comp f.1 g.1) _).trans
      ((congrArg (S.map g.1) f.2).trans g.2)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- For a filtered category `I` and `S : I ⥤ Type u`, every fiber `ElementFiber S x` over
`x : colimit S` is an ordinary filtered category. -/
private instance elementFiber_isFiltered [CategoryTheory.IsFiltered I]
    (S : I ⥤ Type u) (x : colimit S) :
    CategoryTheory.IsFiltered (ElementFiber S x) where
  nonempty := by
    obtain ⟨i, s, hs⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit S) x
    exact ⟨⟨i, s, hs⟩⟩
  cocone_objs a b := by
    have heq : colimit.ι S a.i a.val = colimit.ι S b.i b.val := a.eq.trans b.eq.symm
    obtain ⟨k, f, g, hfg⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff S (colimit.isColimit S)).1 heq
    refine ⟨⟨k, S.map f a.val, ?_⟩, ⟨f, rfl⟩, ⟨g, hfg.symm⟩, trivial⟩
    exact (ConcreteCategory.congr_hom (colimit.w S f) a.val).trans a.eq
  cocone_maps {a b} f g := by
    refine ⟨⟨CategoryTheory.IsFiltered.coeq f.1 g.1,
        S.map (CategoryTheory.IsFiltered.coeqHom f.1 g.1) b.val, ?_⟩,
      ⟨CategoryTheory.IsFiltered.coeqHom f.1 g.1, rfl⟩,
      Subtype.ext (CategoryTheory.IsFiltered.coeq_condition f.1 g.1)⟩
    exact (ConcreteCategory.congr_hom (colimit.w S _) b.val).trans b.eq

/-- Helper for `Sigma.ι _ t ≫ Limits.Sigma.map f = f t ≫ Sigma.ι _ t`. -/
private theorem sigma_ι_map {T : Type u} {A B : T → SSet.{u}} (f : ∀ t, A t ⟶ B t) (t : T) :
    Sigma.ι A t ≫ Limits.Sigma.map f = f t ≫ Sigma.ι B t :=
  colimit.ι_desc (Cofan.mk (∐ B) (fun t ↦ f t ≫ Sigma.ι B t)) (Discrete.mk t)

/-- Helper for `Sigma.ι _ t ≫ Sigma.desc f = f t`. -/
private theorem sigma_ι_desc {T : Type u} {A : T → SSet.{u}} {Z : SSet.{u}}
    (f : ∀ t, A t ⟶ Z) (t : T) :
    Sigma.ι A t ≫ Sigma.desc f = f t :=
  colimit.ι_desc (Cofan.mk Z f) (Discrete.mk t)

/-- Coproduct of geometric weak equivalences in `SSet.{u}` into `Δ[0]` (i.e. weakly contractible
simplicial sets) is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_sigmaToDeltaZero {T : Type u}
    (F : T → SSet.{u}) (hF : ∀ t, IsWeaklyContractible (F t)) :
    simplicialGeometricWeakEquivalences
      (Limits.Sigma.map (fun t : T ↦ SSet.stdSimplex.isTerminalObj₀.from (F t))) := by
  let _ := kanQuillenModelCategory.{u}
  let R := filteredColimitKanReplacement.{u}
  let η := filteredColimitKanReplacementUnit.{u}
  let f : ∀ t : T, F t ⟶ (Δ[0] : SSet.{u}) := fun t ↦ SSet.stdSimplex.isTerminalObj₀.from (F t)
  let g : ∀ t : T, R.obj (F t) ⟶ (Δ[0] : SSet.{u}) :=
    fun t ↦ SSet.stdSimplex.isTerminalObj₀.from (R.obj (F t))
  have hfac : Limits.Sigma.map f = Limits.Sigma.map (fun t ↦ η.app (F t)) ≫ Limits.Sigma.map g := by
    apply colimit.hom_ext
    rintro ⟨t⟩
    change Sigma.ι F t ≫ Limits.Sigma.map f =
      Sigma.ι F t ≫ Limits.Sigma.map (fun t ↦ η.app (F t)) ≫ Limits.Sigma.map g
    rw [sigma_ι_map, ← Category.assoc, sigma_ι_map, Category.assoc, sigma_ι_map, ← Category.assoc]
    exact congrArg (· ≫ Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- Step 1: `Limits.Sigma.map (η.app (F t))` is a trivial cofibration (hence weak equivalence).
  have hη : simplicialGeometricWeakEquivalences (Limits.Sigma.map fun t ↦ η.app (F t)) := by
    have htc : trivialCofibrations SSet.{u} (Limits.Sigma.map fun t ↦ η.app (F t)) := by
      rw [← fibrations_llp]
      intro A B p hp
      constructor
      intro u v sq
      have hlift : ∀ t : T, ∃ l : R.obj (F t) ⟶ A,
          η.app (F t) ≫ l = Sigma.ι F t ≫ u ∧ l ≫ p = Sigma.ι (fun t ↦ R.obj (F t)) t ≫ v := by
        intro t
        have ht : trivialCofibrations SSet.{u} (η.app (F t)) :=
          (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences (η.app (F t))).1
            (anodyneExtensions_filteredColimitKanReplacementUnit (F t))
        have : HasLiftingProperty (η.app (F t)) p := (fibrations_llp (C := SSet.{u}) ▸ ht) _ hp
        have hsqt : CommSq (Sigma.ι F t ≫ u) (η.app (F t)) p
            (Sigma.ι (fun t ↦ R.obj (F t)) t ≫ v) :=
          ⟨by rw [Category.assoc, sq.w, ← Category.assoc, sigma_ι_map, Category.assoc]⟩
        exact ⟨hsqt.lift, hsqt.fac_left, hsqt.fac_right⟩
      choose l hl1 hl2 using hlift
      refine ⟨⟨⟨Sigma.desc l, ?_, ?_⟩⟩⟩
      · apply colimit.hom_ext; rintro ⟨t⟩
        change Sigma.ι F t ≫ Limits.Sigma.map (fun t ↦ η.app (F t)) ≫ Sigma.desc l =
          Sigma.ι F t ≫ u
        rw [← Category.assoc, sigma_ι_map, Category.assoc, sigma_ι_desc]
        exact hl1 t
      · apply colimit.hom_ext; rintro ⟨t⟩
        change Sigma.ι (fun t ↦ R.obj (F t)) t ≫ Sigma.desc l ≫ p =
          Sigma.ι (fun t ↦ R.obj (F t)) t ≫ v
        rw [← Category.assoc, sigma_ι_desc]
        exact hl2 t
    exact htc.2
  -- Step 2: `Limits.Sigma.map g` has a simplicial homotopy inverse (hence weak equivalence).
  have hg : simplicialGeometricWeakEquivalences (Limits.Sigma.map g) := by
    have hΔ0 : (Δ[0] : SSet.{u}).KanComplex := by
      have : IsFibrant (Δ[0] : SSet.{u}) :=
        (isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{u})) SSet.stdSimplex.isTerminalObj₀).2
          inferInstance
      exact (kanQuillen_isFibrant_iff_kanComplex (Δ[0] : SSet.{u})).1 this
    have hinv : ∀ t : T, HasSimplicialHomotopyInverse (g t) := by
      intro t
      have : (R.obj (F t)).KanComplex := kanComplex_filteredColimitKanReplacement (F t)
      have : (Δ[0] : SSet.{u}).KanComplex := hΔ0
      have hηw : WeakEquivalence (η.app (F t)) := (weakEquivalence_iff _).2
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions
          (anodyneExtensions_filteredColimitKanReplacementUnit (F t)))
      have hfw : WeakEquivalence (f t) := (weakEquivalence_iff _).2 (hF t)
      have hgf : η.app (F t) ≫ g t = f t := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have hgw : simplicialGeometricWeakEquivalences (g t) :=
        (weakEquivalence_iff _).1
          ((weakEquivalence_iff _).2
            ((weakEquivalences SSet.{u}).of_precomp (η.app (F t)) (g t)
              ((weakEquivalence_iff _).1 hηw) (hgf.symm ▸ (weakEquivalence_iff _).1 hfw)))
      exact (isIso_toKanHomotopyCategory_map_iff_of_kan (g t)).1
        (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences (g t) hgw)
    choose inv hleft hright using hinv
    have hleft' : ∀ t : T, SSet.Homotopy (g t ≫ inv t) (𝟙 (R.obj (F t))) :=
      fun t ↦ Classical.choice (hleft t)
    let dL : (∐ fun t ↦ R.obj (F t)) ⊗ (Δ[1] : SSet.{u}) ⟶ ∐ fun t ↦ R.obj (F t) :=
      (β_ (∐ fun t ↦ R.obj (F t)) (Δ[1] : SSet.{u})).hom ≫
        uncurry (Sigma.desc fun t ↦
          curry ((β_ (Δ[1] : SSet.{u}) (R.obj (F t))).hom ≫
            (hleft' t).h ≫ Sigma.ι (fun t ↦ R.obj (F t)) t))
    have hdL_ι : ∀ t : T, (Sigma.ι (fun t ↦ R.obj (F t)) t ▷ (Δ[1] : SSet.{u})) ≫ dL =
        (hleft' t).h ≫ Sigma.ι (fun t ↦ R.obj (F t)) t := by
      intro t
      dsimp only [dL]
      rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
        ← uncurry_natural_left, sigma_ι_desc, uncurry_curry, ← Category.assoc,
        SymmetricCategory.symmetry, Category.id_comp]
    refine simplicialGeometricWeakEquivalences_of_homotopyInverse
      ⟨Limits.Sigma.map inv, ⟨⟨dL, ?_, ?_, ?_⟩⟩, ⟨?_⟩⟩
    · apply colimit.hom_ext; rintro ⟨t⟩
      change Sigma.ι (fun t ↦ R.obj (F t)) t ≫ SSet.ι₀ ≫ dL =
        Sigma.ι (fun t ↦ R.obj (F t)) t ≫ Limits.Sigma.map g ≫ Limits.Sigma.map inv
      rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hdL_ι t, ← Category.assoc,
        (hleft' t).h₀, Category.assoc, ← Category.assoc (Sigma.ι _ t), sigma_ι_map,
        Category.assoc, sigma_ι_map]
    · apply colimit.hom_ext; rintro ⟨t⟩
      change Sigma.ι (fun t ↦ R.obj (F t)) t ≫ SSet.ι₁ ≫ dL =
        Sigma.ι (fun t ↦ R.obj (F t)) t ≫ 𝟙 _
      rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hdL_ι t, ← Category.assoc,
        (hleft' t).h₁, Category.id_comp, Category.comp_id]
    · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, hx⟩, _⟩
      exact hx.elim
    · have hrig : Limits.Sigma.map inv ≫ Limits.Sigma.map g = 𝟙 (∐ fun _ : T ↦ (Δ[0] : SSet.{u})) := by
        apply colimit.hom_ext; rintro ⟨t⟩
        change Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t ≫
            Limits.Sigma.map inv ≫ Limits.Sigma.map g =
          Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t ≫ 𝟙 _
        rw [← Category.assoc, sigma_ι_map, Category.assoc, sigma_ι_map, ← Category.assoc,
          Category.comp_id]
        have h1 : inv t ≫ g t = 𝟙 (Δ[0] : SSet.{u}) :=
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [h1, Category.id_comp]
      rw [hrig]
      exact SSet.RelativeMorphism.Homotopy.refl _
  rw [hfac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hη hg

/-- For a discrete target `T : Type u` and a family of simplicial sets `F : T → SSet.{u}`,
if every `F t` is weakly contractible, then the coproduct projection `∐ F t ⟶ const T` is a
geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_sigmaToConst {T : Type u}
    (F : T → SSet.{u}) (hF : ∀ t, IsWeaklyContractible (F t)) :
    let X : SSet.{u} :=
      { obj := fun p ↦ Σ t : T, (F t).obj p
        map := fun f ↦ ↾fun x ↦ ⟨x.1, (F x.1).map f x.2⟩
        map_id := fun p ↦ by
          apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩
          exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((F t).map_id p) x))
        map_comp := fun f g ↦ by
          apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩
          exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((F t).map_comp f g) x)) }
    let π : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T :=
      { app := fun _ ↦ ↾Sigma.fst
        naturality := fun _ _ _ ↦ rfl }
    simplicialGeometricWeakEquivalences π := by
  intro X π
  let legF (t : T) : F t ⟶ X :=
    { app := fun _ ↦ ↾fun x ↦ ⟨t, x⟩
      naturality := fun _ _ _ ↦ rfl }
  let descF : ∐ F ⟶ X := Sigma.desc legF
  let invF : X ⟶ ∐ F :=
    { app := fun p ↦ ↾fun x ↦ (Sigma.ι F x.1).app p x.2
      naturality := fun {p₁ p₂} f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨t, x⟩
        exact ConcreteCategory.congr_hom ((Sigma.ι F t).naturality f) x }
  let eX : ∐ F ≅ X :=
    { hom := descF
      inv := invF
      hom_inv_id := by
        apply colimit.hom_ext; rintro ⟨t⟩
        change Sigma.ι F t ≫ descF ≫ invF = Sigma.ι F t ≫ 𝟙 (∐ F)
        rw [← Category.assoc, sigma_ι_desc, Category.comp_id]
        rfl
      inv_hom_id := by
        apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩
        change (descF.app p) ((Sigma.ι F t).app p x) = ⟨t, x⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (sigma_ι_desc legF t) p) x }
  let legT (t : T) : (Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T :=
    { app := fun _ ↦ ↾fun _ ↦ t
      naturality := fun _ _ _ ↦ rfl }
  let descT : (∐ fun _ : T ↦ (Δ[0] : SSet.{u})) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T :=
    Sigma.desc legT
  let invT : (Functor.const SimplexCategoryᵒᵖ).obj T ⟶ (∐ fun _ : T ↦ (Δ[0] : SSet.{u})) :=
    { app := fun p ↦ ↾fun t ↦
        (Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t).app p
          (stdSimplex.objEquiv.symm (p.unop.const ⦋0⦌ 0))
      naturality := fun {p₁ p₂} f ↦ by
        apply ConcreteCategory.hom_ext
        intro t
        have h := ConcreteCategory.congr_hom
          ((Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t).naturality f)
          (stdSimplex.objEquiv.symm (p₁.unop.const ⦋0⦌ 0))
        have hstd : (Δ[0] : SSet.{u}).map f (stdSimplex.objEquiv.symm (p₁.unop.const ⦋0⦌ 0)) =
            stdSimplex.objEquiv.symm (p₂.unop.const ⦋0⦌ 0) := by
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext k
          exact Fin.eq_zero _
        change (Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t).app p₂
            (stdSimplex.objEquiv.symm (p₂.unop.const ⦋0⦌ 0)) = _
        rw [← hstd]
        exact h }
  let eT : (∐ fun _ : T ↦ (Δ[0] : SSet.{u})) ≅ (Functor.const SimplexCategoryᵒᵖ).obj T :=
    { hom := descT
      inv := invT
      hom_inv_id := by
        apply colimit.hom_ext; rintro ⟨t⟩
        change Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t ≫ descT ≫ invT =
          Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t ≫ 𝟙 _
        rw [← Category.assoc, sigma_ι_desc, Category.comp_id]
        apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
        have hx : x = stdSimplex.objEquiv.symm (p.unop.const ⦋0⦌ 0) := by
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext k
          exact Fin.eq_zero _
        subst hx
        rfl
      inv_hom_id := by
        apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro t
        change (descT.app p) ((Sigma.ι (fun _ : T ↦ (Δ[0] : SSet.{u})) t).app p _) = t
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (sigma_ι_desc legT t) p) _ }
  have hsq : eX.hom ≫ π =
      Limits.Sigma.map (fun t : T ↦ SSet.stdSimplex.isTerminalObj₀.from (F t)) ≫ eT.hom := by
    apply colimit.hom_ext; rintro ⟨t⟩
    change Sigma.ι F t ≫ descF ≫ π =
      Sigma.ι F t ≫ Limits.Sigma.map (fun t : T ↦ SSet.stdSimplex.isTerminalObj₀.from (F t)) ≫ descT
    rw [← Category.assoc, sigma_ι_desc, ← Category.assoc, sigma_ι_map, Category.assoc, sigma_ι_desc]
    rfl
  have : IsIso eX.hom := eX.isIso_hom
  have : IsIso eT.hom := eT.isIso_hom
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eX.hom, hsq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_sigmaToDeltaZero F hF)
    (simplicialGeometricWeakEquivalences.of_isIso eT.hom)

/-- Helper: `HEq` between two `ComposableArrows (ElementFiber S _)` with equal underlying
`ComposableArrows I` and equal starting values. -/
private theorem elementFiber_composableArrows_heq {S : I ⥤ Type u} {n : ℕ}
    {x₁ x₂ : colimit S} (hx : x₁ = x₂)
    (τ₁ : ComposableArrows (ElementFiber S x₁) n)
    (τ₂ : ComposableArrows (ElementFiber S x₂) n)
    (hobj : ∀ k, (τ₁.obj k).i = (τ₂.obj k).i)
    (hval : ∀ k, HEq (τ₁.obj k).val (τ₂.obj k).val)
    (hmap : ∀ {k l} (h : k ⟶ l), HEq (τ₁.map h).1 (τ₂.map h).1) :
    HEq τ₁ τ₂ := by
  subst hx
  have hobj_eq : ∀ k, τ₁.obj k = τ₂.obj k := fun k ↦ by
    cases h₁ : τ₁.obj k; cases h₂ : τ₂.obj k
    have hi := hobj k; rw [h₁, h₂] at hi
    have hv := hval k; rw [h₁, h₂] at hv
    dsimp only at hi hv
    subst hi; cases eq_of_heq hv; rfl
  refine heq_of_eq (CategoryTheory.Functor.ext hobj_eq fun {k l} h ↦ ?_)
  apply Subtype.ext
  have hm := hmap h
  have haux : ∀ (a b a' b' : ElementFiber S x₁) (ha : a = a') (hb : b = b')
      (u : a ⟶ b) (v : a' ⟶ b'), HEq u.1 v.1 → u.1 = (eqToHom ha ≫ v ≫ eqToHom hb.symm).1 := by
    rintro a b _ _ rfl rfl u v huv
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq huv
  exact haux _ _ _ _ (hobj_eq k) (hobj_eq l) (τ₁.map h) (τ₂.map h) hm

/-- **Diagonal bar augmentation is a geometric weak equivalence** for any small ordinary filtered
category `I` and any diagram `K : I ⥤ SSet.{u}`. -/
theorem simplicialGeometricWeakEquivalences_diagBarAug [CategoryTheory.IsFiltered I]
    (K : I ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences (diagBarAug K) := by
  let _ := kanQuillenModelCategory.{u}
  have hdiag : BisimplicialDiagonal.diagonal.map (barTransposeAug K) = diagBarAug K := rfl
  rw [← hdiag]
  exact (weakEquivalence_iff _).1
    (WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence
      (barTransposeAug K) fun q ↦ (weakEquivalence_iff _).2 <| by
    let S : I ⥤ Type u := K ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj q
    let eColim : colimit S ≅ (colimit K).obj q :=
      (preservesColimitIso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj q) K).symm
    let F : colimit S → SSet.{u} := fun x ↦ nerve (ElementFiber S x)
    let X : SSet.{u} :=
      { obj := fun p ↦ Σ x : colimit S, (F x).obj p
        map := fun f ↦ ↾fun z ↦ ⟨z.1, (F z.1).map f z.2⟩
        map_id := fun p ↦ by
          apply ConcreteCategory.hom_ext; rintro ⟨x, σ⟩
          exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((F x).map_id p) σ))
        map_comp := fun f g ↦ by
          apply ConcreteCategory.hom_ext; rintro ⟨x, σ⟩
          exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((F x).map_comp f g) σ)) }
    let π : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (colimit S) :=
      { app := fun _ ↦ ↾Sigma.fst
        naturality := fun _ _ _ ↦ rfl }
    have hwc : ∀ x : colimit S, IsWeaklyContractible (F x) := fun x ↦
      (isFiltered_nerve_iff_ordinary.2 (elementFiber_isFiltered S x)).isWeaklyContractible
    have hπ : simplicialGeometricWeakEquivalences π :=
      simplicialGeometricWeakEquivalences_sigmaToConst F hwc
    let eDom : (barTransposeBisimplicial K).obj q ≅ X :=
      { hom :=
          { app := fun p ↦ ↾fun z ↦
              ⟨colimit.ι S (z.1.obj 0) z.2,
                { obj := fun k ↦
                    ⟨z.1.obj k, S.map (z.1.map (homOfLE (Fin.zero_le k))) z.2,
                      ConcreteCategory.congr_hom (colimit.w S (z.1.map (homOfLE (Fin.zero_le k)))) z.2⟩
                  map := fun {k l} h ↦
                    ⟨z.1.map h, by
                      change S.map (z.1.map h) (S.map (z.1.map (homOfLE (Fin.zero_le k))) z.2) =
                        S.map (z.1.map (homOfLE (Fin.zero_le l))) z.2
                      rw [← ConcreteCategory.comp_apply, ← S.map_comp, ← z.1.map_comp]
                      rfl⟩
                  map_id := fun k ↦ Subtype.ext (z.1.map_id k)
                  map_comp := fun h₁ h₂ ↦ Subtype.ext (z.1.map_comp h₁ h₂) }⟩
            naturality := fun {p₁ p₂} f ↦ by
              apply ConcreteCategory.hom_ext
              rintro ⟨σ, s⟩
              have heq0 : colimit.ι S (((nerve I).map f σ).obj 0)
                  (S.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))) s) =
                  colimit.ι S (σ.obj 0) s :=
                ConcreteCategory.congr_hom (colimit.w S _) s
              refine Sigma.ext heq0 ?_
              refine elementFiber_composableArrows_heq heq0 _ _ (fun _ ↦ rfl) (fun k ↦ heq_of_eq ?_)
                (fun _ ↦ heq_of_eq rfl)
              change S.map (σ.map (homOfLE (f.unop.toOrderHom.monotone (Fin.zero_le k))))
                  (S.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))) s) =
                S.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom k)))) s
              rw [← ConcreteCategory.comp_apply, ← S.map_comp, ← σ.map_comp]
              rfl }
        inv :=
          { app := fun p ↦ ↾fun z ↦
              ⟨{ obj := fun k ↦ (z.2.obj k).i
                 map := fun h ↦ (z.2.map h).1
                 map_id := fun k ↦ congrArg Subtype.val (z.2.map_id k)
                 map_comp := fun h₁ h₂ ↦ congrArg Subtype.val (z.2.map_comp h₁ h₂) },
               (z.2.obj 0).val⟩
            naturality := fun {p₁ p₂} f ↦ by
              apply ConcreteCategory.hom_ext
              rintro ⟨x, τ⟩
              refine Sigma.ext rfl (heq_of_eq ?_)
              exact (τ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).2.symm }
        hom_inv_id := by
          apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
          refine Sigma.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp)
            (heq_of_eq ?_)
          change S.map (σ.map (𝟙 (0 : Fin _))) s = s
          rw [σ.map_id, S.map_id]
          rfl
        inv_hom_id := by
          apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; rintro ⟨x, τ⟩
          refine Sigma.ext (τ.obj 0).eq ?_
          exact elementFiber_composableArrows_heq (τ.obj 0).eq _ _ (fun _ ↦ rfl)
            (fun k ↦ heq_of_eq (τ.map (homOfLE (Fin.zero_le k))).2) (fun _ ↦ heq_of_eq rfl) }
    have hsq : (barTransposeAug K).app q =
        eDom.hom ≫ π ≫ (Functor.const SimplexCategoryᵒᵖ).map eColim.hom := by
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
      change (colimit.ι K (σ.obj 0)).app q s = eColim.hom (colimit.ι S (σ.obj 0) s)
      have h := ConcreteCategory.congr_hom
        (ι_preservesColimitIso_inv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj q) K (σ.obj 0)) s
      exact h.symm
    have : IsIso eDom.hom := eDom.isIso_hom
    rw [hsq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso eDom.hom)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hπ
        (simplicialGeometricWeakEquivalences.of_isIso _)))

end DiagBarAugmentation

/-! ### Section 3: Presheaf diagonal bar and its projective cofibrancy -/

section PresheafDiagBar

variable {J : Type u} [SmallCategory J] {I : Type u} [SmallCategory I]

/-- The presheaf diagonal bar `P : J ⥤ SSet.{u}` of a diagram `Q : I ⥤ (J ⥤ SSet.{u})`,
defined pointwise by `V ↦ diagBar (i ↦ (Q.obj i).obj V)`. -/
@[expose] def presheafDiagBar (Q : I ⥤ (J ⥤ SSet.{u})) : J ⥤ SSet.{u} where
  obj V := diagBar (Q ⋙ (evaluation J SSet.{u}).obj V)
  map {V W} f := diagBarMap (Functor.whiskerLeft Q ((evaluation J SSet.{u}).map f))
  map_id V := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((Q.obj (σ.obj 0)).map_id V) n) s
  map_comp {U V W} f g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((Q.obj (σ.obj 0)).map_comp f g) n) s

/-- The canonical augmentation `presheafDiagBar Q ⟶ colimit Q` in `J ⥤ SSet.{u}`. -/
@[expose] def presheafDiagBarAug (Q : I ⥤ (J ⥤ SSet.{u})) : presheafDiagBar Q ⟶ colimit Q where
  app V := diagBarAug (Q ⋙ (evaluation J SSet.{u}).obj V) ≫
    (preservesColimitIso ((evaluation J SSet.{u}).obj V) Q).inv
  naturality {V W} f := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    have h1 : ((preservesColimitIso ((evaluation J SSet.{u}).obj V) Q).inv.app n)
        ((colimit.ι (Q ⋙ (evaluation J SSet.{u}).obj V) (σ.obj 0)).app n s) =
        ((colimit.ι Q (σ.obj 0)).app V).app n s :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (ι_preservesColimitIso_inv ((evaluation J SSet.{u}).obj V) Q (σ.obj 0)) n) s
    have h2 : ((preservesColimitIso ((evaluation J SSet.{u}).obj W) Q).inv.app n)
        ((colimit.ι (Q ⋙ (evaluation J SSet.{u}).obj W) (σ.obj 0)).app n
          (((Q.obj (σ.obj 0)).map f).app n s)) =
        ((colimit.ι Q (σ.obj 0)).app W).app n (((Q.obj (σ.obj 0)).map f).app n s) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (ι_preservesColimitIso_inv ((evaluation J SSet.{u}).obj W) Q (σ.obj 0)) n)
        (((Q.obj (σ.obj 0)).map f).app n s)
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((colimit.ι Q (σ.obj 0)).naturality f) n) s
    change ((preservesColimitIso ((evaluation J SSet.{u}).obj W) Q).inv.app n)
        ((colimit.ι (Q ⋙ (evaluation J SSet.{u}).obj W) (σ.obj 0)).app n
          (((Q.obj (σ.obj 0)).map f).app n s)) =
      ((colimit Q).map f).app n (((preservesColimitIso ((evaluation J SSet.{u}).obj V) Q).inv.app n)
        ((colimit.ι (Q ⋙ (evaluation J SSet.{u}).obj V) (σ.obj 0)).app n s))
    rw [h2, h1]
    exact hnat

/-- Pointwise evaluation of `presheafDiagBarAug Q` on a simplex `⟨σ, s⟩` is `colimit.ι Q (σ.obj 0)`. -/
theorem presheafDiagBarAug_app_apply (Q : I ⥤ (J ⥤ SSet.{u})) (V : J) (n : SimplexCategoryᵒᵖ)
    (σ : (nerve I).obj n) (s : ((Q.obj (σ.obj 0)).obj V).obj n) :
    ((presheafDiagBarAug Q).app V).app n ⟨σ, s⟩ =
      ((colimit.ι Q (σ.obj 0)).app V).app n s :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (ι_preservesColimitIso_inv ((evaluation J SSet.{u}).obj V) Q (σ.obj 0)) n) s

/-- For filtered `I`, `presheafDiagBarAug Q` is a pointwise geometric weak equivalence (hence a
projective weak equivalence in `J ⥤ SSet.{u}`). -/
theorem weakEquivalence_presheafDiagBarAug [CategoryTheory.IsFiltered I]
    (Q : I ⥤ (J ⥤ SSet.{u})) (V : J) :
    simplicialGeometricWeakEquivalences ((presheafDiagBarAug Q).app V) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_diagBarAug (Q ⋙ (evaluation J SSet.{u}).obj V))
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- Equality of objects in `Under i`. -/
private theorem under_obj_ext {i : I} {a b : Under i} (hr : a.right = b.right)
    (hh : a.hom ≫ eqToHom hr = b.hom) : a = b := by
  rcases a with ⟨⟨⟩, r₁, h₁⟩
  rcases b with ⟨⟨⟩, r₂, h₂⟩
  change r₁ = r₂ at hr
  subst hr
  change h₁ ≫ 𝟙 ((𝟭 I).obj r₁) = h₂ at hh
  rw [Category.comp_id] at hh
  subst hh
  rfl

/-- Right component of `eqToHom ≫ f ≫ eqToHom` in `Under i`. -/
private theorem under_eqToHom_comp_right {i : I} {a b c d : Under i}
    (h₁ : a = b) (f : b ⟶ c) (h₂ : c = d) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂).right =
      eqToHom (congrArg Comma.right h₁) ≫ f.right ≫ eqToHom (congrArg Comma.right h₂) := by
  subst h₁; subst h₂; simp

/-- The weight `W : Iᵒᵖ ⥤ SSet.{u}` sending `op i` to `nerve (Under i)`. -/
private def underNerveWeight (I : Type u) [SmallCategory I] : Iᵒᵖ ⥤ SSet.{u} where
  obj i := nerve (Under i.unop)
  map {i j} f := nerveMap (Under.map f.unop)
  map_id i := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro τ
    refine CategoryTheory.Functor.ext (fun k ↦ under_obj_ext rfl (by
        change (𝟙 i.unop ≫ (τ.obj k).hom) ≫ 𝟙 _ = (τ.obj k).hom
        rw [Category.id_comp, Category.comp_id])) (fun {k l} h ↦ ?_)
    apply Under.UnderMorphism.ext
    rw [under_eqToHom_comp_right]
    simp; rfl
  map_comp {i j k} f g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro τ
    refine CategoryTheory.Functor.ext (fun r ↦ under_obj_ext rfl (by
        change ((g.unop ≫ f.unop) ≫ (τ.obj r).hom) ≫ 𝟙 _ = g.unop ≫ (f.unop ≫ (τ.obj r).hom)
        rw [Category.comp_id, Category.assoc])) (fun {r s} h ↦ ?_)
    apply Under.UnderMorphism.ext
    rw [under_eqToHom_comp_right]
    simp; rfl

/-- Helper: `eqToHom` on `ComposableArrows.obj` commutes with `map` on a `Fin` index equality. -/
private theorem composableArrows_map_eq_of_eq {C : Type*} [Category C] {n : ℕ}
    (σ : ComposableArrows C n) {a b a' b' : Fin (n + 1)} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') :
    σ.map (homOfLE h) = eqToHom (congrArg σ.obj ha) ≫ σ.map (homOfLE h') ≫
      eqToHom (congrArg σ.obj hb.symm) := by
  subst ha; subst hb; simp

/-- Extensionality for `RelativeNerve.LeftAdjointSimplex`. -/
private theorem leftAdjointSimplex_ext {C : Type u} [SmallCategory C] {X : Over (nerve C)}
    {c : C} {d : SimplexCategoryᵒᵖ} {s t : RelativeNerve.LeftAdjointSimplex X c d}
    (hs : s.simplex = t.simplex) (hb : s.base = t.base) (hh : HEq s.hom t.hom) : s = t := by
  cases s; cases t; cases hs; cases hb; cases hh; rfl

/-- Forward map of `underNerveWeightIso`. -/
private def underNerveWeightTo (I : Type u) [SmallCategory I] (i : Iᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (s : RelativeNerve.LeftAdjointSimplex (Over.mk (𝟙 (nerve Iᵒᵖ))) i n) :
    ComposableArrows (Under i.unop) n.unop.len where
  obj k := Under.mk ((s.base.map (homOfLE (Fin.le_last (Fin.rev k))) ≫ s.hom).unop)
  map {k l} h := Under.homMk
    (s.base.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))).unop (by
      change (s.base.map (homOfLE _) ≫ s.hom).unop ≫
          (s.base.map (homOfLE _)).unop =
        (s.base.map (homOfLE _) ≫ s.hom).unop
      rw [← unop_comp, ← Category.assoc, ← s.base.map_comp]
      rfl)
  map_id k := Under.UnderMorphism.ext (congrArg Quiver.Hom.unop (s.base.map_id _))
  map_comp h₁ h₂ := Under.UnderMorphism.ext
    ((congrArg Quiver.Hom.unop (s.base.map_comp _ _)).trans unop_comp)

/-- Inverse map of `underNerveWeightIso`. -/
private def underNerveWeightFrom (I : Type u) [SmallCategory I] (i : Iᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (τ : ComposableArrows (Under i.unop) n.unop.len) :
    RelativeNerve.LeftAdjointSimplex (Over.mk (𝟙 (nerve Iᵒᵖ))) i n :=
  let b : ComposableArrows Iᵒᵖ n.unop.len :=
    { obj := fun k ↦ op (τ.obj (Fin.rev k)).right
      map := fun h ↦ (τ.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))).right.op
      map_id := fun _ ↦ congrArg Quiver.Hom.op (congrArg CommaMorphism.right (τ.map_id _))
      map_comp := fun _ _ ↦ (congrArg Quiver.Hom.op
        (congrArg CommaMorphism.right (τ.map_comp _ _))).trans op_comp }
  ⟨b, b, rfl, ((τ.obj (Fin.rev (Fin.last n.unop.len))).hom).op⟩

/-- Equivalence of `n`-simplices for `underNerveWeightIso`. -/
private def underNerveWeightEquiv (I : Type u) [SmallCategory I] (i : Iᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    RelativeNerve.LeftAdjointSimplex (Over.mk (𝟙 (nerve Iᵒᵖ))) i n ≃
      ComposableArrows (Under i.unop) n.unop.len where
  toFun := underNerveWeightTo I i n
  invFun := underNerveWeightFrom I i n
  left_inv s := by
    cases s with | mk simplex b over hom =>
    change simplex = b at over
    subst simplex
    have hbase : (underNerveWeightFrom I i n (underNerveWeightTo I i n ⟨b, b, rfl, hom⟩)).base = b := by
      refine CategoryTheory.Functor.ext (fun k ↦ by
        change op ((b.obj (Fin.rev (Fin.rev k))).unop) = b.obj k
        rw [Fin.rev_rev]) (fun {k l} h ↦ ?_)
      change b.map (homOfLE (Fin.rev_le_rev.2 (Fin.rev_le_rev.2 (leOfHom h)))) = _
      exact composableArrows_map_eq_of_eq b (Fin.rev_rev k) (Fin.rev_rev l) _ (leOfHom h)
    refine leftAdjointSimplex_ext hbase hbase ?_
    have hlast : Fin.rev (Fin.rev (Fin.last n.unop.len)) = Fin.last n.unop.len :=
      Fin.rev_rev _
    change HEq ((b.map (homOfLE (Fin.le_last (Fin.rev (Fin.rev (Fin.last n.unop.len))))) ≫
        hom)) hom
    have hm : b.map (homOfLE (Fin.le_last (Fin.rev (Fin.rev (Fin.last n.unop.len))))) =
        eqToHom (congrArg b.obj hlast) := by
      have := composableArrows_map_eq_of_eq b hlast rfl
        (Fin.le_last (Fin.rev (Fin.rev (Fin.last n.unop.len)))) le_rfl
      rw [this, show b.map (homOfLE (le_rfl : Fin.last n.unop.len ≤ Fin.last n.unop.len)) =
        𝟙 _ from b.map_id _, eqToHom_refl, Category.comp_id, Category.comp_id]
    rw [hm]
    have haux : ∀ (a : Fin (n.unop.len + 1)) (ha : a = Fin.last n.unop.len),
        HEq (eqToHom (congrArg b.obj ha) ≫ hom) hom := by
      rintro _ rfl; simp
    exact haux _ hlast
  right_inv τ := by
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun {k l} h ↦ ?_)
    · refine under_obj_ext (congrArg (fun j ↦ (τ.obj j).right) (Fin.rev_rev k)) ?_
      have hw := (τ.map (homOfLE (Fin.rev_le_rev.2 (Fin.le_last (Fin.rev k))))).w
      change ((τ.obj (Fin.rev (Fin.last n.unop.len))).hom ≫
          (τ.map (homOfLE (Fin.rev_le_rev.2 (Fin.le_last (Fin.rev k))))).right) ≫
          eqToHom (congrArg (fun j ↦ (τ.obj j).right) (Fin.rev_rev k)) =
        (τ.obj k).hom
      have h0 : (τ.obj (Fin.rev (Fin.last n.unop.len))).hom ≫
          (τ.map (homOfLE (Fin.rev_le_rev.2 (Fin.le_last (Fin.rev k))))).right =
          (τ.obj (Fin.rev (Fin.rev k))).hom := hw
      rw [h0]
      have haux : ∀ (a : Fin (n.unop.len + 1)) (ha : a = k),
          (τ.obj a).hom ≫ eqToHom (congrArg (fun j ↦ (τ.obj j).right) ha) =
            (τ.obj k).hom := by
        rintro _ rfl; simp
      exact haux _ (Fin.rev_rev k)
    · apply Under.UnderMorphism.ext
      rw [under_eqToHom_comp_right]
      have h1 := composableArrows_map_eq_of_eq τ (Fin.rev_rev k) (Fin.rev_rev l)
        (Fin.rev_le_rev.2 (Fin.rev_le_rev.2 (leOfHom h))) (leOfHom h)
      have h2 := congrArg Under.Hom.right h1
      rw [under_eqToHom_comp_right] at h2
      exact h2

/-- Equivalence `(Over (op i))ᵒᵖ ≌ Under i` as an explicit reversal isomorphism between
`leftAdjointObj (Over.mk (𝟙 (nerve Iᵒᵖ))) ⋙ SSet.opFunctor` and `underNerveWeight I`. -/
private def underNerveWeightIso (I : Type u) [SmallCategory I] :
    RelativeNerve.leftAdjointObj (Over.mk (𝟙 (nerve Iᵒᵖ))) ⋙ SSet.opFunctor ≅
      underNerveWeight I := by
  let X : Over (nerve Iᵒᵖ) := Over.mk (𝟙 (nerve Iᵒᵖ))
  have hcomp_obj : ∀ (i : Iᵒᵖ) (n : SimplexCategoryᵒᵖ),
      ((underNerveWeightEquiv I i (SimplexCategory.rev.op.obj n)).toIso.hom : _ ⟶ _) =
        ↾underNerveWeightTo I i (SimplexCategory.rev.op.obj n) := fun _ _ ↦ rfl
  refine NatIso.ofComponents (fun i ↦ NatIso.ofComponents (fun n ↦
    (underNerveWeightEquiv I i (SimplexCategory.rev.op.obj n)).toIso) ?_) ?_
  · intro m₁ m₂ f
    apply ConcreteCategory.hom_ext; intro s
    let s' : RelativeNerve.LeftAdjointSimplex X i (SimplexCategory.rev.op.obj m₁) := s
    have hrev (k : Fin (m₂.unop.len + 1)) :
        (SimplexCategory.rev.map f.unop).toOrderHom (Fin.rev k) =
          Fin.rev (f.unop.toOrderHom k) := by
      change Fin.rev (f.unop.toOrderHom (Fin.rev (Fin.rev k))) = Fin.rev (f.unop.toOrderHom k)
      rw [Fin.rev_rev]
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun {k l} h ↦ ?_)
    · refine under_obj_ext (congrArg (fun j ↦ (s'.base.obj j).unop) (hrev k)) ?_
      have hmap : s'.base.map (homOfLE ((SimplexCategory.rev.map f.unop).toOrderHom.monotone
            (Fin.le_last (Fin.rev k)))) ≫
          s'.base.map (homOfLE (Fin.le_last ((SimplexCategory.rev.map f.unop).toOrderHom
            (Fin.last m₂.unop.len)))) =
          eqToHom (congrArg s'.base.obj (hrev k)) ≫
          s'.base.map (homOfLE (Fin.le_last (Fin.rev (f.unop.toOrderHom k)))) := by
        rw [← s'.base.map_comp, homOfLE_comp]
        have h1 := composableArrows_map_eq_of_eq s'.base (hrev k) rfl
          (le_trans ((SimplexCategory.rev.map f.unop).toOrderHom.monotone (Fin.le_last (Fin.rev k)))
            (Fin.le_last _))
          (Fin.le_last (Fin.rev (f.unop.toOrderHom k)))
        simpa only [eqToHom_refl, Category.comp_id] using h1
      have haux : ∀ (a : Fin (m₁.unop.len + 1)) (ha : a = Fin.rev (f.unop.toOrderHom k)),
          (eqToHom (congrArg s'.base.obj ha)).unop ≫
            eqToHom (congrArg (fun j ↦ (s'.base.obj j).unop) ha) = 𝟙 _ := by
        rintro _ rfl; simp
      change ((s'.base.map (homOfLE ((SimplexCategory.rev.map f.unop).toOrderHom.monotone
              (Fin.le_last (Fin.rev k)))) ≫
            RelativeNerve.LeftAdjointSimplex.lastMap (SimplexCategory.rev.map f.unop).op s'.base ≫
            s'.hom).unop) ≫
            eqToHom (congrArg (fun j ↦ (s'.base.obj j).unop) (hrev k)) =
          (s'.base.map (homOfLE (Fin.le_last (Fin.rev (f.unop.toOrderHom k)))) ≫ s'.hom).unop
      rw [RelativeNerve.LeftAdjointSimplex.lastMap_eq, ← Category.assoc (s'.base.map _), hmap,
        Category.assoc, unop_comp, Category.assoc, haux _ (hrev k), Category.comp_id]
    · apply Under.UnderMorphism.ext
      rw [under_eqToHom_comp_right]
      have h1 := composableArrows_map_eq_of_eq s'.base (hrev l) (hrev k)
        ((SimplexCategory.rev.map f.unop).toOrderHom.monotone (Fin.rev_le_rev.2 (leOfHom h)))
        (Fin.rev_le_rev.2 (f.unop.toOrderHom.monotone (leOfHom h)))
      have h2 := congrArg Quiver.Hom.unop h1
      simp only [unop_comp, Category.assoc] at h2
      have haux : ∀ (a b : Fin (m₁.unop.len + 1)) (ha : a = Fin.rev (f.unop.toOrderHom l))
          (hb : b = Fin.rev (f.unop.toOrderHom k))
          (g : s'.base.obj (Fin.rev (f.unop.toOrderHom l)) ⟶
            s'.base.obj (Fin.rev (f.unop.toOrderHom k))),
          (eqToHom (congrArg s'.base.obj hb.symm)).unop ≫ g.unop ≫
            (eqToHom (congrArg s'.base.obj ha)).unop =
          eqToHom (congrArg (fun j ↦ (s'.base.obj j).unop) hb) ≫ g.unop ≫
            eqToHom (congrArg (fun j ↦ (s'.base.obj j).unop) ha).symm := by
        rintro _ _ rfl rfl g; simp
      exact h2.trans (haux _ _ (hrev l) (hrev k) _)
  · intro i j f
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    let s' : RelativeNerve.LeftAdjointSimplex X i (SimplexCategory.rev.op.obj n) := s
    change underNerveWeightTo I j (SimplexCategory.rev.op.obj n)
        (RelativeNerve.LeftAdjointSimplex.postcomp f s') =
      (nerveMap (Under.map f.unop)).app n
        (underNerveWeightTo I i (SimplexCategory.rev.op.obj n) s')
    refine CategoryTheory.Functor.ext (fun k ↦ under_obj_ext rfl (by
        change ((s'.base.map (homOfLE (Fin.le_last (Fin.rev k))) ≫ s'.hom ≫ f).unop) ≫ 𝟙 _ =
          f.unop ≫ (s'.base.map (homOfLE (Fin.le_last (Fin.rev k))) ≫ s'.hom).unop
        rw [Category.comp_id, ← Category.assoc, unop_comp])) (fun {k l} h ↦ ?_)
    apply Under.UnderMorphism.ext
    rw [under_eqToHom_comp_right]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- `SSet.opFunctor` preserves trivial Kan fibrations. -/
private theorem trivialKanFibrations_opFunctor_map {A B : SSet.{u}} {p : A ⟶ B}
    (hp : trivialKanFibrations p) :
    trivialKanFibrations (SSet.opFunctor.map p) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp ⊢
  intro K L i hi
  have : Mono i := hi
  have hiOp : monomorphisms SSet.{u} (SSet.opFunctor.map i) :=
    inferInstanceAs (Mono (SSet.opEquivalence.{u}.functor.map i))
  have h1 : HasLiftingProperty (SSet.opFunctor.map i) p := hp _ hiOp
  have h2 : HasLiftingProperty (SSet.opFunctor.map (SSet.opFunctor.map i))
      (SSet.opFunctor.map p) :=
    (SSet.opEquivalence.{u}.functor.hasLiftingProperty_iff_of_isEquivalence
      (SSet.opFunctor.map i) p).2 h1
  let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map i)) ≅ Arrow.mk i :=
    Arrow.isoMk (SSet.opEquivalence.{u}.counitIso.app K)
      (SSet.opEquivalence.{u}.counitIso.app L)
      (SSet.opEquivalence.{u}.counitIso.hom.naturality i).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e (SSet.opFunctor.map p)).1 h2

/-- The empty simplicial set `(Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}` has empty
simplex types in every degree. -/
private theorem isEmpty_initial_sset_obj (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((⊥_ SSet.{u}).obj d) :=
  ⟨fun x ↦ ((initial.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1})).app d x).elim⟩

/-- `underNerveWeight I` lifts against every objectwise trivial Kan fibration in `Iᵒᵖ ⥤ SSet.{u}`. -/
private theorem hasLiftingProperty_underNerveWeight (I : Type u) [SmallCategory I]
    {E D : Iᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D)
    (hp : ∀ i, trivialKanFibrations (p.app i)) :
    HasLiftingProperty (initial.to (underNerveWeight I)) p := by
  let X : Over (nerve Iᵒᵖ) := Over.mk (𝟙 (nerve Iᵒᵖ))
  let X0 : Over (nerve Iᵒᵖ) := Over.mk (initial.to (nerve Iᵒᵖ))
  let L0 : Iᵒᵖ ⥤ SSet.{u} := RelativeNerve.leftAdjointObj X
  let e : L0 ⋙ SSet.opFunctor ≅ underNerveWeight I := underNerveWeightIso I
  have hp_op : ∀ i : Iᵒᵖ, trivialKanFibrations ((Functor.whiskerRight p SSet.opFunctor).app i) :=
    fun i ↦ trivialKanFibrations_opFunctor_map (hp i)
  have hL0_lift : HasLiftingProperty (initial.to L0) (Functor.whiskerRight p SSet.opFunctor) := by
    let f0 : X0 ⟶ X := Over.homMk (initial.to (nerve Iᵒᵖ)) (initial.hom_ext _ _)
    have hf0 : Mono f0.left := inferInstanceAs (Mono (initial.to (nerve Iᵒᵖ)))
    have hmap : HasLiftingProperty (RelativeNerve.leftAdjointFunctor.map f0)
        (Functor.whiskerRight p SSet.opFunctor) :=
      RelativeNerve.hasLiftingProperty_leftAdjoint_map f0 hf0
        (Functor.whiskerRight p SSet.opFunctor) hp_op
    have hLinit : IsInitial (RelativeNerve.leftAdjointFunctor.obj X0) :=
      IsInitial.ofUniqueHom
        (fun G ↦
          { app := fun i ↦
              { app := fun d ↦ ↾fun s ↦ False.elim ((isEmpty_initial_sset_obj d).false s.simplex)
                naturality := fun _ _ _ ↦ by
                  apply ConcreteCategory.hom_ext; intro s
                  exact False.elim ((isEmpty_initial_sset_obj _).false s.simplex) }
            naturality := fun _ _ _ ↦ by
              apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
              exact False.elim ((isEmpty_initial_sset_obj d).false s.simplex) })
        (fun G m ↦ by
          apply NatTrans.ext; funext i; apply NatTrans.ext; funext d
          apply ConcreteCategory.hom_ext; intro s
          exact False.elim ((isEmpty_initial_sset_obj d).false s.simplex))
    let eInit : (⊥_ (Iᵒᵖ ⥤ SSet.{u})) ≅ RelativeNerve.leftAdjointFunctor.obj X0 :=
      initialIsInitial.uniqueUpToIso hLinit
    let eArr : Arrow.mk (RelativeNerve.leftAdjointFunctor.map f0) ≅ Arrow.mk (initial.to L0) :=
      Arrow.isoMk eInit.symm (Iso.refl L0) (hLinit.hom_ext _ _)
    exact (HasLiftingProperty.iff_of_arrow_iso_left eArr _).1 hmap
  constructor
  intro u v sq
  let opComp : (Iᵒᵖ ⥤ SSet.{u}) ⥤ (Iᵒᵖ ⥤ SSet.{u}) :=
    (Functor.whiskeringRight Iᵒᵖ SSet.{u} SSet.{u}).obj SSet.opFunctor
  let opInv : opComp ⋙ opComp ≅ 𝟭 (Iᵒᵖ ⥤ SSet.{u}) :=
    NatIso.ofComponents (fun F ↦ NatIso.ofComponents
      (fun i ↦ SSet.opFunctorCompOpFunctorIso.app (F.obj i))
      (fun f ↦ (SSet.opFunctorCompOpFunctorIso.hom.naturality (F.map f)).symm))
      (fun α ↦ by
        apply NatTrans.ext; funext i
        exact (SSet.opFunctorCompOpFunctorIso.hom.naturality (α.app i)))
  let v' : L0 ⟶ opComp.obj D :=
    (opInv.inv.app L0) ≫ opComp.map (e.hom ≫ v)
  have hsq' : CommSq (initial.to (opComp.obj E)) (initial.to L0) (opComp.map p) v' :=
    ⟨initial.hom_ext _ _⟩
  have : HasLiftingProperty (initial.to L0) (opComp.map p) := hL0_lift
  let l' : L0 ⟶ opComp.obj E := hsq'.lift
  let l : underNerveWeight I ⟶ E := e.inv ≫ opComp.map l' ≫ opInv.hom.app E
  refine ⟨⟨⟨l, initial.hom_ext _ _, ?_⟩⟩⟩
  change e.inv ≫ opComp.map l' ≫ opInv.hom.app E ≫ p = v
  have hnatP : opComp.map (opComp.map p) ≫ opInv.hom.app D = opInv.hom.app E ≫ p :=
    opInv.hom.naturality p
  rw [← hnatP, ← Category.assoc (opComp.map l'), ← opComp.map_comp, hsq'.fac_right]
  dsimp only [v']
  rw [opComp.map_comp, Category.assoc]
  have hnatEV : opComp.map (opComp.map (e.hom ≫ v)) ≫ opInv.hom.app D =
      opInv.hom.app (opComp.obj L0) ≫ e.hom ≫ v :=
    opInv.hom.naturality (e.hom ≫ v)
  rw [hnatEV]
  have hcancel : opComp.map (opInv.inv.app L0) ≫ opInv.hom.app (opComp.obj L0) = 𝟙 _ := by
    apply NatTrans.ext; funext i
    change SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (L0.obj i)) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app (SSet.opFunctor.obj (L0.obj i)) = 𝟙 _
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [← Category.assoc (opComp.map (opInv.inv.app L0)), hcancel, Category.id_comp,
    Iso.inv_hom_id_assoc]

/-- The contravariant mapping-space diagram `i ↦ simplicialPresheafMappingSpace (Q.obj i) D`
for `Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})` and `D : Bᵒᵖ ⥤ SSet.{u}`. -/
private def presheafMappingDiagram {X : TopCat.{u}} {B : Set (Opens X)}
    (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) (D : Bᵒᵖ ⥤ SSet.{u}) : Iᵒᵖ ⥤ SSet.{u} where
  obj i := simplicialPresheafMappingSpace (Q.obj i.unop) D
  map {i j} f :=
    { app := fun n ↦ ↾fun α ↦
        { app := fun V ↦
            { app := fun m ↦ ↾fun p ↦ (α.app V).app m (((Q.map f.unop).app V).app m p.1, p.2)
              naturality := fun {m₁ m₂} θ ↦ by
                apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
                have h1 : ((Q.map f.unop).app V).app m₂ (((Q.obj j.unop).obj V).map θ s) =
                    ((Q.obj i.unop).obj V).map θ (((Q.map f.unop).app V).app m₁ s) :=
                  ConcreteCategory.congr_hom (((Q.map f.unop).app V).naturality θ) s
                let pt : ((presheafTensor (Q.obj i.unop) (stdSimplex.obj n.unop)).obj V).obj m₁ :=
                  (((Q.map f.unop).app V).app m₁ s, c)
                have h2 := ConcreteCategory.congr_hom ((α.app V).naturality θ) pt
                change ((α.app V).app m₂)
                    (((Q.map f.unop).app V).app m₂ (((Q.obj j.unop).obj V).map θ s),
                      (stdSimplex.obj n.unop).map θ c) = _
                rw [h1]
                exact h2 }
          naturality := fun {V W} g ↦ by
            apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
            have h1 : ((Q.map f.unop).app W).app m (((Q.obj j.unop).map g).app m s) =
                ((Q.obj i.unop).map g).app m (((Q.map f.unop).app V).app m s) :=
              ConcreteCategory.congr_hom (NatTrans.congr_app ((Q.map f.unop).naturality g) m) s
            let pt : ((presheafTensor (Q.obj i.unop) (stdSimplex.obj n.unop)).obj V).obj m :=
              (((Q.map f.unop).app V).app m s, c)
            have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g) m) pt
            change ((α.app W).app m)
                (((Q.map f.unop).app W).app m (((Q.obj j.unop).map g).app m s), c) = _
            rw [h1]
            exact h2 }
      naturality := fun {n₁ n₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro α
        apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
        apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
        rfl }
  map_id i := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    change ((α.app V).app m) (((Q.map (𝟙 i.unop)).app V).app m s, c) = ((α.app V).app m) (s, c)
    rw [Q.map_id]
    rfl
  map_comp {i j k} f g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    change ((α.app V).app m) (((Q.map (g.unop ≫ f.unop)).app V).app m s, c) =
      ((α.app V).app m) (((Q.map f.unop).app V).app m (((Q.map g.unop).app V).app m s), c)
    rw [Q.map_comp]
    rfl

/-- Postcomposition map on `presheafMappingDiagram Q` induced by `p : E ⟶ D`. -/
private def presheafMappingDiagramMap {X : TopCat.{u}} {B : Set (Opens X)}
    (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) {E D : Bᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D) :
    presheafMappingDiagram Q E ⟶ presheafMappingDiagram Q D where
  app i :=
    { app := fun _ ↦ ↾fun α ↦ α ≫ p
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro α
        apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
        apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
        rfl }
  naturality _ _ _ := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    rfl

/-- Canonical lift of a composable chain `σ : (nerve I)_n` to `nerve (Under (σ.obj 0))` starting
at `Under.mk (𝟙 (σ.obj 0))`. -/
private def underChainLift {n : SimplexCategoryᵒᵖ} (σ : (nerve I).obj n) :
    (nerve (Under (σ.obj 0))).obj n where
  obj k := Under.mk (σ.map (homOfLE (Fin.zero_le k)))
  map {k l} h := Under.homMk (σ.map h) (by
    change σ.map (homOfLE (Fin.zero_le k)) ≫ σ.map h = σ.map (homOfLE (Fin.zero_le l))
    rw [← σ.map_comp]
    rfl)
  map_id k := Under.UnderMorphism.ext (σ.map_id k)
  map_comp h₁ h₂ := Under.UnderMorphism.ext (σ.map_comp h₁ h₂)

/-- Forward map `(presheafDiagBar Q ⟶ D) → (underNerveWeight I ⟶ presheafMappingDiagram Q D)`. -/
private def presheafDiagBarHomTo {X : TopCat.{u}} {B : Set (Opens X)}
    (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) (D : Bᵒᵖ ⥤ SSet.{u}) (f : presheafDiagBar Q ⟶ D) :
    underNerveWeight I ⟶ presheafMappingDiagram Q D where
  app i :=
    { app := fun n ↦ ↾fun τ ↦
        { app := fun V ↦
            { app := fun m ↦ ↾fun p ↦
                (f.app V).app m
                  ⟨(nerveMap (Under.forget i.unop)).app m ((nerve (Under i.unop)).map
                      (stdSimplex.objEquiv p.2).op τ),
                   ((Q.map (τ.obj ((stdSimplex.objEquiv p.2).toOrderHom 0)).hom).app V).app m p.1⟩
              naturality := fun {m₁ m₂} θ ↦ by
                apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
                let pt : ((presheafDiagBar Q).obj V).obj m₁ :=
                  ⟨(nerveMap (Under.forget i.unop)).app m₁
                      ((nerve (Under i.unop)).map (stdSimplex.objEquiv c).op τ),
                   ((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).app m₁ s⟩
                have hf : (f.app V).app m₂ (((presheafDiagBar Q).obj V).map θ pt) =
                    (D.obj V).map θ ((f.app V).app m₁ pt) :=
                  ConcreteCategory.congr_hom ((f.app V).naturality θ) pt
                change (f.app V).app m₂ _ = (D.obj V).map θ ((f.app V).app m₁ pt)
                rw [← hf]
                congr 1
                refine Sigma.ext ?_ (heq_of_eq ?_)
                · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
                    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
                · have hnat : ((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).app m₂
                      (((Q.obj i.unop).obj V).map θ s) =
                      ((Q.obj (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).right).obj V).map θ
                        (((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).app m₁ s) :=
                    ConcreteCategory.congr_hom
                      (((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).naturality θ) s
                  change ((Q.map (τ.obj ((θ.unop ≫ stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).app m₂
                      (((Q.obj i.unop).obj V).map θ s) = _
                  have hw : (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom ≫
                      (τ.map (homOfLE ((stdSimplex.objEquiv c).toOrderHom.monotone
                        (Fin.zero_le (θ.unop.toOrderHom 0))))).right =
                      (τ.obj ((θ.unop ≫ stdSimplex.objEquiv c).toOrderHom 0)).hom :=
                    (τ.map (homOfLE ((stdSimplex.objEquiv c).toOrderHom.monotone
                      (Fin.zero_le (θ.unop.toOrderHom 0))))).w
                  rw [← hw, Q.map_comp]
                  change ((Q.map _).app V).app m₂ (((Q.map _).app V).app m₂
                      (((Q.obj i.unop).obj V).map θ s)) = _
                  rw [hnat]
                  rfl }
          naturality := fun {V W} g ↦ by
            apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
            let pt : ((presheafDiagBar Q).obj V).obj m :=
              ⟨(nerveMap (Under.forget i.unop)).app m
                  ((nerve (Under i.unop)).map (stdSimplex.objEquiv c).op τ),
               ((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).app m s⟩
            have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g) m) pt
            have hQ : ((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app W).app m
                (((Q.obj i.unop).map g).app m s) =
                ((Q.obj (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).right).map g).app m
                  (((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).app m s) :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app ((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).naturality g) m) s
            change ((f.app W).app m)
                ⟨(nerveMap (Under.forget i.unop)).app m
                    ((nerve (Under i.unop)).map (stdSimplex.objEquiv c).op τ),
                 ((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app W).app m
                    (((Q.obj i.unop).map g).app m s)⟩ =
              (D.map g).app m ((f.app V).app m pt)
            rw [hQ]
            exact hf }
      naturality := fun {n₁ n₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro τ
        apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
        apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
        rfl }
  naturality {i j} g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro τ
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    have hQ : ((Q.map (g.unop ≫ (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom)).app V).app m s =
        ((Q.map (τ.obj ((stdSimplex.objEquiv c).toOrderHom 0)).hom).app V).app m
          (((Q.map g.unop).app V).app m s) := by
      rw [Q.map_comp]; rfl
    refine congrArg ((f.app V).app m) (Sigma.ext ?_ (heq_of_eq hQ))
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

/-- Inverse map `(underNerveWeight I ⟶ presheafMappingDiagram Q D) → (presheafDiagBar Q ⟶ D)`. -/
private def presheafDiagBarHomFrom {X : TopCat.{u}} {B : Set (Opens X)}
    (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) (D : Bᵒᵖ ⥤ SSet.{u})
    (α : underNerveWeight I ⟶ presheafMappingDiagram Q D) :
    presheafDiagBar Q ⟶ D where
  app V :=
    { app := fun n ↦ ↾fun p ↦
        (((α.app (op (p.1.obj 0))).app n (underChainLift p.1)).app V).app n
          (p.2, stdSimplex.objEquiv.symm (𝟙 n.unop))
      naturality := fun {n₁ n₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
        have hchain : ((underNerveWeight I).map
              (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).op).app n₂
            (underChainLift ((nerve I).map θ σ)) =
            (nerve (Under (σ.obj 0))).map θ (underChainLift σ) := by
          refine CategoryTheory.Functor.ext (fun k ↦ under_obj_ext rfl (by
              change (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫
                  σ.map (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le k)))) ≫ 𝟙 _ =
                σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom k)))
              rw [Category.comp_id, ← σ.map_comp]
              rfl)) (fun {k l} h ↦ ?_)
          apply Under.UnderMorphism.ext
          rw [under_eqToHom_comp_right]; simp; rfl
        have hnatI := ConcreteCategory.congr_hom
          (NatTrans.congr_app (α.naturality
            (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).op) n₂)
          (underChainLift ((nerve I).map θ σ))
        let pt₂ : ((presheafTensor (Q.obj (σ.obj 0)) (stdSimplex.obj n₂.unop)).obj V).obj n₂ :=
          (((Q.obj (σ.obj 0)).obj V).map θ s, stdSimplex.objEquiv.symm (𝟙 n₂.unop))
        have hnatI_pt : (((α.app (op (σ.obj 0))).app n₂
              (((underNerveWeight I).map
                (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).op).app n₂
                (underChainLift ((nerve I).map θ σ)))).app V).app n₂ pt₂ =
            (((α.app (op (((nerve I).map θ σ).obj 0))).app n₂
              (underChainLift ((nerve I).map θ σ))).app V).app n₂
              (((Q.map (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).app V).app n₂
                (((Q.obj (σ.obj 0)).obj V).map θ s), stdSimplex.objEquiv.symm (𝟙 n₂.unop)) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (NatTrans.congr_app hnatI V) n₂) pt₂
        have hnatN := ConcreteCategory.congr_hom ((α.app (op (σ.obj 0))).naturality θ)
          (underChainLift σ)
        have hnatN_pt : (((α.app (op (σ.obj 0))).app n₂
              ((nerve (Under (σ.obj 0))).map θ (underChainLift σ))).app V).app n₂ pt₂ =
            (((α.app (op (σ.obj 0))).app n₁ (underChainLift σ)).app V).app n₂
              (((Q.obj (σ.obj 0)).obj V).map θ s,
                (stdSimplex.map θ.unop).app n₂ (stdSimplex.objEquiv.symm (𝟙 n₂.unop))) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (NatTrans.congr_app hnatN V) n₂) pt₂
        let pt₁ : ((presheafTensor (Q.obj (σ.obj 0)) (stdSimplex.obj n₁.unop)).obj V).obj n₁ :=
          (s, stdSimplex.objEquiv.symm (𝟙 n₁.unop))
        have hnatS := ConcreteCategory.congr_hom
          ((((α.app (op (σ.obj 0))).app n₁ (underChainLift σ)).app V).naturality θ) pt₁
        change (((α.app (op (((nerve I).map θ σ).obj 0))).app n₂
            (underChainLift ((nerve I).map θ σ))).app V).app n₂
            (((Q.map (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).app V).app n₂
              (((Q.obj (σ.obj 0)).obj V).map θ s), stdSimplex.objEquiv.symm (𝟙 n₂.unop)) = _
        rw [← hnatI_pt, hchain, hnatN_pt]
        exact hnatS }
  naturality {V W} g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    let pt : ((presheafTensor (Q.obj (σ.obj 0)) (stdSimplex.obj n.unop)).obj V).obj n :=
      (s, stdSimplex.objEquiv.symm (𝟙 n.unop))
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (((α.app (op (σ.obj 0))).app n (underChainLift σ)).naturality g) n) pt

/-- Natural transposition bijection `(presheafDiagBar Q ⟶ D) ≃ (underNerveWeight I ⟶ presheafMappingDiagram Q D)`. -/
private def presheafDiagBarHomEquiv {X : TopCat.{u}} {B : Set (Opens X)}
    (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) (D : Bᵒᵖ ⥤ SSet.{u}) :
    (presheafDiagBar Q ⟶ D) ≃ (underNerveWeight I ⟶ presheafMappingDiagram Q D) where
  toFun := presheafDiagBarHomTo Q D
  invFun := presheafDiagBarHomFrom Q D
  left_inv f := by
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
    change (f.app V).app n ⟨_, ((Q.map (σ.map (𝟙 (0 : Fin _)))).app V).app n s⟩ = (f.app V).app n ⟨σ, s⟩
    congr 1
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    · rw [σ.map_id, Q.map_id]; rfl
  right_inv α := by
    apply NatTrans.ext; funext i; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro τ
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    let θ : m.unop ⟶ n.unop := stdSimplex.objEquiv c
    let σ' : (nerve I).obj m := (nerveMap (Under.forget i.unop)).app m
      ((nerve (Under i.unop)).map θ.op τ)
    have hchain : ((underNerveWeight I).map (τ.obj (θ.toOrderHom 0)).hom.op).app m (underChainLift σ') =
        (nerve (Under i.unop)).map θ.op τ := by
      refine CategoryTheory.Functor.ext (fun k ↦ under_obj_ext rfl (by
          change ((τ.obj (θ.toOrderHom 0)).hom ≫
              (τ.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le k)))).right) ≫ 𝟙 _ =
            (τ.obj (θ.toOrderHom k)).hom
          rw [Category.comp_id]
          exact (τ.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le k)))).w)) (fun {k l} h ↦ ?_)
      apply Under.UnderMorphism.ext
      rw [under_eqToHom_comp_right]; simp; rfl
    have hnatI := ConcreteCategory.congr_hom
      (NatTrans.congr_app (α.naturality (τ.obj (θ.toOrderHom 0)).hom.op) m) (underChainLift σ')
    let ptm : ((presheafTensor (Q.obj i.unop) (stdSimplex.obj m.unop)).obj V).obj m :=
      (s, stdSimplex.objEquiv.symm (𝟙 m.unop))
    have hnatI_pt : (((α.app i).app m (((underNerveWeight I).map
          (τ.obj (θ.toOrderHom 0)).hom.op).app m (underChainLift σ'))).app V).app m ptm =
        (((α.app (op (σ'.obj 0))).app m (underChainLift σ')).app V).app m
          (((Q.map (τ.obj (θ.toOrderHom 0)).hom).app V).app m s,
            stdSimplex.objEquiv.symm (𝟙 m.unop)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hnatI V) m) ptm
    have hnatN := ConcreteCategory.congr_hom ((α.app i).naturality θ.op) τ
    have hnatN_pt : (((α.app i).app m ((nerve (Under i.unop)).map θ.op τ)).app V).app m ptm =
        (((α.app i).app n τ).app V).app m
          (s, (stdSimplex.map θ).app m (stdSimplex.objEquiv.symm (𝟙 m.unop))) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hnatN V) m) ptm
    change (((α.app (op (σ'.obj 0))).app m (underChainLift σ')).app V).app m
        (((Q.map (τ.obj (θ.toOrderHom 0)).hom).app V).app m s, stdSimplex.objEquiv.symm (𝟙 m.unop)) = _
    rw [← hnatI_pt, hchain, hnatN_pt]
    have hc : (stdSimplex.map θ).app m (stdSimplex.objEquiv.symm (𝟙 m.unop)) = c := by
      apply stdSimplex.objEquiv.injective
      change 𝟙 m.unop ≫ θ = stdSimplex.objEquiv c
      rw [Category.id_comp]
    rw [hc]

private theorem presheafDiagBarHomEquiv_natural {X : TopCat.{u}} {B : Set (Opens X)}
    (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) {E D : Bᵒᵖ ⥤ SSet.{u}} (f : presheafDiagBar Q ⟶ E) (p : E ⟶ D) :
    presheafDiagBarHomEquiv Q D (f ≫ p) =
      presheafDiagBarHomEquiv Q E f ≫ presheafMappingDiagramMap Q p :=
  rfl

/-- **Projective cofibrancy of `presheafDiagBar Q`**: if every stage `Q.obj i` is projectively
cofibrant in `Bᵒᵖ ⥤ SSet.{u}`, then `presheafDiagBar Q` is projectively cofibrant. -/
theorem isCofibrant_presheafDiagBar {X : TopCat.{u}} {B : Set (Opens X)}
    (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u}))
    (hQ : ∀ i, letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant (Q.obj i)) :
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsCofibrant (presheafDiagBar Q) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro E D p hp
  have hp_map : ∀ i : Iᵒᵖ, trivialKanFibrations ((presheafMappingDiagramMap Q p).app i) := by
    intro i
    let T := simplicialPresheafSimplicialTensorCotensor B
    have hT := projectiveKanQuillen_isModelCompatible B
    have : IsCofibrant (Q.obj i.unop) := hQ i.unop
    rw [trivialKanFibrations_iff]
    intro n
    have hsm : Cofibration (T.pushoutProduct (initial.to (Q.obj i.unop)) (SSet.boundary n).ι) :=
      hT.1 (initial.to (Q.obj i.unop)) (SSet.boundary n).ι inferInstance inferInstance
    have hlift_pp : HasLiftingProperty
        (T.pushoutProduct (initial.to (Q.obj i.unop)) (SSet.boundary n).ι) p :=
      (trivialFibrations_llp (C := Bᵒᵖ ⥤ SSet.{u}) ▸ (cofibration_iff _).1 hsm) _ hp
    have hEmpty : ∀ (V : Bᵒᵖ) (d : SimplexCategoryᵒᵖ),
        IsEmpty (((⊥_ (Bᵒᵖ ⥤ SSet.{u})).obj V).obj d) := fun V d ↦
      ⟨fun x ↦ (((initial.to ((Functor.const Bᵒᵖ).obj
        ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}))).app V).app d x).elim⟩
    have hInit : ∀ K : SSet.{u},
        IsInitial (((presheafTensorBifunctor B).obj (⊥_ (Bᵒᵖ ⥤ SSet.{u}))).obj K) := fun K ↦
      IsInitial.ofUniqueHom
        (fun G ↦
          { app := fun V ↦
              { app := fun d ↦ ↾fun z ↦ False.elim ((hEmpty V d).false z.1)
                naturality := fun _ _ _ ↦ by
                  apply ConcreteCategory.hom_ext; intro z
                  exact False.elim ((hEmpty V _).false z.1) }
            naturality := fun _ _ _ ↦ by
              apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
              exact False.elim ((hEmpty _ d).false z.1) })
        (fun G m ↦ by
          apply NatTrans.ext; funext V; apply NatTrans.ext; funext d
          apply ConcreteCategory.hom_ext; intro z
          exact False.elim ((hEmpty V d).false z.1))
    let hInit1 := hInit (SSet.boundary n)
    let hInit2 := hInit (Δ[n] : SSet.{u})
    let ePO : pushout (((presheafTensorBifunctor B).map (initial.to (Q.obj i.unop))).app (SSet.boundary n))
          (((presheafTensorBifunctor B).obj (⊥_ (Bᵒᵖ ⥤ SSet.{u}))).map (SSet.boundary n).ι) ≅
        ((presheafTensorBifunctor B).obj (Q.obj i.unop)).obj (SSet.boundary n) :=
      { hom := pushout.desc (𝟙 _) (hInit2.to _) (hInit1.hom_ext _ _)
        inv := pushout.inl _ _
        hom_inv_id := by
          apply pushout.hom_ext
          · rw [pushout.inl_desc_assoc, Category.id_comp, Category.comp_id]
          · exact hInit2.hom_ext _ _
        inv_hom_id := pushout.inl_desc _ _ _ }
    let eArr : Arrow.mk (T.pushoutProduct (initial.to (Q.obj i.unop)) (SSet.boundary n).ι) ≅
        Arrow.mk (((presheafTensorBifunctor B).obj (Q.obj i.unop)).map (SSet.boundary n).ι) :=
      Arrow.isoMk ePO (Iso.refl _) (by
        apply pushout.hom_ext
        · change pushout.inl _ _ ≫ ePO.hom ≫
              ((presheafTensorBifunctor B).obj (Q.obj i.unop)).map _ =
            pushout.inl _ _ ≫ T.pushoutProduct _ _ ≫ 𝟙 _
          rw [Category.comp_id, ← Category.assoc, pushout.inl_desc, Category.id_comp]
          exact (pushout.inl_desc _ _ _).symm
        · exact hInit2.hom_ext _ _)
    have hlift_ten : HasLiftingProperty
        (((presheafTensorBifunctor B).obj (Q.obj i.unop)).map (SSet.boundary n).ι) p :=
      (HasLiftingProperty.iff_of_arrow_iso_left eArr p).1 hlift_pp
    exact (((presheafTensorHom B).adj (Q.obj i.unop)).hasLiftingProperty_iff _ _).1 hlift_ten
  have hlift := hasLiftingProperty_underNerveWeight I (presheafMappingDiagramMap Q p) hp_map
  constructor
  intro u v sq
  have hsq' : CommSq (initial.to (presheafMappingDiagram Q E)) (initial.to (underNerveWeight I))
      (presheafMappingDiagramMap Q p) (presheafDiagBarHomEquiv Q D v) :=
    ⟨initial.hom_ext _ _⟩
  let l' : underNerveWeight I ⟶ presheafMappingDiagram Q E := hsq'.lift
  let l : presheafDiagBar Q ⟶ E := (presheafDiagBarHomEquiv Q E).symm l'
  refine ⟨⟨⟨l, initial.hom_ext _ _, ?_⟩⟩⟩
  apply (presheafDiagBarHomEquiv Q D).injective
  rw [presheafDiagBarHomEquiv_natural, Equiv.apply_symm_apply]
  exact hsq'.fac_right

end PresheafDiagBar

/-! ### Section 4: Relative realization of `presheafDiagBar Q` is isomorphic over `X` to `thinBar Y` -/

section RealizationOfPresheafDiagBar

variable {X : TopCat.{u}} {B : Set (Opens X)} {I : Type u} [SmallCategory I]

/-- Action of `(relativeRealizationFunctor X B).map η` on a generating cell `RelativeRealization.ι`. -/
private theorem relativeRealizationFunctor_map_ι {F G : Bᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G)
    (V : B) (n : SimplexCategory) (a : (F.obj (op V)).obj (op n))
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    ((relativeRealizationFunctor X B).map η).left (RelativeRealization.ι F V n a z) =
      RelativeRealization.ι G V n ((η.app (op V)).app (op n) a) z := by
  have h := congrArg (fun ξ : F ⟶ relativeSingularBasisPresheaf B (RelativeRealization.obj G) ↦
      ((ξ.app (op V)).app (op n) a).val z)
    ((RelativeRealization.homEquiv F (RelativeRealization.obj G)).apply_symm_apply
      (η ≫ RelativeRealization.homEquiv G (RelativeRealization.obj G)
        (𝟙 (RelativeRealization.obj G))))
  exact (RelativeRealization.homEquiv_apply F (RelativeRealization.obj G)
      ((relativeRealizationFunctor X B).map η) V n a z).symm.trans
    (h.trans (RelativeRealization.homEquiv_apply G (RelativeRealization.obj G)
      (𝟙 (RelativeRealization.obj G)) V n ((η.app (op V)).app (op n) a) z))

/-- The underlying presheaf morphism for `relativeRealizationPresheafDiagBarHom Q`. -/
private def relativeRealizationPresheafDiagBarPresheafHom (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) :
    presheafDiagBar Q ⟶
      relativeSingularBasisPresheaf B (thinBar (Q ⋙ relativeRealizationFunctor X B)) :=
  let Y := Q ⋙ relativeRealizationFunctor X B
  { app := fun V ↦
      { app := fun n ↦ ↾fun p ↦
          ⟨⟨fun z ↦ thinRealizationMk (simplicialReplacement Y)
              ⟨n.unop, ⟨p.1, RelativeRealization.ι (Q.obj (p.1.obj 0)) V.unop n.unop p.2 z⟩, z.2⟩,
            by
              have h1 : Continuous (fun z : (V.unop.1 : Set X) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
                  (⟨p.1, RelativeRealization.ι (Q.obj (p.1.obj 0)) V.unop n.unop p.2 z⟩ :
                    (simplicialReplacement Y).obj (op n.unop))) :=
                (continuous_sigmaMk (i := p.1)).comp
                  (RelativeRealization.ι (Q.obj (p.1.obj 0)) V.unop n.unop p.2).continuous
              have h2 : Continuous (fun z : (V.unop.1 : Set X) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
                  (⟨n.unop, ⟨p.1, RelativeRealization.ι (Q.obj (p.1.obj 0)) V.unop n.unop p.2 z⟩, z.2⟩ :
                    ThinRealizationChart (simplicialReplacement Y))) :=
                (continuous_sigmaMk (i := n.unop)).comp (h1.prodMk continuous_snd)
              exact (continuous_thinRealizationMk _).comp h2⟩,
           fun z ↦ RelativeRealization.base_ι (Q.obj (p.1.obj 0)) V.unop n.unop p.2 z⟩
        naturality := fun {n₁ n₂} θ ↦ by
          rcases V with ⟨V⟩; rcases n₁ with ⟨n₁⟩; rcases n₂ with ⟨n₂⟩; rcases θ with ⟨θ⟩
          apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
          apply Subtype.ext; ext ⟨x, t⟩
          have hQmap : RelativeRealization.ι (Q.obj (((nerve I).map θ.op σ).obj 0)) V n₂
              (((Q.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op V)).app (op n₂)
                (((Q.obj (σ.obj 0)).obj (op V)).map θ.op s)) (x, t) =
              (Y.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).left
                (RelativeRealization.ι (Q.obj (σ.obj 0)) V n₂
                  (((Q.obj (σ.obj 0)).obj (op V)).map θ.op s) (x, t)) :=
            (relativeRealizationFunctor_map_ι (X := X) (B := B)
              (Q.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))))
              V n₂ (((Q.obj (σ.obj 0)).obj (op V)).map θ.op s) (x, t)).symm
          change thinRealizationMk (simplicialReplacement Y)
              ⟨n₂, ⟨(nerve I).map θ.op σ,
                RelativeRealization.ι (Q.obj (((nerve I).map θ.op σ).obj 0)) V n₂
                  (((Q.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op V)).app (op n₂)
                    (((Q.obj (σ.obj 0)).obj (op V)).map θ.op s)) (x, t)⟩, t⟩ =
            thinRealizationMk (simplicialReplacement Y)
              ⟨n₁, ⟨σ, RelativeRealization.ι (Q.obj (σ.obj 0)) V n₁ s
                (x, t.map θ.toOrderHom)⟩, t.map θ.toOrderHom⟩
          rw [hQmap, RelativeRealization.ι_simplex]
          exact thinRealizationMk_rel (simplicialReplacement Y) θ
            ⟨σ, RelativeRealization.ι (Q.obj (σ.obj 0)) V n₁ s
              (x, t.map θ.toOrderHom)⟩ t }
    naturality := fun {V W} f ↦ by
      rcases V with ⟨V⟩; rcases W with ⟨W⟩; rcases f with ⟨f⟩
      apply NatTrans.ext; funext n; rcases n with ⟨n⟩; apply ConcreteCategory.hom_ext; rintro ⟨σ, s⟩
      apply Subtype.ext; ext ⟨x, t⟩
      change thinRealizationMk (simplicialReplacement Y)
          ⟨n, ⟨σ, RelativeRealization.ι (Q.obj (σ.obj 0)) W n
            (((Q.obj (σ.obj 0)).map f.op).app (op n) s) (x, t)⟩, t⟩ = _
      rw [RelativeRealization.ι_restrict]
      rfl }

/-- The canonical morphism `|presheafDiagBar Q|_X ⟶ thinBar (Q ⋙ |-|_X)` in `Over X`,
defined via `RelativeRealization.homEquiv`. -/
def relativeRealizationPresheafDiagBarHom (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) :
    (relativeRealizationFunctor X B).obj (presheafDiagBar Q) ⟶
      thinBar (Q ⋙ relativeRealizationFunctor X B) :=
  (RelativeRealization.homEquiv (presheafDiagBar Q)
    (thinBar (Q ⋙ relativeRealizationFunctor X B))).symm
    (relativeRealizationPresheafDiagBarPresheafHom Q)

/-- Action of `relativeRealizationPresheafDiagBarHom Q` on generating cells `RelativeRealization.ι`. -/
theorem relativeRealizationPresheafDiagBarHom_ι (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u}))
    (V : B) (n : SimplexCategory) (σ : (nerve I).obj (op n))
    (s : ((Q.obj (σ.obj 0)).obj (op V)).obj (op n))
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    (relativeRealizationPresheafDiagBarHom Q).left
        (RelativeRealization.ι (presheafDiagBar Q) V n ⟨σ, s⟩ z) =
      thinRealizationMk (simplicialReplacement (Q ⋙ relativeRealizationFunctor X B))
        ⟨n, ⟨σ, RelativeRealization.ι (Q.obj (σ.obj 0)) V n s z⟩, z.2⟩ := by
  have h := congrArg (fun ξ : presheafDiagBar Q ⟶
      relativeSingularBasisPresheaf B (thinBar (Q ⋙ relativeRealizationFunctor X B)) ↦
      ((ξ.app (op V)).app (op n) ⟨σ, s⟩).val z)
    ((RelativeRealization.homEquiv (presheafDiagBar Q)
      (thinBar (Q ⋙ relativeRealizationFunctor X B))).apply_symm_apply
      (relativeRealizationPresheafDiagBarPresheafHom Q))
  exact (RelativeRealization.homEquiv_apply (presheafDiagBar Q)
      (thinBar (Q ⋙ relativeRealizationFunctor X B))
      (relativeRealizationPresheafDiagBarHom Q) V n ⟨σ, s⟩ z).symm.trans h

/-- For a simplex `σ : (nerve I)_n`, the presheaf chart morphism
`Q(σ(0)) ⊗ Δ[n] ⟶ presheafDiagBar Q`. -/
private def presheafDiagBarChartMap (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u}))
    (n : SimplexCategory) (σ : (nerve I).obj (op n)) :
    presheafTensor (Q.obj (σ.obj 0)) (stdSimplex.{u}.obj n) ⟶ presheafDiagBar Q where
  app V :=
    { app := fun m ↦ ↾fun p ↦
        ⟨(nerve I).map (stdSimplex.objEquiv p.2).op σ,
         ((Q.map (σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv p.2).toOrderHom 0))))).app V).app m p.1⟩
      naturality := fun {m₁ m₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
        · have hnat : ((Q.map (σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0))))).app V).app m₂
              (((Q.obj (σ.obj 0)).obj V).map θ s) =
              ((Q.obj (σ.obj ((stdSimplex.objEquiv c).toOrderHom 0))).obj V).map θ
                (((Q.map (σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0))))).app V).app m₁ s) :=
            ConcreteCategory.congr_hom
              (((Q.map (σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0))))).app V).naturality θ) s
          have harrow : σ.map (homOfLE (Fin.zero_le ((θ.unop ≫ stdSimplex.objEquiv c).toOrderHom 0))) =
              σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0))) ≫
              ((nerve I).map (stdSimplex.objEquiv c).op σ).map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) := by
            change σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom (θ.unop.toOrderHom 0)))) =
              σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0))) ≫
              σ.map (homOfLE ((stdSimplex.objEquiv c).toOrderHom.monotone (Fin.zero_le (θ.unop.toOrderHom 0))))
            rw [← σ.map_comp]; rfl
          change ((Q.map (σ.map (homOfLE (Fin.zero_le ((θ.unop ≫ stdSimplex.objEquiv c).toOrderHom 0))))).app V).app m₂
              (((Q.obj (σ.obj 0)).obj V).map θ s) = _
          rw [harrow, Q.map_comp]
          change ((Q.map _).app V).app m₂ (((Q.map _).app V).app m₂ (((Q.obj (σ.obj 0)).obj V).map θ s)) = _
          rw [hnat]
          rfl }
  naturality {V W} f := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Q.map (σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0))))).naturality f) m) s

/-- Induced morphism `presheafTensor F K ⟶ presheafTensor G L` from `η : F ⟶ G` and `k : K ⟶ L`. -/
private def presheafTensorBimap {F G : Bᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G) {K L : SSet.{u}} (k : K ⟶ L) :
    presheafTensor F K ⟶ presheafTensor G L :=
  ((presheafTensorBifunctor B).map η).app K ≫ ((presheafTensorBifunctor B).obj G).map k

/-- Naturality of `RelativeRealization.tensorHomeomorph` with respect to a presheaf map `η` and
a simplex operator `θ : m ⟶ n`. -/
private theorem tensorHomeomorph_naturality {F G : Bᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G)
    {m n : SimplexCategory} (θ : m ⟶ n)
    (y : RelativeRealization.Space F) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    ((relativeRealizationFunctor X B).map (presheafTensorBimap η (stdSimplex.map θ))).left
        ((RelativeRealization.tensorHomeomorph F m).symm (y, t)) =
      (RelativeRealization.tensorHomeomorph G n).symm
        (((relativeRealizationFunctor X B).map η).left y, t.map θ.toOrderHom) := by
  apply (RelativeRealization.tensorHomeomorph G n).injective
  rw [Homeomorph.apply_symm_apply]
  refine (RelativeRealization.quotient_ext (presheafTensor F (stdSimplex.obj m))
    (f := fun z ↦ RelativeRealization.tensorHomeomorph G n
      (((relativeRealizationFunctor X B).map (presheafTensorBimap η (stdSimplex.map θ))).left z))
    (g := fun z ↦ (((relativeRealizationFunctor X B).map η).left
        (RelativeRealization.tensorHomeomorph F m z).1,
      (RelativeRealization.tensorHomeomorph F m z).2.map θ.toOrderHom))
    ?_ ((RelativeRealization.tensorHomeomorph F m).symm (y, t))).trans (by
      rw [Homeomorph.apply_symm_apply])
  intro V d ⟨a, b⟩ z
  have h1 := relativeRealizationFunctor_map_ι (X := X) (B := B)
    (presheafTensorBimap η (stdSimplex.map θ)) V d (a, b) z
  have h2 := relativeRealizationFunctor_map_ι (X := X) (B := B) η V d a z
  rw [h1]
  change (RelativeRealization.ι G V d ((η.app (op V)).app (op d) a) z,
      z.2.map (stdSimplex.objEquiv ((stdSimplex.map θ).app (op d) b)).toOrderHom) =
    (((relativeRealizationFunctor X B).map η).left (RelativeRealization.ι F V d a z),
      (z.2.map (stdSimplex.objEquiv b).toOrderHom).map θ.toOrderHom)
  rw [h2, StdSimplex.map_map]
  rfl

/-- Inverse morphism `thinBar (Q ⋙ |-|_X) ⟶ |presheafDiagBar Q|_X` in `Over X`, assembled from
`RelativeRealization.tensorHomeomorph` and `presheafDiagBarChartMap`. -/
def relativeRealizationPresheafDiagBarInv (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) :
    thinBar (Q ⋙ relativeRealizationFunctor X B) ⟶
      (relativeRealizationFunctor X B).obj (presheafDiagBar Q) :=
  let Y := Q ⋙ relativeRealizationFunctor X B
  let chartFn : ThinRealizationChart (simplicialReplacement Y) →
      RelativeRealization.Space (presheafDiagBar Q) := fun c ↦
    ((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q c.1 c.2.1.1)).left
      ((RelativeRealization.tensorHomeomorph (Q.obj (c.2.1.1.obj 0)) c.1).symm (c.2.1.2, c.2.2))
  have hcont : Continuous chartFn := by
    apply continuous_sigma
    intro n
    let e : ((Σ σ : (nerve I).obj (op n), RelativeRealization.Space (Q.obj (σ.obj 0))) ×
          StdSimplex ℝ (Fin (n.len + 1))) ≃ₜ
        (Σ σ : (nerve I).obj (op n),
          RelativeRealization.Space (Q.obj (σ.obj 0)) × StdSimplex ℝ (Fin (n.len + 1))) :=
      Homeomorph.sigmaProdDistrib
    refine e.symm.comp_continuous_iff'.1 ?_
    apply continuous_sigma
    intro σ
    exact (((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q n σ)).left.hom.continuous).comp
      (RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).symm.continuous
  have hrel : ∀ {m n : SimplexCategory} (θ : m ⟶ n)
      (e : (simplicialReplacement Y).obj (op n)) (w : StdSimplex ℝ (Fin (m.len + 1))),
      chartFn ⟨m, (simplicialReplacement Y).map θ.op e, w⟩ =
        chartFn ⟨n, e, w.map θ.toOrderHom⟩ := by
    intro m n θ ⟨σ, y⟩ w
    dsimp only [chartFn]
    let f : σ.obj 0 ⟶ ((nerve I).map θ.op σ).obj 0 :=
      σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
    have h1 := tensorHomeomorph_naturality (X := X) (B := B) (Q.map f) (𝟙 m) y w
    have hstd : StdSimplex.map (SimplexCategory.Hom.toOrderHom (𝟙 m)) w = w := StdSimplex.map_id w
    rw [hstd] at h1
    have h2 : ((relativeRealizationFunctor X B).map (presheafTensorBimap (𝟙 (Q.obj (σ.obj 0))) (stdSimplex.map θ))).left
        ((RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) m).symm (y, w)) =
        (RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).symm (y, w.map θ.toOrderHom) := by
      have h := tensorHomeomorph_naturality (X := X) (B := B) (𝟙 (Q.obj (σ.obj 0))) θ y w
      rw [(relativeRealizationFunctor X B).map_id] at h
      exact h
    change ((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q m ((nerve I).map θ.op σ))).left
        ((RelativeRealization.tensorHomeomorph (Q.obj (((nerve I).map θ.op σ).obj 0)) m).symm
          (((relativeRealizationFunctor X B).map (Q.map f)).left y, w)) =
      ((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q n σ)).left
        ((RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).symm (y, w.map θ.toOrderHom))
    rw [← h1, ← h2]
    change (((relativeRealizationFunctor X B).map (presheafTensorBimap (Q.map f) (stdSimplex.map (𝟙 m))) ≫
        (relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q m ((nerve I).map θ.op σ))).left) _ =
      (((relativeRealizationFunctor X B).map (presheafTensorBimap (𝟙 (Q.obj (σ.obj 0))) (stdSimplex.map θ)) ≫
        (relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q n σ)).left) _
    rw [← (relativeRealizationFunctor X B).map_comp, ← (relativeRealizationFunctor X B).map_comp]
    refine congrArg (fun ξ ↦ ((relativeRealizationFunctor X B).map ξ).left _) ?_
    apply NatTrans.ext; funext W; apply NatTrans.ext; funext k
    apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    refine Sigma.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl) (heq_of_eq ?_)
    have harrow : f ≫ ((nerve I).map θ.op σ).map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0))) =
        σ.map (homOfLE (Fin.zero_le ((stdSimplex.objEquiv c ≫ θ).toOrderHom 0))) := by
      change σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
          σ.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le ((stdSimplex.objEquiv c).toOrderHom 0)))) =
        σ.map (homOfLE (Fin.zero_le (θ.toOrderHom ((stdSimplex.objEquiv c).toOrderHom 0))))
      rw [← σ.map_comp]; rfl
    change ((Q.map (((nerve I).map θ.op σ).map _)).app W).app k (((Q.map f).app W).app k s) =
      ((Q.map (σ.map _)).app W).app k s
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Q.map_comp, harrow]
    rfl
  Over.homMk (TopCat.ofHom (thinRealizationDesc chartFn hcont hrel)) (by
    apply TopCat.Hom.ext; apply ContinuousMap.ext
    intro z
    induction z using Quotient.ind with
    | _ c =>
      change RelativeRealization.base (presheafDiagBar Q) (chartFn c) =
        RelativeRealization.base (Q.obj (c.2.1.1.obj 0)) c.2.1.2
      dsimp only [chartFn]
      have hw := ConcreteCategory.congr_hom
        (Over.w ((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q c.1 c.2.1.1)))
        ((RelativeRealization.tensorHomeomorph (Q.obj (c.2.1.1.obj 0)) c.1).symm (c.2.1.2, c.2.2))
      refine hw.trans ?_
      change RelativeRealization.base (presheafTensor (Q.obj (c.2.1.1.obj 0)) (stdSimplex.obj c.1))
          ((RelativeRealization.tensorHomeomorph (Q.obj (c.2.1.1.obj 0)) c.1).symm (c.2.1.2, c.2.2)) = _
      rw [← RelativeRealization.base_tensorHomeomorph (F := Q.obj (c.2.1.1.obj 0)) c.1,
        Homeomorph.apply_symm_apply])

/-- **Isomorphism `|presheafDiagBar Q|_X ≅ thinBar (Q ⋙ |-|_X)` in `Over X`**. -/
def relativeRealizationPresheafDiagBarIso (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u})) :
    (relativeRealizationFunctor X B).obj (presheafDiagBar Q) ≅
      thinBar (Q ⋙ relativeRealizationFunctor X B) where
  hom := relativeRealizationPresheafDiagBarHom Q
  inv := relativeRealizationPresheafDiagBarInv Q
  hom_inv_id := by
    apply Over.OverMorphism.ext; apply TopCat.Hom.ext; apply ContinuousMap.ext
    refine RelativeRealization.quotient_ext (presheafDiagBar Q) fun V n ⟨σ, s⟩ z ↦ ?_
    change (relativeRealizationPresheafDiagBarInv Q).left
        ((relativeRealizationPresheafDiagBarHom Q).left
          (RelativeRealization.ι (presheafDiagBar Q) V n ⟨σ, s⟩ z)) =
      RelativeRealization.ι (presheafDiagBar Q) V n ⟨σ, s⟩ z
    rw [relativeRealizationPresheafDiagBarHom_ι]
    change ((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q n σ)).left
        ((RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).symm
          (RelativeRealization.ι (Q.obj (σ.obj 0)) V n s z, z.2)) = _
    have hts : (RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).symm
        (RelativeRealization.ι (Q.obj (σ.obj 0)) V n s z, z.2) =
        RelativeRealization.ι (presheafTensor (Q.obj (σ.obj 0)) (stdSimplex.obj n)) V n
          (s, stdSimplex.objEquiv.symm (𝟙 n)) z := by
      apply (RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).injective
      rw [Homeomorph.apply_symm_apply]
      change (RelativeRealization.ι (Q.obj (σ.obj 0)) V n s z, z.2) =
        (RelativeRealization.ι (Q.obj (σ.obj 0)) V n s z, z.2.map id)
      rw [StdSimplex.map_id]
    rw [hts, relativeRealizationFunctor_map_ι]
    refine congrArg (fun a ↦ RelativeRealization.ι (presheafDiagBar Q) V n a z)
      (Sigma.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl) (heq_of_eq ?_))
    change ((Q.map (σ.map (𝟙 (0 : Fin _)))).app (op V)).app (op n) s = s
    rw [σ.map_id, Q.map_id]; rfl
  inv_hom_id := by
    apply Over.OverMorphism.ext; apply TopCat.Hom.ext; apply ContinuousMap.ext
    intro z
    induction z using Quotient.ind with
    | _ c =>
      rcases c with ⟨n, ⟨σ, y⟩, t⟩
      change (relativeRealizationPresheafDiagBarHom Q).left
          (((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q n σ)).left
            ((RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).symm (y, t))) =
        thinRealizationMk (simplicialReplacement (Q ⋙ relativeRealizationFunctor X B))
          ⟨n, ⟨σ, y⟩, t⟩
      refine (RelativeRealization.quotient_ext (presheafTensor (Q.obj (σ.obj 0)) (stdSimplex.obj n))
        (f := fun w ↦ (relativeRealizationPresheafDiagBarHom Q).left
          (((relativeRealizationFunctor X B).map (presheafDiagBarChartMap Q n σ)).left w))
        (g := fun w ↦ thinRealizationMk (simplicialReplacement (Q ⋙ relativeRealizationFunctor X B))
          ⟨n, ⟨σ, (RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n w).1⟩,
            (RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n w).2⟩)
        ?_ ((RelativeRealization.tensorHomeomorph (Q.obj (σ.obj 0)) n).symm (y, t))).trans (by
          rw [Homeomorph.apply_symm_apply])
      intro V d ⟨a, b⟩ ⟨x, u⟩
      rw [relativeRealizationFunctor_map_ι]
      let θ : d ⟶ n := stdSimplex.objEquiv b
      let f : σ.obj 0 ⟶ ((nerve I).map θ.op σ).obj 0 := σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
      change (relativeRealizationPresheafDiagBarHom Q).left
          (RelativeRealization.ι (presheafDiagBar Q) V d
            ⟨(nerve I).map θ.op σ, ((Q.map f).app (op V)).app (op d) a⟩ (x, u)) = _
      rw [relativeRealizationPresheafDiagBarHom_ι]
      have hQ := (relativeRealizationFunctor_map_ι (X := X) (B := B) (Q.map f) V d a (x, u)).symm
      change thinRealizationMk (simplicialReplacement (Q ⋙ relativeRealizationFunctor X B))
          ⟨d, ⟨(nerve I).map θ.op σ,
            RelativeRealization.ι (Q.obj (((nerve I).map θ.op σ).obj 0)) V d
              (((Q.map f).app (op V)).app (op d) a) (x, u)⟩, u⟩ =
        thinRealizationMk (simplicialReplacement (Q ⋙ relativeRealizationFunctor X B))
          ⟨n, ⟨σ, RelativeRealization.ι (Q.obj (σ.obj 0)) V d a (x, u)⟩,
            u.map θ.toOrderHom⟩
      rw [hQ]
      exact thinRealizationMk_rel (simplicialReplacement (Q ⋙ relativeRealizationFunctor X B)) θ
        ⟨σ, RelativeRealization.ι (Q.obj (σ.obj 0)) V d a (x, u)⟩ u

/-- Collapse morphism `thinBar Y ⟶ c.pt` in `Over X` along a cocone `c : Cocone Y`. -/
@[expose] def thinBarCollapse {Y : I ⥤ Over X} (c : Cocone Y) : thinBar Y ⟶ c.pt :=
  let fn : ThinRealizationChart (simplicialReplacement Y) → c.pt.left :=
    fun p ↦ (c.ι.app (p.2.1.1.obj 0)).left p.2.1.2
  have hcont : Continuous fn := by
    apply continuous_sigma
    intro n
    let e : ((Σ σ : (nerve I).obj (op n), (Y.obj (σ.obj 0)).left) ×
          StdSimplex ℝ (Fin (n.len + 1))) ≃ₜ
        (Σ σ : (nerve I).obj (op n),
          (Y.obj (σ.obj 0)).left × StdSimplex ℝ (Fin (n.len + 1))) :=
      Homeomorph.sigmaProdDistrib
    refine e.symm.comp_continuous_iff'.1 ?_
    apply continuous_sigma
    intro σ
    exact (c.ι.app (σ.obj 0)).left.hom.continuous.comp continuous_fst
  have hrel : ∀ {m n : SimplexCategory} (θ : m ⟶ n)
      (e : (simplicialReplacement Y).obj (op n)) (w : StdSimplex ℝ (Fin (m.len + 1))),
      fn ⟨m, (simplicialReplacement Y).map θ.op e, w⟩ = fn ⟨n, e, w.map θ.toOrderHom⟩ := by
    intro m n θ ⟨σ, y⟩ w
    exact ConcreteCategory.congr_hom
      (congrArg Over.Hom.left (c.w (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))))) y
  Over.homMk (TopCat.ofHom (thinRealizationDesc fn hcont hrel)) (by
    apply TopCat.Hom.ext; apply ContinuousMap.ext
    intro z
    induction z using Quotient.ind with
    | _ c0 =>
      exact ConcreteCategory.congr_hom (Over.w (c.ι.app (c0.2.1.1.obj 0))) c0.2.1.2)

/-- Realizing `presheafDiagBarAug Q ≫ colimit.desc Q cQ` agrees via
`relativeRealizationPresheafDiagBarIso Q` with `thinBarCollapse` along the realized cocone. -/
theorem relativeRealizationPresheafDiagBarHom_comp_collapse (Q : I ⥤ (Bᵒᵖ ⥤ SSet.{u}))
    (cQ : Cocone Q) :
    relativeRealizationPresheafDiagBarHom Q ≫
        thinBarCollapse ((relativeRealizationFunctor X B).mapCocone cQ) =
      (relativeRealizationFunctor X B).map (presheafDiagBarAug Q ≫ colimit.desc Q cQ) := by
  apply Over.OverMorphism.ext; apply TopCat.Hom.ext; apply ContinuousMap.ext
  refine RelativeRealization.quotient_ext (presheafDiagBar Q) fun V n ⟨σ, s⟩ z ↦ ?_
  change (thinBarCollapse ((relativeRealizationFunctor X B).mapCocone cQ)).left
      ((relativeRealizationPresheafDiagBarHom Q).left
        (RelativeRealization.ι (presheafDiagBar Q) V n ⟨σ, s⟩ z)) = _
  rw [relativeRealizationPresheafDiagBarHom_ι]
  change ((relativeRealizationFunctor X B).map (cQ.ι.app (σ.obj 0))).left
      (RelativeRealization.ι (Q.obj (σ.obj 0)) V n s z) =
    ((relativeRealizationFunctor X B).map (presheafDiagBarAug Q ≫ colimit.desc Q cQ)).left
      (RelativeRealization.ι (presheafDiagBar Q) V n ⟨σ, s⟩ z)
  rw [relativeRealizationFunctor_map_ι, relativeRealizationFunctor_map_ι]
  refine congrArg (fun a ↦ RelativeRealization.ι cQ.pt V n a z) ?_
  change ((cQ.ι.app (σ.obj 0)).app (op V)).app (op n) s =
    ((colimit.desc Q cQ).app (op V)).app (op n) (((presheafDiagBarAug Q).app (op V)).app (op n) ⟨σ, s⟩)
  rw [presheafDiagBarAug_app_apply]
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (colimit.ι_desc cQ (σ.obj 0)) (op V)) (op n)) s).symm

/-- Cocone on `relativeSectionDiagram Y` induced by a cocone `cY : Cocone Y`. -/
@[expose] def relativeSectionCocone {Y : I ⥤ Over X} (cY : Cocone Y) :
    Cocone (relativeSectionDiagram Y) where
  pt := relativeSingularSet cY.pt ⊤
  ι :=
    { app := fun i ↦ relativeSingularPostcomp (cY.ι.app i) ⊤
      naturality := fun {i j} f ↦ by
        ext n s
        apply Subtype.ext; ext z
        exact ConcreteCategory.congr_hom (congrArg Over.Hom.left (cY.w f)) (s.val z) }

/-- **Whole-space bar cancellation identity**: `barComparison Y` followed by `Sing_X(collapse, X)`
equals `diagBarAug` followed by the ordinary colimit comparison `colimit.desc`. -/
theorem barComparison_comp_collapse {Y : I ⥤ Over X} (cY : Cocone Y) :
    barComparison Y ≫ relativeSingularPostcomp (thinBarCollapse cY) ⊤ =
      diagBarAug (relativeSectionDiagram Y) ≫
        colimit.desc (relativeSectionDiagram Y) (relativeSectionCocone cY) := by
  ext n ⟨σ, s⟩
  apply Subtype.ext; ext z
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.ι_desc (relativeSectionCocone cY) (σ.obj 0)) n) s
  exact (congrArg (fun t : RelativeSingularSimplex cY.pt ⊤ n.unop ↦ t.val z) h).symm

end RealizationOfPresheafDiagBar

/-! ### Section 5: Four-step geometric proof of filtered-colimit preservation on `Shv(ULift X)` -/

section GeometricPreservation

open CartesianMonoidalCategory (lift)
open scoped CategoryTheory.Join CategoryTheory.Prod

/-- Product isomorphism `L(nerve A) ⊗ L(nerve C) ≅ L(nerve (A × C))`. -/
private def prodNerveIso (A C : Type u) [SmallCategory A] [SmallCategory C] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) ⊗
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (A × C)) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun p ↦ ULift.up (p.1.down.prod' p.2.down)
      invFun := fun x ↦ (ULift.up (x.down ⋙ CategoryTheory.Prod.fst A C),
        ULift.up (x.down ⋙ CategoryTheory.Prod.snd A C))
      left_inv := fun ⟨⟨_⟩, ⟨_⟩⟩ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl })
    (fun _ ↦ rfl)

/-- Double right-cone nerve isomorphism
`L(nerve (OrdinaryRightCone (OrdinaryRightCone C))) ≅ (L(nerve C) ⋆ Δ⁰) ⋆ Δ⁰`. -/
private def liftedDoubleRightConeIso (C : Type u) [SmallCategory C] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone (OrdinaryRightCone C))) ≅
      simplicialJoin
        (simplicialJoin ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}))
        (Δ[0] : SSet.{u + 1}) :=
  liftedOrdinaryRightConeIso (OrdinaryRightCone C) ≪≫
    simplicialJoinBifunctor.mapIso ((liftedOrdinaryRightConeIso C).prod (Iso.refl _))

/-- Functor `OrdinaryRightCone C ⥤ OrdinaryRightCone (OrdinaryRightCone C)` sending the original
cone onto the outer cone (base `C` + outer apex). -/
private def outerRightConeIncl (C : Type u) [SmallCategory C] :
    OrdinaryRightCone C ⥤ OrdinaryRightCone (OrdinaryRightCone C) :=
  Join.mapPair (OrdinaryRightCone.incl C) (𝟭 (ULift.{u} (Fin 1)))

/-- Arrow in `OrdinaryRightCone (OrdinaryRightCone C)` from the inner apex to the outer apex. -/
private def doubleConeApexArrow (C : Type u) [SmallCategory C] :
    (OrdinaryRightCone.incl (OrdinaryRightCone C)).obj (OrdinaryRightCone.apex C) ⟶
      OrdinaryRightCone.apex (OrdinaryRightCone C) :=
  Join.edge (OrdinaryRightCone.apex C) (ULift.up 0)

private theorem liftedDoubleRightConeIso_inner (C : Type u) [SmallCategory C] :
    simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫ (liftedDoubleRightConeIso C).inv =
      (liftedOrdinaryRightConeIso C).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (nerveMap (OrdinaryRightCone.incl (OrdinaryRightCone C))) := by
  dsimp only [liftedDoubleRightConeIso]
  rw [Iso.trans_inv, simplicialJoinBifunctor.mapIso_inv, Iso.prod_inv,
    ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  have h := congrArg (· ≫ (liftedOrdinaryRightConeIso (OrdinaryRightCone C)).inv)
    (liftedOrdinaryRightConeIso_base (OrdinaryRightCone C))
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact congrArg ((liftedOrdinaryRightConeIso C).inv ≫ ·) h.symm

private theorem uliftJoinStdIso_naturality_left {X Y : SSet.{u}} (f : X ⟶ Y)
    (d : SimplexCategory) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (stdSimplex.obj d))) ≫
      (uliftJoinStdIso.{u, u + 1} Y d).hom =
    (uliftJoinStdIso.{u, u + 1} X d).hom ≫
      simplicialJoinBifunctor.map
        ((SSet.uliftFunctor.{u + 1, u}).map f ×ₘ 𝟙 (stdSimplex.obj d)) := by
  dsimp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom,
    HigherToposTheory.simplicialJoinBifunctor]
  rw [← Category.assoc, uliftJoinIso_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 2

private theorem uliftJoinStdIso_inr_hom (X : SSet.{u}) (d : SimplexCategory) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInr X (stdSimplex.obj d)) ≫
      (uliftJoinStdIso.{u, u + 1} X d).hom =
    (uliftStdIso.{u, u + 1} d).hom ≫
      simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj X) (stdSimplex.obj d) := by
  dsimp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom,
    HigherToposTheory.simplicialJoinInr, HigherToposTheory.simplicialJoinBifunctor]
  rw [← Category.assoc, uliftJoinIso_inr]
  exact (simplicialJoinInr_naturality (𝟙 _) (uliftStdIso.{u, u + 1} d).hom)

private theorem liftedDoubleRightConeIso_outer (C : Type u) [SmallCategory C] :
    simplicialJoinBifunctor.map
        (simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (liftedDoubleRightConeIso C).inv =
      (liftedOrdinaryRightConeIso C).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (outerRightConeIncl C)) := by
  have hL : (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (outerRightConeIncl C)) ≫
      (liftedOrdinaryRightConeIso (OrdinaryRightCone C)).hom =
      (liftedOrdinaryRightConeIso C).hom ≫
        simplicialJoinBifunctor.map
          ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap (OrdinaryRightCone.incl C)) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) := by
    have hNerve : nerveMap (outerRightConeIncl C) ≫
        (OrdinaryRightCone.nerveIso (OrdinaryRightCone C)).hom =
        (OrdinaryRightCone.nerveIso C).hom ≫
          simplicialJoinBifunctor.map (nerveMap (OrdinaryRightCone.incl C) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      dsimp only [OrdinaryRightCone.nerveIso, outerRightConeIncl,
        HigherToposTheory.simplicialJoinBifunctor, HigherToposTheory.nerveJoinIso]
      have hNJ := nerveJoinIso_naturality (OrdinaryRightCone.incl C) (𝟭 (ULift.{u} (Fin 1)))
      rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hNJ, Category.assoc, Category.assoc,
        Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
      congr 2
    dsimp only [liftedOrdinaryRightConeIso]
    change ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap (outerRightConeIncl C)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (OrdinaryRightCone.nerveIso (OrdinaryRightCone C)).hom) ≫
        (uliftJoinStdIso (nerve (OrdinaryRightCone C)) ⦋0⦌).hom =
      ((SSet.uliftFunctor.{u + 1, u}).map (OrdinaryRightCone.nerveIso C).hom ≫
        (uliftJoinStdIso (nerve C) ⦋0⦌).hom) ≫
        simplicialJoinBifunctor.map
          ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap (OrdinaryRightCone.incl C)) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1}))
    rw [← Functor.map_comp, hNerve, Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    exact uliftJoinStdIso_naturality_left (nerveMap (OrdinaryRightCone.incl C)) ⦋0⦌
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  dsimp only [liftedDoubleRightConeIso, HigherToposTheory.simplicialJoinBifunctor] at hL ⊢
  change (liftedOrdinaryRightConeIso C).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) =
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (outerRightConeIncl C)) ≫
      (liftedOrdinaryRightConeIso (OrdinaryRightCone C)).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((liftedOrdinaryRightConeIso C).hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
  rw [← Category.assoc, hL, Category.assoc,
    ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
  congr 2
  refine CategoryTheory.Prod.hom_ext ?_ ?_
  · exact (liftedOrdinaryRightConeIso_base C).symm
  · simp

private theorem liftedDoubleRightConeIso_apexEdge (C : Type u) [SmallCategory C] :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map
        (simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (liftedDoubleRightConeIso C).inv =
    SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ (doubleConeApexArrow C))) := by
  have h1 : (SSet.uliftFunctor.{u + 1, u}).map
        (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve (OrdinaryRightCone C))
          (nerveEquiv.symm (OrdinaryRightCone.apex C))) ≫
      (liftedOrdinaryRightConeIso C).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) := by
    have h0 := OrdinaryRightCone.nerveIso_hom_apex C
    dsimp only [liftedOrdinaryRightConeIso]
    change ((SSet.uliftFunctor.{u + 1, u}).map
        (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve (OrdinaryRightCone C))
          (nerveEquiv.symm (OrdinaryRightCone.apex C))) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (OrdinaryRightCone.nerveIso C).hom) ≫
        (uliftJoinStdIso (nerve C) ⦋0⦌).hom = _
    rw [← Functor.map_comp, h0]
    exact uliftJoinStdIso_inr_hom (nerve C) ⦋0⦌
  -- Verify equality by checking on the identity 1-simplex `id : ⦋1⦌ ⟶ ⦋1⦌` via `yonedaEquiv`.
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ULift.ext
  have hsrc : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone (OrdinaryRightCone C)))).δ 1
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (liftedDoubleRightConeIso C).inv)) =
      ULift.up (nerveEquiv.symm ((OrdinaryRightCone.incl (OrdinaryRightCone C)).obj
        (OrdinaryRightCone.apex C))) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
        CosimplicialObject.δ]
      congr 1; ext i : 3; fin_cases i; rfl
    rw [hδ1, simplicialJoinInl_naturality, Category.assoc, liftedDoubleRightConeIso_inner]
    have hpt : simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ≫
        (liftedOrdinaryRightConeIso C).inv =
        SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C))) := by
      rw [Iso.comp_inv_eq]
      have hmap0 : SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C))) =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map
              (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve (OrdinaryRightCone C))
                (nerveEquiv.symm (OrdinaryRightCone.apex C))) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hmap0, Category.assoc, h1, Iso.inv_hom_id_assoc]
      rfl
    rw [← Category.assoc, hpt, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have htgt : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone (OrdinaryRightCone C)))).δ 0
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (liftedDoubleRightConeIso C).inv)) =
      ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex (OrdinaryRightCone C))) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
        CosimplicialObject.δ]
      congr 1; ext i : 3; fin_cases i; rfl
    rw [hδ0, simplicialJoinInr_naturality, Category.id_comp]
    dsimp only [liftedDoubleRightConeIso]
    rw [Iso.trans_inv, simplicialJoinBifunctor.mapIso_inv, Iso.prod_inv,
      ← Category.assoc, simplicialJoinInr_naturality, Iso.refl_inv]
    dsimp only [Functor.const_obj_obj]
    rw [Category.id_comp]
    have hpt : simplicialJoinInr
          ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone C))) (Δ[0] : SSet.{u + 1}) ≫
        (liftedOrdinaryRightConeIso (OrdinaryRightCone C)).inv =
        SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex (OrdinaryRightCone C)))) := by
      rw [Iso.comp_inv_eq]
      have h0 := OrdinaryRightCone.nerveIso_hom_apex (OrdinaryRightCone C)
      have hmap0 : SSet.yonedaEquiv.symm
            (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex (OrdinaryRightCone C)))) =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map
              (SSet.const (X := (Δ[0] : SSet.{u}))
                (Y := nerve (OrdinaryRightCone (OrdinaryRightCone C)))
                (nerveEquiv.symm (OrdinaryRightCone.apex (OrdinaryRightCone C)))) := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
      dsimp only [liftedOrdinaryRightConeIso]
      rw [hmap0]
      change simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone C)))
          (Δ[0] : SSet.{u + 1}) =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          ((SSet.uliftFunctor.{u + 1, u}).map
              (SSet.const (X := (Δ[0] : SSet.{u}))
                (Y := nerve (OrdinaryRightCone (OrdinaryRightCone C)))
                (nerveEquiv.symm (OrdinaryRightCone.apex (OrdinaryRightCone C)))) ≫
            (SSet.uliftFunctor.{u + 1, u}).map (OrdinaryRightCone.nerveIso (OrdinaryRightCone C)).hom) ≫
            (uliftJoinStdIso (nerve (OrdinaryRightCone C)) ⦋0⦌).hom
      rw [← Functor.map_comp, h0]
      dsimp only [simplicialRightConePoint]
      rw [uliftJoinStdIso_inr_hom, Iso.inv_hom_id_assoc]
    change SSet.yonedaEquiv
        (simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone C)))
            (Δ[0] : SSet.{u + 1}) ≫
          (liftedOrdinaryRightConeIso (OrdinaryRightCone C)).inv) = _
    rw [hpt, Equiv.apply_symm_apply]
  have hobj0 : (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (liftedDoubleRightConeIso C).inv)).down.obj 0 =
      (OrdinaryRightCone.incl (OrdinaryRightCone C)).obj (OrdinaryRightCone.apex C) :=
    congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) (congrArg ULift.down hsrc)
  have hobj1 : (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (Δ[0] : SSet.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (liftedDoubleRightConeIso C).inv)).down.obj 1 =
      OrdinaryRightCone.apex (OrdinaryRightCone C) :=
    congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) (congrArg ULift.down htgt)
  have hterm_eq : ∀ {a b : OrdinaryRightCone (OrdinaryRightCone C)}
      (_hb : b = OrdinaryRightCone.apex (OrdinaryRightCone C)) (u v : a ⟶ b), u = v := by
    rintro _ _ rfl u v; exact (OrdinaryRightCone.apexIsTerminal (OrdinaryRightCone C)).hom_ext u v
  exact ComposableArrows.ext₁ hobj0 hobj1 (hterm_eq hobj1 _ _)

/-- The strict double cone `OrdinaryRightCone (OrdinaryRightCone I) ⥤ C` built from a functor
`F : OrdinaryRightCone I ⥤ C`: its inner cone is `colimit.cocone (incl ⋙ F)`, its outer cone is
`F`, and its apex edge is `colimit.desc`. -/
private def doubleConeFunctor {I : Type u} [SmallCategory I] {C : Type*} [Category C]
    [HasColimitsOfShape I C] (F : OrdinaryRightCone I ⥤ C) :
    OrdinaryRightCone (OrdinaryRightCone I) ⥤ C :=
  let F_base : I ⥤ C := OrdinaryRightCone.incl I ⋙ F
  let cF : Cocone F_base :=
    { pt := F.obj (OrdinaryRightCone.apex I)
      ι :=
        { app := fun i ↦ F.map (Join.edge i (ULift.up 0))
          naturality := fun {i j} f ↦ by
            change F.map ((OrdinaryRightCone.incl I).map f) ≫
                F.map (Join.edge j (ULift.up 0)) =
              F.map (Join.edge i (ULift.up 0)) ≫ 𝟙 _
            rw [Category.comp_id, ← F.map_comp]
            exact congrArg F.map ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _) } }
  let inner : OrdinaryRightCone I ⥤ C :=
    Join.mkFunctor F_base ((Functor.const _).obj (colimit F_base))
      { app := fun p ↦ colimit.ι F_base p.1
        naturality := fun {p q} f ↦ by
          change F_base.map f.1 ≫ colimit.ι F_base q.1 = colimit.ι F_base p.1 ≫ 𝟙 _
          rw [Category.comp_id, colimit.w F_base f.1] }
  Join.mkFunctor inner ((Functor.const _).obj cF.pt)
    { app := fun p ↦
        match p with
        | (Join.left i, _) => cF.ι.app i
        | (Join.right _, _) => colimit.desc F_base cF
      naturality := fun {p q} f ↦ by
        rcases p with ⟨p, a⟩; rcases q with ⟨q, b⟩
        cases p with
        | left i =>
          cases q with
          | left j =>
            let f₁ : i ⟶ j := f.1.down
            change F_base.map f₁ ≫ cF.ι.app j = cF.ι.app i ≫ 𝟙 _
            rw [Category.comp_id, cF.w f₁]
          | right _ =>
            change colimit.ι F_base i ≫ colimit.desc F_base cF = cF.ι.app i ≫ 𝟙 _
            rw [Category.comp_id, colimit.ι_desc]
        | right _ =>
          cases q with
          | left _ => exact f.1.elim
          | right _ =>
            change 𝟙 (colimit F_base) ≫ colimit.desc F_base cF = colimit.desc F_base cF ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id] }

/-- Projective fibrancy from pointwise Kan values, matching `projectiveKanQuillenModelCategory`
directly. -/
private theorem isProjectivelyFibrant_of_kanValues {J : Type u} [SmallCategory J]
    (F : J ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) :
    letI := projectiveKanQuillenModelCategory J
    IsFibrant F := by
  let _ := projectiveKanQuillenModelCategory J
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  intro V
  let e := (evaluation J SSet.{u}).obj V
  have hT : IsTerminal ((⊤_ (J ⥤ SSet.{u})).obj V) := terminalIsTerminal.isTerminalObj e
  exact ((SSet.modelCategoryQuillen.fibration_iff ((terminal.from F).app V)).symm).trans
    (isFibrant_iff_of_isTerminal _ hT).symm |>.2 (hF V)

/-- Ordinary-to-simplicial nerve map into `projectivePresheafBifibrantNerve B` from a strict
diagram of projectively bifibrant presheaves `Q : D ⥤ (Bᵒᵖ ⥤ SSet.{u})`. -/
private def ordinaryToBifibrantNerve {X : TopCat.{u}} (B : Set (Opens X))
    {D : Type u} [SmallCategory D] (Q : D ⥤ (Bᵒᵖ ⥤ SSet.{u}))
    (hCof : ∀ d, letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant (Q.obj d))
    (hKan : ∀ d V, ((Q.obj d).obj V).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve D) ⟶ projectivePresheafBifibrantNerve B :=
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  let objBif (d : D) : SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q.obj d, (bifibrant_forgetEnrichment_iff _ (Q.obj d)).2
      ⟨hCof d, isProjectivelyFibrant_of_kanValues (Q.obj d) (hKan d)⟩⟩
  let Qbif : D ⥤ ForgetEnrichment SSet.{u}
      (SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u})) :=
    { obj := fun d ↦ ForgetEnrichment.of SSet.{u} (objBif d)
      map := fun {d₁ d₂} f ↦ bifibrantForgetHom (p := objBif d₁) (q := objBif d₂) (Q.map f)
      map_id := fun d ↦ by
        change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (Q.map (𝟙 d))) =
          ForgetEnrichment.homOf SSet.{u} (eId SSet.{u} (objBif d))
        rw [Q.map_id, eHomEquiv_id]
        rfl
      map_comp := fun {d₁ d₂ d₃} f g ↦ by
        change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (Q.map (f ≫ g))) =
          ForgetEnrichment.homOf SSet.{u} _
        rw [Q.map_comp, eHomEquiv_comp]
        rfl }
  let nerveTo : (SSet.uliftFunctor.{u + 1, u}).obj (nerve D) ⟶
      nerve (ForgetEnrichment SSet.{u}
        (SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}))) :=
    { app := fun _ ↦ ↾fun σ ↦ σ.down ⋙ Qbif
      naturality := fun _ _ _ ↦ rfl }
  nerveTo ≫ ordinaryToSimplicialNerve _

/-- Uncurried functor `Bᵒᵖ × D ⥤ SSet.{u}` from `Q : D ⥤ (Bᵒᵖ ⥤ SSet.{u})`. -/
private def uncurryPresheafDiagram {B : Type u} [Preorder B] {D : Type u} [SmallCategory D]
    (Q : D ⥤ (Bᵒᵖ ⥤ SSet.{u})) : Bᵒᵖ × D ⥤ SSet.{u} where
  obj p := (Q.obj p.2).obj p.1
  map {p q} f := (Q.obj p.2).map f.1 ≫ (Q.map f.2).app q.1
  map_id p := by
    change (Q.obj p.2).map (𝟙 p.1) ≫ (Q.map (𝟙 p.2)).app p.1 = 𝟙 _
    rw [(Q.obj p.2).map_id, Q.map_id, NatTrans.id_app, Category.id_comp]
  map_comp {p q r} f g := by
    change (Q.obj p.2).map (f.1 ≫ g.1) ≫ (Q.map (f.2 ≫ g.2)).app r.1 =
      ((Q.obj p.2).map f.1 ≫ (Q.map f.2).app q.1) ≫ (Q.obj q.2).map g.1 ≫ (Q.map g.2).app r.1
    rw [(Q.obj p.2).map_comp, Q.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
      ← (Q.map f.2).naturality_assoc g.1]

/-- **Key rectification identity**: `ordinaryToBifibrantNerve B Q ≫ strictPresheafNerveComparison B`
agrees strictly with currying `strictKanDiagramNerve (uncurryPresheafDiagram Q)`. -/
private theorem ordinaryToBifibrantNerve_comp_strictPresheafNerveComparison
    {X : TopCat.{u}} (B : Set (Opens X)) {D : Type u} [SmallCategory D]
    (Q : D ⥤ (Bᵒᵖ ⥤ SSet.{u}))
    (hCof : ∀ d, letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant (Q.obj d))
    (hKan : ∀ d V, ((Q.obj d).obj V).KanComplex) :
    ordinaryToBifibrantNerve B Q hCof hKan ≫ strictPresheafNerveComparison B =
      curry ((prodNerveIso Bᵒᵖ D).hom ≫
        strictKanDiagramNerve (uncurryPresheafDiagram Q) (fun p ↦ hKan p.2 p.1)) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  apply uncurry_injective
  rw [uncurry_natural_left, strictPresheafNerveComparison, BivariateKanData.toFunSpaces,
    uncurry_curry, uncurry_curry]
  ext ⟨n⟩ ⟨⟨c⟩, ⟨τ⟩⟩
  induction n using SimplexCategory.rec with | _ n => ?_
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ ObjectProperty.FullSubcategory.ext rfl) fun i j ↦ ?_
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  ext d : 2
  ext p
  have hij : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (p.obj 0)
  have hRHS := congrFun (congrArg (fun φ : (i ⟶[SSet.{u}] j) ⟶ _ ↦ (φ.app d : _ → _))
    (ordinaryChainSimplex_map
      ((c.prod' τ) ⋙ strictKanDiagram (uncurryPresheafDiagram Q) (fun p ↦ hKan p.2 p.1)) i j hij)) p
  let objBif (x : D) : SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q.obj x, (bifibrant_forgetEnrichment_iff _ (Q.obj x)).2
      ⟨hCof x, isProjectivelyFibrant_of_kanValues (Q.obj x) (hKan x)⟩⟩
  let Qbif : D ⥤ ForgetEnrichment SSet.{u}
      (SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u})) :=
    { obj := fun x ↦ ForgetEnrichment.of SSet.{u} (objBif x)
      map := fun {x y} f ↦ bifibrantForgetHom (p := objBif x) (q := objBif y) (Q.map f)
      map_id := fun x ↦ by
        change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (Q.map (𝟙 x))) =
          ForgetEnrichment.homOf SSet.{u} (eId SSet.{u} (objBif x))
        rw [Q.map_id, eHomEquiv_id]
        rfl
      map_comp := fun {x y z} f g ↦ by
        change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (Q.map (f ≫ g))) =
          ForgetEnrichment.homOf SSet.{u} _
        rw [Q.map_comp, eHomEquiv_comp]
        rfl }
  have hLHS_s := congrFun (congrArg (fun φ : (i ⟶[SSet.{u}] j) ⟶ _ ↦ (φ.app d : _ → _))
    (ordinaryChainSimplex_map (τ ⋙ Qbif) i j hij)) p
  change (((projectivePresheafBivariateData B).mapA (c.obj i.as.down) ≫
      eHomWhiskerLeft SSet.{u} _ ((projectivePresheafBivariateData B).mapC _
        (c.map (homOfLE hij)))).app d)
      (((ordinaryChainSimplex (τ ⋙ Qbif)).map i j).app d p) =
    (((ordinaryChainSimplex ((c.prod' τ) ⋙
      strictKanDiagram (uncurryPresheafDiagram Q) (fun p ↦ hKan p.2 p.1))).map i j).app d) p
  rw [hLHS_s, hRHS]
  let fQ : Q.obj (τ.obj i.as.down) ⟶ Q.obj (τ.obj j.as.down) := Q.map (τ.map (homOfLE hij))
  let gB : c.obj i.as.down ⟶ c.obj j.as.down := c.map (homOfLE hij)
  let fQd : (Q.obj (τ.obj i.as.down)).obj (c.obj i.as.down) ⊗ stdSimplex.obj d.unop ⟶
      (Q.obj (τ.obj j.as.down)).obj (c.obj i.as.down) :=
    ((eHomEquiv SSet.{u} fQ).app d PUnit.unit).app (c.obj i.as.down)
  change ((eHomWhiskerLeft SSet.{u} _ (ObjectProperty.homMk ((Q.obj (τ.obj j.as.down)).map gB) :
      ((projectivePresheafBivariateData B).obj (objBif (τ.obj j.as.down)) (c.obj i.as.down)) ⟶
      ((projectivePresheafBivariateData B).obj (objBif (τ.obj j.as.down)) (c.obj j.as.down)))).app d)
      (ihomSimplex fQd) =
    (eHomEquiv SSet.{u} (ObjectProperty.homMk
      ((Q.obj (τ.obj i.as.down)).map gB ≫ fQ.app (c.obj j.as.down)) :
      ((projectivePresheafBivariateData B).obj (objBif (τ.obj i.as.down)) (c.obj i.as.down)) ⟶
      ((projectivePresheafBivariateData B).obj (objBif (τ.obj j.as.down)) (c.obj j.as.down)))).app d
      PUnit.unit
  apply (ihomSimplex_eq_iff _ _).2
  rw [uncurry_yoneda_eHomWhiskerLeft_kan]
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (ihomSimplex (CartesianMonoidalCategory.fst _ _ ≫ fQ.app (c.obj i.as.down)))) ≫
      (Q.obj (τ.obj j.as.down)).map gB =
    CartesianMonoidalCategory.fst _ _ ≫ (Q.obj (τ.obj i.as.down)).map gB ≫ fQ.app (c.obj j.as.down)
  rw [uncurry_yoneda_ihomSimplex, Category.assoc, fQ.naturality gB]

/-- Naturality of `ordinaryToBifibrantNerve` with respect to precomposition by a functor `G : E ⥤ D`. -/
private theorem ordinaryToBifibrantNerve_precomp {X : TopCat.{u}} (B : Set (Opens X))
    {E D : Type u} [SmallCategory E] [SmallCategory D] (G : E ⥤ D)
    (Q : D ⥤ (Bᵒᵖ ⥤ SSet.{u}))
    (hCof : ∀ d, letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant (Q.obj d))
    (hKan : ∀ d V, ((Q.obj d).obj V).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ≫ ordinaryToBifibrantNerve B Q hCof hKan =
      ordinaryToBifibrantNerve B (G ⋙ Q) (fun e ↦ hCof (G.obj e)) (fun e V ↦ hKan (G.obj e) V) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  ext ⟨n⟩ ⟨σ⟩
  induction n using SimplexCategory.rec with | _ n => ?_
  change ordinaryChainSimplex ((σ ⋙ G) ⋙ _) = ordinaryChainSimplex (σ ⋙ _)
  exact congrArg (ordinaryChainSimplex (C := ForgetEnrichment SSet.{u}
    (SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}))))
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)

private theorem evalAtVertex_pre_aux {A B C : SSet.{u + 1}} (i : A ⟶ B) (a : A _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex a C = evalAtVertex (i.app (op ⦋0⦌) a) C := by
  have hun : uncurry ((pre i).app C) = (i ▷ (ihom B).obj C) ≫ (ihom.ev B).app C := by
    rw [← Category.id_comp ((pre i).app C), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, hun, ← Category.id_comp (evalAtVertex (i.app (op ⦋0⦌) a) C),
    comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp]

private theorem strictKanDiagramNerve_eq_of_eq {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (hEq : F = G)
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) :
    strictKanDiagramNerve F hF = strictKanDiagramNerve G hG := by
  subst hEq; rfl

private theorem slice_uncurry_aux {A K C : SSet.{u + 1}} (q : K ⟶ (ihom A).obj C) (v : K _⦋0⦌) :
    lift (𝟙 A) (SSet.const v) ≫ uncurry q =
      (functionSpaceVertexEquiv A C).symm (q.app (op ⦋0⦌) v) := by
  have h := curry_vertex (uncurry q) v
  rw [curry_uncurry] at h
  exact h.symm

/-- Strict diagram of Kan presheaves on `B = paracompactOpens X`, landing in
`Fun(N(liftedParacompactOpens Xᵒᵖ), spaces.{u})`. -/
private def strictPresheafFamily (X : TopCat.{u}) {D : Type u} [SmallCategory D]
    (F : D ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))
    (hF : ∀ d V, ((F.obj d).obj V).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve D) ⟶
      (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} :=
  curry ((prodNerveIso (paracompactOpens X)ᵒᵖ D).hom ≫
    strictKanDiagramNerve (uncurryPresheafDiagram F) (fun p ↦ hF p.2 p.1)) ≫
    paracompactNerveReindex X

/-- Evaluating `strictPresheafFamily X F hF` at a basis open `V ∈ paracompactOpens X` recovers
`strictKanDiagramNerve` of `d ↦ (F.obj d).obj (op V)`. -/
private theorem strictPresheafFamily_evalAtVertex (X : TopCat.{u}) {D : Type u} [SmallCategory D]
    (F : D ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))
    (hF : ∀ d V, ((F.obj d).obj V).KanComplex) (V : paracompactOpens X) :
    strictPresheafFamily X F hF ≫
        evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X).symm V)) spaces.{u} =
      strictKanDiagramNerve (F ⋙ (evaluation (paracompactOpens X)ᵒᵖ SSet.{u}).obj (op V))
        (fun d ↦ hF d (op V)) := by
  dsimp only [strictPresheafFamily, paracompactNerveReindex]
  rw [Category.assoc, evalAtVertex_pre_aux, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  have h : lift (SSet.const ((nerveOpLiftIso (liftedParacompactOpensIso X)).hom.app (op ⦋0⦌)
        (posetOpVertex ((liftedParacompactOpensIso X).symm V))))
        (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve D))) ≫
      (prodNerveIso (paracompactOpens X)ᵒᵖ D).hom =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (Prod.sectR (op V) D)) := by
    ext n ⟨σ⟩
    refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ ↦ ?_) fun _ _ _ ↦ ?_)
    · exact Prod.ext (congrArg op ((liftedParacompactOpensIso X).apply_symm_apply V)) rfl
    · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) rfl
  rw [h, strictKanDiagramNerve_restrict]
  have hFun : Prod.sectR (op V) D ⋙ uncurryPresheafDiagram F =
      F ⋙ (evaluation (paracompactOpens X)ᵒᵖ SSet.{u}).obj (op V) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {a b} f ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change (F.obj a).map (𝟙 (op V)) ≫ (F.map f).app (op V) = (F.map f).app (op V)
      rw [(F.obj a).map_id, Category.id_comp]
  exact strictKanDiagramNerve_eq_of_eq hFun _ _

/-- Vertex of `strictPresheafFamily X F hF` at `d : D` is `strictPresheafDiagram` of `F.obj d`. -/
private theorem strictPresheafFamily_vertex (X : TopCat.{u}) {D : Type u} [SmallCategory D]
    (F : D ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))
    (hF : ∀ d V, ((F.obj d).obj V).KanComplex) (d : D) :
    (functionSpaceVertexEquiv _ spaces.{u}).symm
        ((strictPresheafFamily X F hF).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm d))) =
      strictPresheafDiagram (liftedParacompactOpensIso X) (F.obj d) (hF d) := by
  dsimp only [strictPresheafFamily, paracompactNerveReindex]
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    show (curry ((prodNerveIso (paracompactOpens X)ᵒᵖ D).hom ≫
      strictKanDiagramNerve (uncurryPresheafDiagram F) (fun p ↦ hF p.2 p.1))).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm d)) =
      functionSpaceVertexEquiv _ spaces.{u}
        (strictKanDiagramNerve (F.obj d) (hF d)) by
      apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
      rw [Equiv.symm_apply_apply, curry_vertex, ← Category.assoc]
      have h : lift (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (paracompactOpens X)ᵒᵖ)))
            (SSet.const (ULift.up (nerveEquiv.symm d))) ≫
          (prodNerveIso (paracompactOpens X)ᵒᵖ D).hom =
          (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (Prod.sectL (paracompactOpens X)ᵒᵖ d)) := by
        ext n ⟨σ⟩
        exact congrArg ULift.up (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact CategoryTheory.Prod.hom_ext rfl rfl)
      rw [h, strictKanDiagramNerve_restrict]
      have hFun : Prod.sectL (paracompactOpens X)ᵒᵖ d ⋙ uncurryPresheafDiagram F = F.obj d :=
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {V W} g ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          change (F.obj d).map g ≫ (F.map (𝟙 d)).app W = (F.obj d).map g
          rw [F.map_id, NatTrans.id_app, Category.comp_id]
      exact strictKanDiagramNerve_eq_of_eq hFun _ _,
    functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  rfl

/-- Naturality of `strictPresheafFamily` under precomposition by `G : E ⥤ D`. -/
private theorem strictPresheafFamily_precomp (X : TopCat.{u}) {E D : Type u}
    [SmallCategory E] [SmallCategory D] (G : E ⥤ D)
    (F : D ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))
    (hF : ∀ d V, ((F.obj d).obj V).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ≫ strictPresheafFamily X F hF =
      strictPresheafFamily X (G ⋙ F) (fun e V ↦ hF (G.obj e) V) := by
  dsimp only [strictPresheafFamily]
  rw [← Category.assoc]
  congr 1

/-- Pointwise weak equivalence `w : F ⟶ G` of Kan diagrams on an arbitrary small category `C`
induces `AreHomotopic (strictKanDiagramNerve F hF) (strictKanDiagramNerve G hG)`. -/
private theorem areHomotopic_strictKanDiagramNerve_of_weakEquiv_cat {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex)
    (w : F ⟶ G) (hw : ∀ c, simplicialGeometricWeakEquivalences (w.app c)) :
    AreHomotopic (strictKanDiagramNerve F hF) (strictKanDiagramNerve G hG) := by
  let K : C × ULift.{u} (Fin 2) ⥤ SSet.{u} :=
    { obj := fun p ↦ if p.2.down = 0 then F.obj p.1 else G.obj p.1
      map := fun {p q} f ↦
        match hp : p.2.down, hq : q.2.down with
        | 0, 0 => F.map f.1
        | 0, 1 => F.map f.1 ≫ w.app q.1
        | 1, 0 =>
            absurd (show (1 : Fin 2) ≤ 0 from by
              have hle : p.2 ≤ q.2 := leOfHom f.2
              change p.2.down ≤ q.2.down at hle
              rwa [hp, hq] at hle) (by decide)
        | 1, 1 => G.map f.1
      map_id := fun p ↦ by
        rcases p with ⟨c, ⟨i⟩⟩
        fin_cases i
        · exact F.map_id c
        · exact G.map_id c
      map_comp := fun {p q r} f g ↦ by
        rcases p with ⟨a, ⟨i⟩⟩; rcases q with ⟨b, ⟨j⟩⟩; rcases r with ⟨c, ⟨k⟩⟩
        have hij : i ≤ j := ULift.up_le.1 (leOfHom f.2)
        have hjk : j ≤ k := ULift.up_le.1 (leOfHom g.2)
        fin_cases i <;> fin_cases j <;> fin_cases k
        all_goals try exact absurd hij (by decide)
        all_goals try exact absurd hjk (by decide)
        · exact F.map_comp f.1 g.1
        · change F.map (f.1 ≫ g.1) ≫ w.app c = F.map f.1 ≫ F.map g.1 ≫ w.app c
          rw [F.map_comp, Category.assoc]
        · change F.map (f.1 ≫ g.1) ≫ w.app c = (F.map f.1 ≫ w.app b) ≫ G.map g.1
          rw [F.map_comp, Category.assoc, w.naturality g.1, Category.assoc]
        · exact G.map_comp f.1 g.1 }
  have hK : ∀ p, (K.obj p).KanComplex := fun ⟨c, ⟨i⟩⟩ ↦ by
    fin_cases i
    · exact hF c
    · exact hG c
  let H := strictKanArrowDiagram K hK
  have h0 : SSet.ι₀ ≫ H = strictKanDiagramNerve F hF := by
    rw [ι₀_strictKanArrowDiagram]
    exact strictKanDiagramNerve_eq_of_eq (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]) _ hF
  have h1 : SSet.ι₁ ≫ H = strictKanDiagramNerve G hG := by
    rw [ι₁_strictKanArrowDiagram]
    exact strictKanDiagramNerve_eq_of_eq (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]) _ hG
  have hEq : ∀ t : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) _⦋0⦌,
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' (SSet.yonedaEquiv
          (lift (SSet.const t) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H)))) := by
    intro t
    obtain ⟨c⟩ := t
    obtain ⟨c₀, rfl⟩ := nerveEquiv.symm.surjective (c : ComposableArrows C 0)
    have hAt := lift_vertex_strictKanArrowDiagram K hK c₀
    let : (F.obj c₀).KanComplex := hF c₀
    let : (G.obj c₀).KanComplex := hG c₀
    have hInv : HasSimplicialHomotopyInverse (w.app c₀) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan (w.app c₀)).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (w.app c₀)).1
          (hw c₀))
    have hEdge : SSet.yonedaEquiv (lift (SSet.const (ULift.up (nerveEquiv.symm c₀)))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H) =
        (spacesEdgeOfHom (X := ⟨F.obj c₀, hF c₀⟩) (Y := ⟨G.obj c₀, hG c₀⟩)
          (ObjectProperty.homMk (w.app c₀))).edge := by
      have h1' : (SSet.yonedaEquiv (lift (SSet.const (ULift.up (nerveEquiv.symm c₀)))
            (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H)) =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm
            (spacesEdgeOfHom (X := ⟨F.obj c₀, hF c₀⟩) (Y := ⟨G.obj c₀, hG c₀⟩)
              (ObjectProperty.homMk (w.app c₀))).edge) := by
        congr 1
        refine hAt.trans ?_
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        congr 1
        apply congrArg (spacesEdgeOfHom (X := ⟨F.obj c₀, hF c₀⟩) (Y := ⟨G.obj c₀, hG c₀⟩))
        apply ObjectProperty.hom_ext
        change F.map (𝟙 c₀) ≫ w.app c₀ = w.app c₀
        rw [F.map_id, Category.id_comp]
      exact h1'.trans (Equiv.apply_symm_apply _ _)
    exact isIso_homMk_of_edge_eq _ _ hEdge.symm (isIso_homMk_spacesEdgeOfHom _ hInv)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (by
      have hc := functionSpaceIsoClass_eq_of_cylinder H fun t ↦
        (isIso_homMk_iff_nonempty_invStruct _).1 (hEq t)
      rwa [h0, h1] at hc)

/-- Uncurrying preserves `AreHomotopic` into `Fun(A, spaces)`. -/
private theorem areHomotopic_curry_of_uncurry {A K : SSet.{u + 1}}
    {f g : K ⟶ (ihom A).obj spaces.{u}} (h : AreHomotopic (uncurry f) (uncurry g)) :
    AreHomotopic f g := by
  let : ((ihom A).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory A spaces.{u}
  rw [areHomotopic_iff_areLeftHomotopic]
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let H' : K ⊗ SSet.coherentIso.{u + 1} ⟶ (ihom A).obj spaces.{u} :=
    curry ((α_ A K SSet.coherentIso.{u + 1}).inv ≫ H)
  refine ⟨coherentIsoCylinder K, H', ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left]
    dsimp only [H']
    rw [uncurry_curry]
    have hcomp : (A ◁ (coherentIsoCylinder K).i₀) ≫ (α_ A K SSet.coherentIso.{u + 1}).inv =
        lift (𝟙 (A ⊗ K)) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentIsoCylinder, contractibleKanCylinder]
      · simp [coherentIsoCylinder, contractibleKanCylinder, SSet.comp_const]
    rw [← Category.assoc, hcomp, h₀]
  · apply uncurry_injective
    rw [uncurry_natural_left]
    dsimp only [H']
    rw [uncurry_curry]
    have hcomp : (A ◁ (coherentIsoCylinder K).i₁) ≫ (α_ A K SSet.coherentIso.{u + 1}).inv =
        lift (𝟙 (A ⊗ K)) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentIsoCylinder, contractibleKanCylinder]
      · simp [coherentIsoCylinder, contractibleKanCylinder, SSet.comp_const]
    rw [← Category.assoc, hcomp, h₁]

/-- Helper identifying a functor `Q : OrdinaryRightCone I ⥤ SSet.{u}` with the right-cone
extension of its associated cocone on `I`. -/
private theorem functor_eq_coconeExtendToRightCone {I : Type u} [SmallCategory I]
    (G : OrdinaryRightCone I ⥤ SSet.{u}) :
    let cG : Cocone (OrdinaryRightCone.incl I ⋙ G) :=
      { pt := G.obj (OrdinaryRightCone.apex I)
        ι :=
          { app := fun i ↦ G.map (Join.edge i (ULift.up 0))
            naturality := fun {i j} f ↦ by
              change G.map ((OrdinaryRightCone.incl I).map f) ≫ G.map (Join.edge j (ULift.up 0)) =
                G.map (Join.edge i (ULift.up 0)) ≫ 𝟙 _
              rw [Category.comp_id, ← G.map_comp]
              exact congrArg G.map ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _) } }
    G = coconeExtendToRightCone cG := by
  intro cG
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) fun {a b} f ↦ ?_
  · cases a with
    | left i => rfl
    | right u => cases u with | up u => fin_cases u; rfl
  · cases a with
    | left i =>
      cases b with
      | left j => simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      | right u =>
        cases u with | up u =>
        fin_cases u
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg G.map ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _)
    | right u =>
      cases b with
      | left _ => exact f.elim
      | right v =>
        cases u with | up u =>
        cases v with | up v =>
        fin_cases u; fin_cases v
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hf : f = 𝟙 _ := (OrdinaryRightCone.apexIsTerminal I).hom_ext _ _
        rw [hf, G.map_id]; rfl

/-- Steps 3–4 of the geometric filtered-colimit proof: given a projectively cofibrant, Kan-valued
basis-sheaf cone `Q : OrdinaryRightCone I ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet)` whose cocone
comparison `colimit Q_base ⟶ Q_∞` is a localized weak equivalence, the global-sections cocone on
`Q(-)(⊤)` is a colimit diagram in `spaces`. -/
private theorem isColimitDiagram_top_of_localized_cocone_weq
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {I : Type u} [SmallCategory I] [CategoryTheory.IsFiltered I]
    (Q : OrdinaryRightCone I ⥤ ((paracompactOpens (TopCat.of X))ᵒᵖ ⥤ SSet.{u}))
    (hQ_cof : ∀ a, letI := projectiveKanQuillenModelCategory (paracompactOpens (TopCat.of X))ᵒᵖ;
      IsCofibrant (Q.obj a))
    (hQ_kan : ∀ a V, ((Q.obj a).obj V).KanComplex)
    (hQ_sheaf : ∀ a, IsStrictBasisSheaf (TopCat.of X) (Q.obj a))
    (hdQ_loc :
      let Q_base : I ⥤ ((paracompactOpens (TopCat.of X))ᵒᵖ ⥤ SSet.{u}) :=
        OrdinaryRightCone.incl I ⋙ Q
      let cQ : Cocone Q_base :=
        { pt := Q.obj (OrdinaryRightCone.apex I)
          ι :=
            { app := fun i ↦ Q.map (Join.edge i (ULift.up 0))
              naturality := fun {i j} f ↦ by
                change Q.map ((OrdinaryRightCone.incl I).map f) ≫
                    Q.map (Join.edge j (ULift.up 0)) =
                  Q.map (Join.edge i (ULift.up 0)) ≫ 𝟙 _
                rw [Category.comp_id, ← Q.map_comp]
                exact congrArg Q.map ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _) } }
      modelWeakEquivalences (sheafLocalizedProjectiveModelCategory (TopCat.of X))
        (colimit.desc Q_base cQ)) :
    let X_top : TopCat.{u} := TopCat.of X
    let topB : paracompactOpens X_top := ⟨⊤, univ_mem_paracompactOpenBasis⟩
    IsColimitDiagram ((liftedOrdinaryRightConeIso I).inv ≫
      strictPresheafFamily X_top Q hQ_kan ≫
        evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X_top).symm topB)) spaces.{u}) := by
  let X_top : TopCat.{u} := TopCat.of X
  let B := paracompactOpens X_top
  let _ : ParacompactSpace X_top := inferInstance
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let topB : B := ⟨⊤, univ_mem_paracompactOpenBasis⟩
  have h2of3 : MorphismProperty.HasTwoOutOfThreeProperty simplicialGeometricWeakEquivalences.{u} := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let Q_base : I ⥤ (Bᵒᵖ ⥤ SSet.{u}) := OrdinaryRightCone.incl I ⋙ Q
  let cQ : Cocone Q_base :=
    { pt := Q.obj (OrdinaryRightCone.apex I)
      ι :=
        { app := fun i ↦ Q.map (Join.edge i (ULift.up 0))
          naturality := fun {i j} f ↦ by
            change Q.map ((OrdinaryRightCone.incl I).map f) ≫ Q.map (Join.edge j (ULift.up 0)) =
              Q.map (Join.edge i (ULift.up 0)) ≫ 𝟙 _
            rw [Category.comp_id, ← Q.map_comp]
            exact congrArg Q.map ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _) } }
  let dQ : colimit Q_base ⟶ Q.obj (OrdinaryRightCone.apex I) := colimit.desc Q_base cQ
  -- Step 3: `P := presheafDiagBar Q_base` is projectively cofibrant, and `presheafDiagBarAug Q_base ≫ dQ`
  -- is a localized weak equivalence between cofibrant objects.
  have hAug_loc : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X_top)
      (presheafDiagBarAug Q_base) := by
    apply projective_weakEquivalences_le_sheafLocalizedProjective_weakEquivalences X_top
    change weakEquivalences (Bᵒᵖ ⥤ SSet.{u}) (presheafDiagBarAug Q_base)
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact weakEquivalence_presheafDiagBarAug Q_base
  have hP_cof_proj : IsCofibrant (presheafDiagBar Q_base) :=
    isCofibrant_presheafDiagBar Q_base (fun i ↦ hQ_cof (Join.left i))
  have hReal_weq : (letI := spacesOverBaseModelCategory X_top B;
      WeakEquivalence ((relativeRealizationFunctor X_top B).map
        (presheafDiagBarAug Q_base ≫ dQ))) := by
    let _ := sheafLocalizedProjectiveModelCategory X_top
    let _ := spacesOverBaseModelCategory X_top B
    have hP_cof_loc : IsCofibrant (presheafDiagBar Q_base) := by
      rw [isCofibrant_iff, cofibration_iff]
      change modelCofibrations (sheafLocalizedProjectiveModelCategory X_top) _
      rw [sheafLocalizedProjectiveModelCategory_cofibrations]
      exact (letI := projectiveKanQuillenModelCategory Bᵒᵖ; (cofibration_iff _).1
        ((isCofibrant_iff _).1 hP_cof_proj))
    have hQinf_cof_loc : IsCofibrant (Q.obj (OrdinaryRightCone.apex I)) := by
      rw [isCofibrant_iff, cofibration_iff]
      change modelCofibrations (sheafLocalizedProjectiveModelCategory X_top) _
      rw [sheafLocalizedProjectiveModelCategory_cofibrations]
      exact (letI := projectiveKanQuillenModelCategory Bᵒᵖ; (cofibration_iff _).1
        ((isCofibrant_iff _).1 (hQ_cof (OrdinaryRightCone.apex I))))
    have : WeakEquivalence (presheafDiagBarAug Q_base ≫ dQ) :=
      (weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _ hAug_loc hdQ_loc)
    exact (relativeRealization_isQuillenAdjunction_localized X_top).map_cofibrant_weakEquivalence
      (presheafDiagBarAug Q_base ≫ dQ)
  -- Step 4: Bar cancellation + 7.1.4.2 units → `colimit.desc` on `Q_base(-)(⊤)` is a weak equivalence.
  let Y : I ⥤ Over X_top := Q_base ⋙ relativeRealizationFunctor X_top B
  let cY : Cocone Y := (relativeRealizationFunctor X_top B).mapCocone cQ
  have hCollapse_weq : simplicialGeometricWeakEquivalences
      (relativeSingularPostcomp (thinBarCollapse cY) ⊤) := by
    have hReal_top : simplicialGeometricWeakEquivalences
        (relativeSingularPostcomp ((relativeRealizationFunctor X_top B).map
          (presheafDiagBarAug Q_base ≫ dQ)) ⊤) := by
      have hw := (spacesOverBaseModelCategory_weakEquivalences X_top B).symm ▸
        (letI := spacesOverBaseModelCategory X_top B; (weakEquivalence_iff _).1 hReal_weq)
      exact hw topB
    have hRSP_comp : ∀ {A B' C' : Over X_top} (f : A ⟶ B') (g : B' ⟶ C'),
        relativeSingularPostcomp (f ≫ g) ⊤ =
          relativeSingularPostcomp f ⊤ ≫ relativeSingularPostcomp g ⊤ := fun _ _ ↦ rfl
    have hFac : relativeSingularPostcomp (relativeRealizationPresheafDiagBarHom Q_base) ⊤ ≫
        relativeSingularPostcomp (thinBarCollapse cY) ⊤ =
        relativeSingularPostcomp ((relativeRealizationFunctor X_top B).map
          (presheafDiagBarAug Q_base ≫ dQ)) ⊤ := by
      rw [← hRSP_comp, relativeRealizationPresheafDiagBarHom_comp_collapse]
    have hIso_top : IsIso (relativeSingularPostcomp (relativeRealizationPresheafDiagBarHom Q_base) ⊤) :=
      ⟨⟨relativeSingularPostcomp (relativeRealizationPresheafDiagBarInv Q_base) ⊤, by
          rw [← hRSP_comp,
            show relativeRealizationPresheafDiagBarHom Q_base ≫
              relativeRealizationPresheafDiagBarInv Q_base = 𝟙 _ from
              (relativeRealizationPresheafDiagBarIso Q_base).hom_inv_id]; rfl, by
          rw [← hRSP_comp,
            show relativeRealizationPresheafDiagBarInv Q_base ≫
              relativeRealizationPresheafDiagBarHom Q_base = 𝟙 _ from
              (relativeRealizationPresheafDiagBarIso Q_base).inv_hom_id]; rfl⟩⟩
    exact simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) (hFac.symm ▸ hReal_top)
  have hDescY_weq : simplicialGeometricWeakEquivalences
      (colimit.desc (relativeSectionDiagram Y) (relativeSectionCocone cY)) := by
    have hLHS : simplicialGeometricWeakEquivalences
        (barComparison Y ≫ relativeSingularPostcomp (thinBarCollapse cY) ⊤) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_barComparison Y) hCollapse_weq
    rw [barComparison_comp_collapse cY] at hLHS
    exact simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences_diagBarAug (relativeSectionDiagram Y)) hLHS
  let Q_top : I ⥤ SSet.{u} := Q_base ⋙ (evaluation Bᵒᵖ SSet.{u}).obj (op topB)
  let cQ_top : Cocone Q_top := ((evaluation Bᵒᵖ SSet.{u}).obj (op topB)).mapCocone cQ
  let unitBase : Q_top ⟶ relativeSectionDiagram Y :=
    { app := fun i ↦ ((relativeRealizationAdjunction X_top B).unit.app (Q_base.obj i)).app (op topB)
      naturality := fun {i j} f ↦
        NatTrans.congr_app ((relativeRealizationAdjunction X_top B).unit.naturality (Q_base.map f))
          (op topB) }
  have hUnitWeq : ∀ a : OrdinaryRightCone I,
      simplicialGeometricWeakEquivalences
        (((relativeRealizationAdjunction X_top B).unit.app (Q.obj a)).app (op topB)) := fun a ↦
    ParacompactSheafificationLocality.relativeSheafUnitWeakEquivalence_of_topCat X_top
      (Q.obj a) (hQ_cof a)
      (isProjectivelyFibrant_of_kanValues (Q.obj a) (hQ_kan a)) (hQ_sheaf a) (op topB)
  have hDescQ_sq : colimit.desc Q_top cQ_top ≫
      ((relativeRealizationAdjunction X_top B).unit.app (Q.obj (OrdinaryRightCone.apex I))).app
        (op topB) =
      colimMap unitBase ≫ colimit.desc (relativeSectionDiagram Y) (relativeSectionCocone cY) := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_desc_assoc, ι_colimMap_assoc, colimit.ι_desc]
    exact NatTrans.congr_app
      ((relativeRealizationAdjunction X_top B).unit.naturality (cQ.ι.app i)) (op topB)
  have hDescQ_weq : simplicialGeometricWeakEquivalences (colimit.desc Q_top cQ_top) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ _ (hUnitWeq (OrdinaryRightCone.apex I))
      (hDescQ_sq.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_colimMap_of_isFiltered unitBase fun i ↦
          hUnitWeq (Join.left i))
        hDescY_weq)
  have hColimQ_top : IsColimitDiagram
      (strictKanCoconeNerve cQ_top (fun i ↦ hQ_kan (Join.left i) (op topB))
        (hQ_kan (OrdinaryRightCone.apex I) (op topB))) :=
    (isColimitDiagram_strictKanCoconeNerve_iff_geometric cQ_top _ _).2 hDescQ_weq
  have hTop_eq : (liftedOrdinaryRightConeIso I).inv ≫
      strictPresheafFamily X_top Q hQ_kan ≫
        evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X_top).symm topB)) spaces.{u} =
      strictKanCoconeNerve cQ_top (fun i ↦ hQ_kan (Join.left i) (op topB))
        (hQ_kan (OrdinaryRightCone.apex I) (op topB)) := by
    rw [strictPresheafFamily_evalAtVertex]
    dsimp only [strictKanCoconeNerve]
    congr 1
    exact strictKanDiagramNerve_eq_of_eq
      (functor_eq_coconeExtendToRightCone (Q ⋙ (evaluation Bᵒᵖ SSet.{u}).obj (op topB))) _ _
  dsimp only
  rwa [hTop_eq]

/-- **HTT Remark 7.3.4.13 (first sentence — ordinary filtered core)**: for any compact Hausdorff
space `X : Type u`, any small ordinary filtered category `I : Type u`, and any colimit diagram
`c : L(N(I))▹ ⟶ Shv(ULift X)`, the global sections diagram `c ≫ Γ` is a colimit diagram in
`spaces.{u}`.

The proof follows the 4-step geometric route via `|-|_X ⊣ Sing_X` on `paracompactOpens X`,
HTT Lemma 7.1.4.2, HTT Remark 7.1.4.5, and `CompactRelativeBarSections.barComparison`, without
using `K`-sheaves or `Chapter7/CompactGlobalSections.lean`. -/
theorem isColimitDiagram_sheafGlobalSections_of_ordinaryFiltered
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {I : Type u} [SmallCategory I] [CategoryTheory.IsFiltered I]
    (c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) := by
  let X_top : TopCat.{u} := TopCat.of X
  let B := paracompactOpens X_top
  let _ : ParacompactSpace X_top := inferInstance
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := spacesOverBaseEnrichedOrdinaryCategory X_top
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  let _ : ((ihom (nerve (liftedParacompactOpens X_top)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let R : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (ihom (nerve (liftedParacompactOpens X_top)ᵒᵖ)).obj spaces.{u} :=
    paracompactSheafBasisRestriction X_top ≫ (paracompactBasisSheaves X_top).ι
  have hR_ff : SimplicialMap.IsFullyFaithful R :=
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences_paracompactSheafBasisRestriction X_top)).comp
      (isFullyFaithful_fullSubcategory_ι _)
  let topB : B := ⟨⊤, univ_mem_paracompactOpenBasis⟩
  have hR_top : R ≫ evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X_top).symm topB))
      spaces.{u} = sheafGlobalSections (ULift.{u + 1} X) spaces.{u} := by
    dsimp only [R, paracompactSheafBasisRestriction, sheafBasisRestriction,
      paracompactBasisSheaves, basisSheaves, sheafGlobalSections, sheafEvaluation]
    rw [Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc, evalAtVertex_pre_aux]
    exact congrArg ((sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ evalAtVertex · spaces.{u})
      (ComposableArrows.ext₀ rfl)
  -- Step 1: Restrict `c` to `B` and rectify on `Bᵒᵖ × OrdinaryRightCone I`.
  let eB := nerveOpLiftIso (liftedParacompactOpensIso X_top)
  let cB : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone I)) ⟶
      (ihom (nerve (liftedParacompactOpens X_top)ᵒᵖ)).obj spaces.{u} :=
    (liftedOrdinaryRightConeIso I).hom ≫ c ≫ R
  let cB_unc : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Bᵒᵖ × OrdinaryRightCone I)) ⟶
      spaces.{u} :=
    (prodNerveIso Bᵒᵖ (OrdinaryRightCone I)).inv ≫ (eB.inv ▷ _) ≫ uncurry cB
  obtain ⟨H, hH, hH_hom⟩ := exists_strictKanDiagramNerve_areHomotopic cB_unc
  let F : OrdinaryRightCone I ⥤ (Bᵒᵖ ⥤ SSet.{u}) :=
    { obj := fun a ↦ Prod.sectL Bᵒᵖ a ⋙ H
      map := fun {a b} f ↦
        { app := fun V ↦ H.map (X := (V, a)) (Y := (V, b)) (𝟙 V, f)
          naturality := fun {V W} g ↦ by
            change H.map (X := (V, a)) (Y := (W, a)) (g, 𝟙 a) ≫
                H.map (X := (W, a)) (Y := (W, b)) (𝟙 W, f) =
              H.map (X := (V, a)) (Y := (V, b)) (𝟙 V, f) ≫
                H.map (X := (V, b)) (Y := (W, b)) (g, 𝟙 b)
            rw [← H.map_comp, ← H.map_comp]
            exact congrArg H.map (CategoryTheory.Prod.hom_ext
              ((Category.comp_id g).trans (Category.id_comp g).symm)
              ((Category.id_comp f).trans (Category.comp_id f).symm)) }
      map_id := fun a ↦ by apply NatTrans.ext; funext V; exact H.map_id (V, a)
      map_comp := fun {a b d} f g ↦ by
        apply NatTrans.ext; funext V
        change H.map (X := (V, a)) (Y := (V, d)) (𝟙 V, f ≫ g) =
          H.map (X := (V, a)) (Y := (V, b)) (𝟙 V, f) ≫
            H.map (X := (V, b)) (Y := (V, d)) (𝟙 V, g)
        rw [← H.map_comp]
        exact congrArg H.map (CategoryTheory.Prod.hom_ext (Category.id_comp _).symm rfl) }
  have hF_kan : ∀ a V, ((F.obj a).obj V).KanComplex := fun a V ↦ hH (V, a)
  have hF_unc_eq : uncurryPresheafDiagram F = H := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {p q} f ↦ ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change H.map (X := (p.1, p.2)) (Y := (q.1, p.2)) (f.1, 𝟙 p.2) ≫
        H.map (X := (q.1, p.2)) (Y := (q.1, q.2)) (𝟙 q.1, f.2) = H.map f
    rw [← H.map_comp]
    exact congrArg H.map (CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _))
  have hF_hom_unc : AreHomotopic (uncurry cB) (uncurry (strictPresheafFamily X_top F hF_kan)) := by
    have h1 : uncurry cB = (eB.hom ▷ _) ≫ (prodNerveIso Bᵒᵖ (OrdinaryRightCone I)).hom ≫ cB_unc := by
      dsimp only [cB_unc]
      rw [← Category.assoc (prodNerveIso _ _).hom, Iso.hom_inv_id, Category.id_comp]
      have hwhisk : (eB.hom ▷ ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone I)))) ≫
          (eB.inv ▷ ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone I)))) = 𝟙 _ := by
        rw [← MonoidalCategory.comp_whiskerRight, eB.hom_inv_id, MonoidalCategory.id_whiskerRight]
      rw [← Category.assoc, hwhisk, Category.id_comp]
    have h2 : uncurry (strictPresheafFamily X_top F hF_kan) =
        (eB.hom ▷ _) ≫ (prodNerveIso Bᵒᵖ (OrdinaryRightCone I)).hom ≫
          strictKanDiagramNerve H hH := by
      dsimp only [strictPresheafFamily, paracompactNerveReindex]
      rw [uncurry_pre_app, uncurry_curry]
      congr 2
      exact strictKanDiagramNerve_eq_of_eq hF_unc_eq _ hH
    rw [h1, h2]
    exact (hH_hom.comp_left _).comp_left _
  -- Step 2: Double cone `D_F`, functorial projective cofibrant replacement `D_Q`, and 7.1.4.5.
  let F_base : I ⥤ (Bᵒᵖ ⥤ SSet.{u}) := OrdinaryRightCone.incl I ⋙ F
  let cF : Cocone F_base :=
    { pt := F.obj (OrdinaryRightCone.apex I)
      ι :=
        { app := fun i ↦ F.map (Join.edge i (ULift.up 0))
          naturality := fun {i j} f ↦ by
            change F.map ((OrdinaryRightCone.incl I).map f) ≫ F.map (Join.edge j (ULift.up 0)) =
              F.map (Join.edge i (ULift.up 0)) ≫ 𝟙 _
            rw [Category.comp_id, ← F.map_comp]
            exact congrArg F.map ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _) } }
  let colimF : Bᵒᵖ ⥤ SSet.{u} := colimit F_base
  have hColimF_kan : ∀ V, (colimF.obj V).KanComplex := fun V ↦ by
    have hIso : (colimit (F_base ⋙ (evaluation Bᵒᵖ SSet.{u}).obj V)) ≅ colimF.obj V :=
      (preservesColimitIso ((evaluation Bᵒᵖ SSet.{u}).obj V) F_base).symm
    have hK : (colimit (F_base ⋙ (evaluation Bᵒᵖ SSet.{u}).obj V)).KanComplex :=
      kanComplex_colimit_of_filtered _ (fun i ↦ hF_kan (Join.left i) V)
    let _ := kanQuillenModelCategory.{u}
    have : IsFibrant (colimit (F_base ⋙ (evaluation Bᵒᵖ SSet.{u}).obj V)) :=
      (kanQuillen_isFibrant_iff_kanComplex _).2 hK
    have : IsFibrant (colimF.obj V) := isFibrant_of_fibration hIso.inv
    exact (kanQuillen_isFibrant_iff_kanComplex _).1 this
  let D_F : OrdinaryRightCone (OrdinaryRightCone I) ⥤ (Bᵒᵖ ⥤ SSet.{u}) := doubleConeFunctor F
  have hDF_kan : ∀ a V, ((D_F.obj a).obj V).KanComplex := fun a V ↦ by
    cases a with
    | left a =>
      cases a with
      | left i => exact hF_kan (Join.left i) V
      | right _ => exact hColimF_kan V
    | right _ => exact hF_kan (OrdinaryRightCone.apex I) V
  let D_Q : OrdinaryRightCone (OrdinaryRightCone I) ⥤ (Bᵒᵖ ⥤ SSet.{u}) :=
    D_F ⋙ projectiveCofibrantReplacement Bᵒᵖ
  have hDQ_cof : ∀ a, IsCofibrant (D_Q.obj a) :=
    fun a ↦ isCofibrant_projectiveCofibrantReplacement Bᵒᵖ (D_F.obj a)
  have hDQ_kan : ∀ a V, ((D_Q.obj a).obj V).KanComplex :=
    fun a V ↦ kanComplex_projectiveCofibrantReplacement Bᵒᵖ (D_F.obj a) (hDF_kan a) V
  let Q : OrdinaryRightCone I ⥤ (Bᵒᵖ ⥤ SSet.{u}) := F ⋙ projectiveCofibrantReplacement Bᵒᵖ
  have hQ_cof : ∀ a, IsCofibrant (Q.obj a) :=
    fun a ↦ isCofibrant_projectiveCofibrantReplacement Bᵒᵖ (F.obj a)
  have hQ_kan : ∀ a V, ((Q.obj a).obj V).KanComplex :=
    fun a V ↦ kanComplex_projectiveCofibrantReplacement Bᵒᵖ (F.obj a) (hF_kan a) V
  have hQ_hom_F_unc : AreHomotopic (uncurry (strictPresheafFamily X_top Q hQ_kan))
      (uncurry (strictPresheafFamily X_top F hF_kan)) := by
    dsimp only [strictPresheafFamily, paracompactNerveReindex]
    rw [uncurry_pre_app, uncurry_pre_app, uncurry_curry, uncurry_curry]
    let wUF : uncurryPresheafDiagram Q ⟶ uncurryPresheafDiagram F :=
      { app := fun p ↦ ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj p.2)).app p.1
        naturality := fun {p q} f ↦ by
          change ((Q.obj p.2).map f.1 ≫ (Q.map f.2).app q.1) ≫
              ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj q.2)).app q.1 =
            ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj p.2)).app p.1 ≫
              (F.obj p.2).map f.1 ≫ (F.map f.2).app q.1
          have h1 : (Q.map f.2).app q.1 ≫
              ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj q.2)).app q.1 =
              ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj p.2)).app q.1 ≫
                (F.map f.2).app q.1 :=
            NatTrans.congr_app ((projectiveCofibrantReplacementTo Bᵒᵖ).naturality (F.map f.2)) q.1
          have h2 : (Q.obj p.2).map f.1 ≫
              ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj p.2)).app q.1 =
              ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj p.2)).app p.1 ≫
                (F.obj p.2).map f.1 :=
            ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj p.2)).naturality f.1
          rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc] }
    have hwUF : ∀ p, simplicialGeometricWeakEquivalences (wUF.app p) := fun p ↦
      simplicialGeometricWeakEquivalences_projectiveCofibrantReplacementTo Bᵒᵖ (F.obj p.2) p.1
    exact ((areHomotopic_strictKanDiagramNerve_of_weakEquiv_cat
      (fun p ↦ hQ_kan p.2 p.1) (fun p ↦ hF_kan p.2 p.1) wUF hwUF).comp_left _).comp_left _
  have hQ_hom_cB_unc : AreHomotopic (uncurry (strictPresheafFamily X_top Q hQ_kan)) (uncurry cB) :=
    hQ_hom_F_unc.trans hF_hom_unc.symm
  have hQ_hom_cB : AreHomotopic (strictPresheafFamily X_top Q hQ_kan) cB :=
    areHomotopic_curry_of_uncurry hQ_hom_cB_unc
  -- Every `Q.obj a` is a strict basis sheaf (`IsStrictBasisSheaf X_top (Q.obj a)`).
  have hQ_sheaf : ∀ a : OrdinaryRightCone I, IsStrictBasisSheaf X_top (Q.obj a) := by
    intro a
    rw [isStrictBasisSheaf_iff_isBasisSheaf X_top (Q.obj a) (hQ_kan a)]
    have hV : AreHomotopic
        (strictPresheafDiagram (liftedParacompactOpensIso X_top) (Q.obj a) (hQ_kan a))
        ((functionSpaceVertexEquiv _ spaces.{u}).symm
          (cB.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a)))) := by
      rw [← strictPresheafFamily_vertex X_top Q hQ_kan a,
        ← slice_uncurry_aux, ← slice_uncurry_aux]
      exact hQ_hom_cB_unc.comp_left _
    have hcB_sh : IsBasisSheaf (liftedParacompactOpens X_top)
        ((functionSpaceVertexEquiv _ spaces.{u}).symm
          (cB.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a)))) := by
      let hmem := ((liftedOrdinaryRightConeIso I).hom ≫ c ≫
        paracompactSheafBasisRestriction X_top).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a))
      have hval : hmem.val = cB.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a)) := rfl
      exact (mem_basisSheaves_vertex _).1 (by
        rw [Equiv.apply_symm_apply, ← hval]
        exact hmem.property)
    exact (isBasisSheaf_iff_of_areHomotopic X_top hV).2 hcB_sh
  -- Build the bifibrant double cone `Φ_bif` and push it along `Ψ = strictPresheafNerveComparison B ≫ paracompactNerveReindex X_top`.
  let Ψ := strictPresheafNerveComparison B ≫ paracompactNerveReindex X_top
  let Φ_bif : simplicialJoin (simplicialJoin ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))
      (Δ[0] : SSet.{u + 1})) (Δ[0] : SSet.{u + 1}) ⟶ projectivePresheafBifibrantNerve B :=
    (liftedDoubleRightConeIso I).inv ≫ ordinaryToBifibrantNerve B D_Q hDQ_cof hDQ_kan
  let Φ := Φ_bif ≫ Ψ
  have hΦ_eq : Φ = (liftedDoubleRightConeIso I).inv ≫ strictPresheafFamily X_top D_Q hDQ_kan := by
    dsimp only [Φ, Φ_bif, Ψ, strictPresheafFamily]
    rw [Category.assoc, ← Category.assoc (ordinaryToBifibrantNerve B D_Q hDQ_cof hDQ_kan),
      ordinaryToBifibrantNerve_comp_strictPresheafNerveComparison]
  -- Inner cone of `Φ` is a colimit diagram in `Fun(N(Bᵒᵖ), spaces)`.
  have h2of3 : MorphismProperty.HasTwoOutOfThreeProperty simplicialGeometricWeakEquivalences.{u} := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hΦ_inner : IsColimitDiagram (simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫ Φ) := by
    have : FunctorToTypes.Small.{u} (nerve I ⋙ CategoryTheory.uliftFunctor.{u + 1, u}) :=
      fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))
    rw [isColimitDiagram_functorSpaces_iff]
    intro v
    obtain ⟨V, rfl⟩ : ∃ V : paracompactOpens X_top,
        posetOpVertex ((liftedParacompactOpensIso X_top).symm V) = v :=
      ⟨liftedParacompactOpensIso X_top (nerveEquiv v).unop, by
        rw [OrderIso.symm_apply_apply]; exact ComposableArrows.ext₀ rfl⟩
    rw [hΦ_eq, ← Category.assoc, liftedDoubleRightConeIso_inner]
    change IsColimitDiagram
      (((liftedOrdinaryRightConeIso I).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (nerveMap (OrdinaryRightCone.incl (OrdinaryRightCone I)))) ≫
        strictPresheafFamily X_top D_Q hDQ_kan ≫
          evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X_top).symm V)) spaces.{u})
    rw [Category.assoc, ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map _),
      strictPresheafFamily_precomp, strictPresheafFamily_evalAtVertex]
    let Q_base_V : I ⥤ SSet.{u} :=
      OrdinaryRightCone.incl I ⋙ Q ⋙ (evaluation Bᵒᵖ SSet.{u}).obj (op V)
    let cInn_V : Cocone Q_base_V :=
      { pt := (D_Q.obj (Join.left (OrdinaryRightCone.apex I))).obj (op V)
        ι :=
          { app := fun i ↦ (D_Q.map ((Join.inclLeft _ _).map (Join.edge i (ULift.up 0)))).app (op V)
            naturality := fun {i j} f ↦ by
              change ((D_Q.map ((Join.inclLeft _ _).map ((OrdinaryRightCone.incl I).map f))).app (op V)) ≫
                  ((D_Q.map ((Join.inclLeft _ _).map (Join.edge j (ULift.up 0)))).app (op V)) =
                ((D_Q.map ((Join.inclLeft _ _).map (Join.edge i (ULift.up 0)))).app (op V)) ≫ 𝟙 _
              rw [Category.comp_id, ← NatTrans.comp_app, ← D_Q.map_comp, ← Functor.map_comp]
              exact congrArg (fun m ↦ (D_Q.map ((Join.inclLeft _ _).map m)).app (op V))
                ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _) } }
    have hStrictEq : (liftedOrdinaryRightConeIso I).inv ≫
        strictKanDiagramNerve
          ((OrdinaryRightCone.incl (OrdinaryRightCone I) ⋙ D_Q) ⋙
            (evaluation Bᵒᵖ SSet.{u}).obj (op V))
          (fun a ↦ hDQ_kan (Join.left a) (op V)) =
        strictKanCoconeNerve cInn_V (fun i ↦ hQ_kan (Join.left i) (op V))
          (hDQ_kan (Join.left (OrdinaryRightCone.apex I)) (op V)) := by
      dsimp only [strictKanCoconeNerve]
      congr 1
      refine strictKanDiagramNerve_eq_of_eq ?_ _ _
      refine CategoryTheory.Functor.ext (fun a ↦ by cases a <;> rfl) fun {a b} f ↦ ?_
      cases a with
      | left i =>
        cases b with
        | left j =>
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
        | right u =>
          cases u with | up u =>
          fin_cases u
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg (fun m ↦ (D_Q.map ((Join.inclLeft _ _).map m)).app (op V))
            ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _)
      | right u =>
        cases b with
        | left _ => exact f.elim
        | right v =>
          cases u with | up u => cases v with | up v =>
          fin_cases u; fin_cases v
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          have hf : f = 𝟙 _ := (OrdinaryRightCone.apexIsTerminal I).hom_ext _ _
          rw [hf]
          change (D_Q.map (𝟙 _)).app (op V) = 𝟙 _
          rw [D_Q.map_id]; rfl
    rw [hStrictEq, isColimitDiagram_strictKanCoconeNerve_iff_geometric]
    -- Show `colimit.desc Q_base_V cInn_V` is a geometric weak equivalence via `projectiveCofibrantReplacementTo`.
    let F_base_V : I ⥤ SSet.{u} := F_base ⋙ (evaluation Bᵒᵖ SSet.{u}).obj (op V)
    let pBaseV : Q_base_V ⟶ F_base_V :=
      { app := fun i ↦ ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F_base.obj i)).app (op V)
        naturality := fun {i j} f ↦
          NatTrans.congr_app ((projectiveCofibrantReplacementTo Bᵒᵖ).naturality (F_base.map f)) (op V) }
    have hComm : colimit.desc Q_base_V cInn_V ≫
        ((projectiveCofibrantReplacementTo Bᵒᵖ).app colimF).app (op V) =
        colimMap pBaseV ≫ (preservesColimitIso ((evaluation Bᵒᵖ SSet.{u}).obj (op V)) F_base).inv := by
      apply colimit.hom_ext
      intro i
      rw [colimit.ι_desc_assoc, ι_colimMap_assoc]
      have hnat := NatTrans.congr_app
        ((projectiveCofibrantReplacementTo Bᵒᵖ).naturality (colimit.ι F_base i)) (op V)
      have hiso := ι_preservesColimitIso_inv ((evaluation Bᵒᵖ SSet.{u}).obj (op V)) F_base i
      exact hnat.trans (congrArg (pBaseV.app i ≫ ·) hiso.symm)
    have hpColim : simplicialGeometricWeakEquivalences
        (((projectiveCofibrantReplacementTo Bᵒᵖ).app colimF).app (op V)) :=
      simplicialGeometricWeakEquivalences_projectiveCofibrantReplacementTo Bᵒᵖ colimF (op V)
    have hColimMap : simplicialGeometricWeakEquivalences (colimMap pBaseV) :=
      simplicialGeometricWeakEquivalences_colimMap_of_isFiltered pBaseV fun i ↦
        simplicialGeometricWeakEquivalences_projectiveCofibrantReplacementTo Bᵒᵖ (F_base.obj i) (op V)
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hpColim
      (hComm.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hColimMap
        (simplicialGeometricWeakEquivalences.of_isIso _))
  -- Outer cone of `Φ` equals `(liftedOrdinaryRightConeIso I).inv ≫ strictPresheafFamily X_top Q hQ_kan`,
  -- hence is homotopic to `c ≫ R`.
  have hΦ_outer_hom : AreHomotopic
      (simplicialJoinBifunctor.map
          (simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) (Δ[0] : SSet.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ)
      (c ≫ R) := by
    have hEqOut : simplicialJoinBifunctor.map
          (simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) (Δ[0] : SSet.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ =
        (liftedOrdinaryRightConeIso I).inv ≫ strictPresheafFamily X_top Q hQ_kan := by
      rw [hΦ_eq, ← Category.assoc, liftedDoubleRightConeIso_outer, Category.assoc,
        strictPresheafFamily_precomp]
      congr 1
      have hFun : outerRightConeIncl I ⋙ D_Q = Q := by
        have hobj : ∀ a : OrdinaryRightCone I, (outerRightConeIncl I ⋙ D_Q).obj a = Q.obj a := by
          intro a
          cases a with
          | left i => rfl
          | right u => cases u with | up u => fin_cases u; rfl
        refine CategoryTheory.Functor.ext hobj fun {a b} f ↦ ?_
        cases a with
        | left i =>
          cases b with
          | left j =>
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl
          | right u =>
            cases u with | up u =>
            fin_cases u
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            change (projectiveCofibrantReplacement Bᵒᵖ).map (F.map (Join.edge i (ULift.up 0))) =
              (projectiveCofibrantReplacement Bᵒᵖ).map (F.map f)
            exact congrArg (fun m ↦ (projectiveCofibrantReplacement Bᵒᵖ).map (F.map m))
              ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _)
        | right u =>
          cases b with
          | left _ => exact f.elim
          | right v =>
            cases u with | up u =>
            cases v with | up v =>
            fin_cases u; fin_cases v
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            have hf : f = 𝟙 _ := (OrdinaryRightCone.apexIsTerminal I).hom_ext _ _
            rw [hf]
            change (projectiveCofibrantReplacement Bᵒᵖ).map (𝟙 _) =
              (projectiveCofibrantReplacement Bᵒᵖ).map (F.map (𝟙 _))
            rw [F.map_id]
      dsimp only [strictPresheafFamily]
      congr 3
      exact strictKanDiagramNerve_eq_of_eq (congrArg uncurryPresheafDiagram hFun) _ _
    rw [hEqOut]
    have h1 := hQ_hom_cB.comp_left (liftedOrdinaryRightConeIso I).inv
    dsimp only [cB] at h1
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h1
    exact h1
  -- Apply sheafification `L ⊣ R` (`exists_basisPresheafSheafification X_top`) to conclude that
  -- `L` inverts the apex edge of `Φ`.
  obtain ⟨L, hL⟩ := exists_basisPresheafSheafification X_top
  have hInnerL : IsColimitDiagram (simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫ (Φ ≫ L)) := by
    rw [← Category.assoc]
    exact hL.isColimitDiagram_comp _ hΦ_inner
  have hOuterL : IsColimitDiagram
      (simplicialJoinBifunctor.map
        (simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) (Δ[0] : SSet.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫ (Φ ≫ L)) := by
    rw [← Category.assoc]
    have hhom1 : AreHomotopic
        ((simplicialJoinBifunctor.map
          (simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) (Δ[0] : SSet.{u + 1}) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ) ≫ L)
        ((c ≫ R) ≫ L) := hΦ_outer_hom.comp_right L
    have hhom2 : AreHomotopic ((c ≫ R) ≫ L) c := by
      rw [Category.assoc]
      have hRL := (hL.areHomotopic_counit hR_ff).comp_left c
      rwa [Category.comp_id] at hRL
    exact (isColimitDiagram_iff_of_areHomotopic (hhom1.trans hhom2)).2 hc
  have hApexEq : IsEquivalenceEdge (CechTruncation.apexEdge (Φ ≫ L)) :=
    (CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge hInnerL).1 hOuterL
  -- Identify `CechTruncation.apexEdge (Φ ≫ L)` with `L (Ψ (simplicialNerveEdge (bifibrantForgetHom dF_Q)))`.
  let dF : colimF ⟶ F.obj (OrdinaryRightCone.apex I) := colimit.desc F_base cF
  let dF_Q : (projectiveCofibrantReplacement Bᵒᵖ).obj colimF ⟶
      (projectiveCofibrantReplacement Bᵒᵖ).obj (F.obj (OrdinaryRightCone.apex I)) :=
    (projectiveCofibrantReplacement Bᵒᵖ).map dF
  let RcolimObj : SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨(projectiveCofibrantReplacement Bᵒᵖ).obj colimF,
      (bifibrant_forgetEnrichment_iff _ _).2
        ⟨isCofibrant_projectiveCofibrantReplacement Bᵒᵖ colimF,
          isProjectivelyFibrant_of_kanValues _
            (kanComplex_projectiveCofibrantReplacement Bᵒᵖ colimF hColimF_kan)⟩⟩
  let QinfObj : SplitUniverseQuillen.BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q.obj (OrdinaryRightCone.apex I),
      (bifibrant_forgetEnrichment_iff _ _).2
        ⟨hQ_cof (OrdinaryRightCone.apex I),
          isProjectivelyFibrant_of_kanValues _ (hQ_kan (OrdinaryRightCone.apex I))⟩⟩
  have hApexEdge_eq : CechTruncation.apexEdge (Φ ≫ L) =
      SSet.yonedaEquiv.symm (simplicialNerveEdge (bifibrantForgetHom (p := RcolimObj) (q := QinfObj) dF_Q)).edge ≫
        Ψ ≫ L := by
    dsimp only [CechTruncation.apexEdge, Φ, Φ_bif]
    simp only [Category.assoc]
    rw [← Category.assoc (simplicialJoinBifunctor.map _) (liftedDoubleRightConeIso I).inv,
      ← Category.assoc (simplicialJoinStdIso 0 0).inv, liftedDoubleRightConeIso_apexEdge]
    rw [← Category.assoc (SSet.yonedaEquiv.symm _) (ordinaryToBifibrantNerve _ _ _ _)]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (ordinaryToBifibrantNerve B D_Q hDQ_cof hDQ_kan).app (op ⦋1⦌)
        (ULift.up (ComposableArrows.mk₁ (doubleConeApexArrow I))) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (simplicialNerveEdge (bifibrantForgetHom (p := RcolimObj) (q := QinfObj) dF_Q)).edge)
    rw [Equiv.apply_symm_apply]
    change (ordinaryToSimplicialNerve _).app (op ⦋1⦌) _ =
      (ordinaryToSimplicialNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ _)
    congr 1
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hL_iso : IsIso ((SSet.mapHomotopyCategory L).map
      ((SSet.mapHomotopyCategory Ψ).map
        (SSet.HomotopyCategory.homMk
          (simplicialNerveEdge (bifibrantForgetHom (p := RcolimObj) (q := QinfObj) dF_Q))))) := by
    refine isIso_homMk_of_edge_eq _ _ ?_ hApexEq
    rw [hApexEdge_eq]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (simplicialNerveEdge (bifibrantForgetHom (p := RcolimObj) (q := QinfObj) dF_Q)).edge ≫
        Ψ ≫ L) =
      (L.app (op ⦋1⦌)) ((Ψ.app (op ⦋1⦌))
        (simplicialNerveEdge (bifibrantForgetHom (p := RcolimObj) (q := QinfObj) dF_Q)).edge)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  -- By HTT Remark 7.1.4.5 (`sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification`),
  -- `dF : colimF ⟶ F_∞` is a weak equivalence in `sheafLocalizedProjectiveModelCategory X_top`.
  have hp_colim_weq : WeakEquivalence ((projectiveCofibrantReplacementTo Bᵒᵖ).app colimF) :=
    (weakEquivalence_iff _).2 (trivialFibrations_projectiveCofibrantReplacementTo Bᵒᵖ colimF).2
  have hp_inf_weq : WeakEquivalence
      ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj (OrdinaryRightCone.apex I))) :=
    (weakEquivalence_iff _).2
      (trivialFibrations_projectiveCofibrantReplacementTo Bᵒᵖ (F.obj (OrdinaryRightCone.apex I))).2
  have hdF_loc : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X_top) dF := by
    have : WeakEquivalence (𝟙 RcolimObj.val) := inferInstance
    have : WeakEquivalence (𝟙 QinfObj.val) := inferInstance
    have hiff := sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification X_top dF
      (p := (projectiveCofibrantReplacementTo Bᵒᵖ).app colimF)
      (p' := (projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj (OrdinaryRightCone.apex I)))
      (Q := RcolimObj) (Q' := QinfObj)
      (i := 𝟙 RcolimObj.val) (i' := 𝟙 QinfObj.val)
      (fC := dF_Q) (fQ := dF_Q)
      ((projectiveCofibrantReplacementTo Bᵒᵖ).naturality dF)
      (Category.comp_id _).symm hL
    exact hiff.2 hL_iso
  -- Transport localized weak equivalence from `dF : colimF ⟶ F_∞` to `dQ : colim Q_base ⟶ Q_∞`.
  let Q_base : I ⥤ (Bᵒᵖ ⥤ SSet.{u}) := OrdinaryRightCone.incl I ⋙ Q
  let cQ : Cocone Q_base :=
    { pt := Q.obj (OrdinaryRightCone.apex I)
      ι :=
        { app := fun i ↦ Q.map (Join.edge i (ULift.up 0))
          naturality := fun {i j} f ↦ by
            change Q.map ((OrdinaryRightCone.incl I).map f) ≫ Q.map (Join.edge j (ULift.up 0)) =
              Q.map (Join.edge i (ULift.up 0)) ≫ 𝟙 _
            rw [Category.comp_id, ← Q.map_comp]
            exact congrArg Q.map ((OrdinaryRightCone.apexIsTerminal I).hom_ext _ _) } }
  let dQ : colimit Q_base ⟶ Q.obj (OrdinaryRightCone.apex I) := colimit.desc Q_base cQ
  let pBase : Q_base ⟶ F_base :=
    Functor.whiskerLeft (OrdinaryRightCone.incl I ⋙ F) (projectiveCofibrantReplacementTo Bᵒᵖ)
  have hcolim_pBase_weq : WeakEquivalence (colimMap pBase) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro V
    have hsq : (preservesColimitIso ((evaluation Bᵒᵖ SSet.{u}).obj V) Q_base).inv ≫
        (colimMap pBase).app V =
        colimMap (Functor.whiskerRight pBase ((evaluation Bᵒᵖ SSet.{u}).obj V)) ≫
          (preservesColimitIso ((evaluation Bᵒᵖ SSet.{u}).obj V) F_base).inv := by
      apply colimit.hom_ext
      intro i
      rw [ι_preservesColimitIso_inv_assoc]
      change (colimit.ι Q_base i).app V ≫ (colimMap pBase).app V = _
      rw [← NatTrans.comp_app, ι_colimMap, NatTrans.comp_app,
        ι_colimMap_assoc, ι_preservesColimitIso_inv]
      rfl
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
      (preservesColimitIso ((evaluation Bᵒᵖ SSet.{u}).obj V) Q_base).inv, hsq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_colimMap_of_isFiltered _ fun i ↦
        simplicialGeometricWeakEquivalences_projectiveCofibrantReplacementTo Bᵒᵖ (F_base.obj i) V)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have hdQ_sq : dQ ≫ (projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj (OrdinaryRightCone.apex I)) =
      colimMap pBase ≫ dF := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_desc_assoc, ι_colimMap_assoc, colimit.ι_desc]
    exact (projectiveCofibrantReplacementTo Bᵒᵖ).naturality (cF.ι.app i)
  have hdQ_loc : modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X_top) dQ := by
    have hW1 := projective_weakEquivalences_le_sheafLocalizedProjective_weakEquivalences X_top _
      ((weakEquivalence_iff _).1 hcolim_pBase_weq)
    have hW2 := projective_weakEquivalences_le_sheafLocalizedProjective_weakEquivalences X_top _
      ((weakEquivalence_iff _).1 hp_inf_weq)
    let _ := sheafLocalizedProjectiveModelCategory X_top
    have hW1' : (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})) (colimMap pBase) := hW1
    have hW2' : (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
        ((projectiveCofibrantReplacementTo Bᵒᵖ).app (F.obj (OrdinaryRightCone.apex I))) := hW2
    have hdF' : (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})) dF := hdF_loc
    exact (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).of_postcomp dQ _ hW2'
      (hdQ_sq.symm ▸ (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).comp_mem _ _ hW1' hdF')
  -- Apply Steps 3–4 (`isColimitDiagram_top_of_localized_cocone_weq`) and transfer along homotopy.
  have hColimQ_top : IsColimitDiagram ((liftedOrdinaryRightConeIso I).inv ≫
      strictPresheafFamily X_top Q hQ_kan ≫
        evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X_top).symm topB)) spaces.{u}) :=
    isColimitDiagram_top_of_localized_cocone_weq X Q hQ_cof hQ_kan hQ_sheaf hdQ_loc
  have hTop_hom : AreHomotopic
      ((liftedOrdinaryRightConeIso I).inv ≫
        strictPresheafFamily X_top Q hQ_kan ≫
          evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X_top).symm topB)) spaces.{u})
      (c ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) := by
    have h1 := (hQ_hom_cB.comp_left (liftedOrdinaryRightConeIso I).inv).comp_right
      (evalAtVertex (posetOpVertex ((liftedParacompactOpensIso X_top).symm topB)) spaces.{u})
    dsimp only [cB] at h1
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hR_top] at h1
    exact h1
  exact (isColimitDiagram_iff_of_areHomotopic hTop_hom).1 hColimQ_top

end GeometricPreservation

/-! ### Section 6: Cofinal poset reduction, unconditional noncompact necessity, and sharp Hausdorff iff -/

section SharpCharacterization

/-- `HasSmallKappaFilteredColimits` for `Shv(X; spaces)` from `IsInfinityTopos`. -/
private theorem hasSmallFilteredColimits_sheavesOfSpace (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] :
    HasSmallKappaFilteredColimits.{u + 1, v, u}
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) Cardinal.aleph0 where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit := fun _ p ↦
    admitsSmallColimitsOfSize_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X) _ p

/-- **HTT Remark 7.3.4.13 (first sentence — geometric proof of HTT Corollary 7.3.4.12 for
`ULift X`)**: for any compact Hausdorff space `X : Type u`, global sections
`Γ : Shv(ULift X) ⟶ 𝒮` preserve all small filtered colimits. -/
theorem isSmallKappaContinuous_sheafGlobalSections_geometric_ulift
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsSmallKappaContinuous.{u + 1, v, u}
      (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) Cardinal.aleph0 := by
  refine
    { domain := hasSmallFilteredColimits_sheavesOfSpace (ULift.{u + 1} X)
      codomain := inferInstance
      preserves_colimit := fun {K} _ hK c hc ↦ ?_ }
  have hKu : IsKappaFiltered K Cardinal.aleph0.{u} := by
    have h := (isKappaFiltered_lift_iff.{u + 1, v, u} K Cardinal.aleph0).2 hK
    rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{v, u}] at h
    exact (isKappaFiltered_lift_iff.{u + 1, u, v} K Cardinal.aleph0).1 h
  obtain ⟨A, hA_ord, hA_small, i, hA_filt, hi⟩ := exists_small_cofinal_filteredPoset hKu
  let I : Type u := Shrink.{u} A
  let eA : I ≃ A := (equivShrink A).symm
  let _ : PartialOrder I := PartialOrder.lift eA eA.injective
  let eOrd : I ≃o A := { toEquiv := eA, map_rel_iff' := Iff.rfl }
  let eNerve : (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ≅ nerve A :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun σ ↦ σ.down ⋙ eOrd.monotone.functor
        invFun := fun σ ↦ ULift.up (σ ⋙ eOrd.symm.monotone.functor)
        left_inv := fun ⟨σ⟩ ↦ congrArg ULift.up
          (CategoryTheory.Functor.ext (fun k ↦ eOrd.symm_apply_apply _) fun _ _ _ ↦
            Subsingleton.elim _ _)
        right_inv := fun σ ↦
          CategoryTheory.Functor.ext (fun k ↦ eOrd.apply_symm_apply _) fun _ _ _ ↦
            Subsingleton.elim _ _ })
      (fun _ ↦ rfl)
  have hI_filt : CategoryTheory.IsFiltered I := by
    have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)).Quasicategory :=
      (quasicategory_ulift_iff (nerve I)).2 inferInstance
    have hLift : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) Cardinal.aleph0.{u} :=
      (isKappaFiltered_iff_of_categoricalEquivalence (SSet.categoricalEquivalences.of_isIso eNerve.hom)).2
        hA_filt
    have hI_nerve : IsKappaFiltered (nerve I) Cardinal.aleph0.{u} :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff (nerve I) Cardinal.aleph0.{u}).1
          ((isKappaFiltered_iff_shared _ _).1 hLift))
    exact isFiltered_nerve_iff_ordinary.1 hI_nerve
  have hi' : IsCofinal (eNerve.hom ≫ i) :=
    (isCofinal_of_isIso eNerve.hom).comp hi
  have hc' : IsColimitDiagram (simplicialRightConeFunctor.map (eNerve.hom ≫ i) ≫ c) :=
    (hi'.isColimitDiagram_reindex_iff c).2 hc
  have hPres := isColimitDiagram_sheafGlobalSections_of_ordinaryFiltered X _ hc'
  rw [Category.assoc] at hPres
  exact (hi'.isColimitDiagram_reindex_iff (c ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).1 hPres

/-- Strict isomorphism `Shv(X) ≅ Shv(Y)` induced by a homeomorphism `e : X ≃ₜ Y`, commuting
strictly with global sections. -/
private def sheafDirectImageHomeomorphIso {X Y : Type (u + 1)} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≅ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) where
  hom := sheafDirectImage ⟨e, e.continuous⟩ spaces.{u}
  inv := sheafDirectImage ⟨e.symm, e.symm.continuous⟩ spaces.{u}
  hom_inv_id := by
    rw [← sheafDirectImage_comp]
    have h : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id X := by
      ext x; exact e.symm_apply_apply x
    rw [h, sheafDirectImage_id]
  inv_hom_id := by
    rw [← sheafDirectImage_comp]
    have h : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ =
        ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [h, sheafDirectImage_id]

/-- **HTT Remark 7.3.4.13 (first sentence — geometric proof of HTT Corollary 7.3.4.12)**: for any
small compact Hausdorff space `X : Type (u + 1)`, global sections `Γ : Shv(X) ⟶ 𝒮` preserve all
small filtered colimits, proved via the §7.1 geometric model and compact-source bar comparison
(without `K`-sheaves). -/
theorem isSmallKappaContinuous_sheafGlobalSections_geometric
    (X : Type (u + 1)) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Small.{u} X] :
    IsSmallKappaContinuous.{u + 1, v, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 := by
  let S : Type u := Shrink.{u} X
  let e0 : X ≃ S := equivShrink X
  let _ : TopologicalSpace S := TopologicalSpace.coinduced e0 inferInstance
  let e1 : X ≃ₜ S :=
    { toEquiv := e0
      continuous_toFun := continuous_coinduced_rng
      continuous_invFun := continuous_coinduced_dom.2 (by
        have h : (e0.invFun ∘ ⇑e0 : X → X) = id := funext e0.symm_apply_apply
        rw [h]; exact continuous_id) }
  let e : X ≃ₜ ULift.{u + 1} S := e1.trans Homeomorph.ulift.symm
  have _ : CompactSpace S := e1.compactSpace
  have _ : T2Space S := e1.t2Space
  let hU := isSmallKappaContinuous_sheafGlobalSections_geometric_ulift.{u, v} S
  let iso := sheafDirectImageHomeomorphIso e
  have hComm : iso.hom ≫ sheafGlobalSections (ULift.{u + 1} S) spaces.{u} =
      sheafGlobalSections X spaces.{u} := by
    dsimp only [iso, sheafDirectImageHomeomorphIso, sheafGlobalSections]
    rw [sheafDirectImage_sheafEvaluation]
    rfl
  refine
    { domain := hasSmallFilteredColimits_sheavesOfSpace X
      codomain := inferInstance
      preserves_colimit := fun hK c hc ↦ ?_ }
  rw [← hComm, ← Category.assoc]
  exact hU.preserves_colimit hK (c ≫ iso.hom)
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso iso.hom) c).2 hc)

/-- Strict Kan-valued functor `(Opens X)ᵒᵖ × ULift J ⥤ KanCat.{u}` representing the directed
family of open subterminals `s ↦ openSubterminal (W s)` for `W : J →o Opens X`. -/
private def openSubterminalFamilyFunctor {X : Type (u + 1)} [TopologicalSpace X]
    {J : Type u} [PartialOrder J] (W : J →o Opens X) :
    (Opens X)ᵒᵖ × ULift.{u + 1} J ⥤ KanCat.{u} := by
  classical
  let ptKan : KanCat.{u} := onePointSpace.{u}
  let empKan : KanCat.{u} := presheaves.emptySpace
  let empToPt : empKan.obj ⟶ ptKan.obj :=
    { app := fun _ ↦ ↾fun x ↦ x.elim
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact x.elim }
  let objFn : (Opens X)ᵒᵖ × ULift.{u + 1} J → KanCat.{u} :=
    fun p ↦ if p.1.unop ≤ W p.2.down then ptKan else empKan
  have hSubHom : ∀ {p q : (Opens X)ᵒᵖ × ULift.{u + 1} J} (f : p ⟶ q)
      (u v : objFn p ⟶ objFn q), u = v := by
    intro p q f u v
    apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
    by_cases hq : q.1.unop ≤ W q.2.down
    · have : Subsingleton ((objFn q).obj.obj m) := by
        dsimp only [objFn]; simp only [hq, ↓reduceIte]
        exact inferInstanceAs (Subsingleton PUnit.{u + 1})
      exact Subsingleton.elim _ _
    · have hp : ¬ p.1.unop ≤ W p.2.down := fun hp ↦
        hq ((leOfHom f.1.unop).trans (hp.trans (W.monotone (ULift.up_le.{u + 1, u}.1 (leOfHom f.2)))))
      have : IsEmpty ((objFn p).obj.obj m) := by
        dsimp only [objFn]; simp only [hp, ↓reduceIte]
        exact inferInstanceAs (IsEmpty PEmpty.{u + 1})
      exact False.elim (IsEmpty.false x)
  exact
    { obj := objFn
      map := fun {p q} f ↦ by
        have h1 : q.1.unop ≤ p.1.unop := leOfHom f.1.unop
        have h2 : p.2.down ≤ q.2.down := ULift.up_le.{u + 1, u}.1 (leOfHom f.2)
        by_cases hp : p.1.unop ≤ W p.2.down
        · have hq : q.1.unop ≤ W q.2.down := h1.trans (hp.trans (W.monotone h2))
          exact eqToHom (by dsimp only [objFn]; simp only [hp, ↓reduceIte]) ≫ 𝟙 ptKan ≫
            eqToHom (by dsimp only [objFn]; simp only [hq, ↓reduceIte])
        · by_cases hq : q.1.unop ≤ W q.2.down
          · exact eqToHom (by dsimp only [objFn]; simp only [hp, ↓reduceIte]) ≫
              ObjectProperty.homMk empToPt ≫
              eqToHom (by dsimp only [objFn]; simp only [hq, ↓reduceIte])
          · exact eqToHom (by dsimp only [objFn]; simp only [hp, ↓reduceIte]) ≫ 𝟙 empKan ≫
              eqToHom (by dsimp only [objFn]; simp only [hq, ↓reduceIte])
      map_id := fun p ↦ hSubHom (𝟙 p) _ _
      map_comp := fun f g ↦ hSubHom (f ≫ g) _ _ }

/-- **Unconditional necessity of compactness (no separation assumption)**: if `X` is a small
topological space and evaluation `F ↦ F(U)` on an open subset `U : Opens X` preserves small
filtered colimits of sheaves of spaces, then `U` is compact. -/
theorem isCompact_of_isSmallKappaContinuous_sheafEvaluation
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X] {U : Opens X}
    (hCont : IsSmallKappaContinuous.{u + 1, v, u} (sheafEvaluation spaces.{u} U) Cardinal.aleph0) :
    IsCompact (U : Set X) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι c hc_open hU_sub
  -- Pick one covering index per point of `Shrink.{u} U` and form the `u`-small directed poset
  -- `J = Finset (Shrink.{u} U)` of finite subunions inside `U`.
  have hPick : ∀ x : Shrink.{u} U, ∃ i : ι, ((equivShrink U).symm x).1 ∈ c i := fun x ↦
    Set.mem_iUnion.1 (hU_sub ((equivShrink U).symm x).2)
  choose idx hidx using hPick
  let V : Shrink.{u} U → Opens X := fun x ↦ ⟨c (idx x), hc_open (idx x)⟩ ⊓ U
  let J : Type u := Finset (Shrink.{u} U)
  let W : J →o Opens X :=
    { toFun := fun s ↦ ⨆ x ∈ s, V x
      monotone' := fun s t hst ↦ iSup₂_mono' fun x hx ↦ ⟨x, hst hx, le_rfl⟩ }
  have hW_le : ∀ s : J, W s ≤ U := fun s ↦ iSup₂_le fun x _ ↦ inf_le_right
  have hSupW : (⨆ s : J, W s) = U := by
    apply le_antisymm (iSup_le hW_le)
    intro x hx
    let x' : Shrink.{u} U := equivShrink U ⟨x, hx⟩
    have hxV : x ∈ V x' := by
      refine ⟨?_, hx⟩
      have h := hidx x'
      rwa [Equiv.symm_apply_apply] at h
    exact Opens.mem_iSup.2 ⟨{x'}, Opens.mem_iSup.2 ⟨x', Opens.mem_iSup.2 ⟨Finset.mem_singleton_self x', hxV⟩⟩⟩
  -- Build the directed diagram `J ⟶ Shv(X)` sending `s ↦ openSubterminal (W s)`.
  let K : SSet.{u + 1} := nerve (ULift.{u + 1} J)
  have hK_small : FunctorToTypes.Small.{u} K := by
    rintro ⟨n⟩
    induction n using SimplexCategory.rec with | _ n =>
    change Small.{u} (ComposableArrows (ULift.{u + 1} J) n)
    apply small_of_injective (f := fun (σ : ComposableArrows (ULift.{u + 1} J) n) (k : Fin (n + 1)) ↦
      (σ.obj k).down)
    intro a b h
    exact ComposableArrows.ext (fun k ↦ ULift.ext (congrFun h k)) (by subsingleton)
  have hJ_filt : CategoryTheory.IsFiltered J := inferInstance
  have hK_filt : IsKappaFiltered K Cardinal.aleph0.{v} := by
    have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve J)).Quasicategory :=
      (quasicategory_ulift_iff (nerve J)).2 inferInstance
    have h1 : IsKappaFiltered (nerve J) Cardinal.aleph0.{u} :=
      isFiltered_nerve_iff_ordinary.2 hJ_filt
    have h2 : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve J)) Cardinal.aleph0.{u} :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff (nerve J) Cardinal.aleph0.{u}).2
          ((isKappaFiltered_iff_shared _ _).1 h1))
    let eK : (SSet.uliftFunctor.{u + 1, u}).obj (nerve J) ≅ K :=
      NatIso.ofComponents (fun _ ↦ Equiv.toIso
        { toFun := fun σ ↦ σ.down ⋙ (show Monotone (ULift.up : J → ULift.{u + 1} J) from fun _ _ h ↦ h).functor
          invFun := fun σ ↦ ULift.up (σ ⋙ (show Monotone (ULift.down : ULift.{u + 1} J → J) from fun _ _ h ↦ h).functor)
          left_inv := fun ⟨_⟩ ↦ rfl
          right_inv := fun _ ↦ rfl })
        (fun _ ↦ rfl)
    have h3 : IsKappaFiltered K Cardinal.aleph0.{u} :=
      (isKappaFiltered_iff_of_categoricalEquivalence (SSet.categoricalEquivalences.of_isIso eK.hom)).1 h2
    have h4 := (isKappaFiltered_lift_iff.{u + 1, u, v} K Cardinal.aleph0).2 h3
    rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{u, v}] at h4
    exact (isKappaFiltered_lift_iff.{u + 1, v, u} K Cardinal.aleph0).1 h4
  let H := openSubterminalFamilyFunctor W
  let diagMap : nerve (Opens X)ᵒᵖ ⊗ K ⟶ spaces.{u} :=
    { app := fun _ ↦ ↾fun p ↦ ordinaryChainSimplex ((p.1.prod' p.2) ⋙ H)
      naturality := fun {m n} f ↦ by
        ext ⟨c, σ⟩
        exact ConcreteCategory.congr_hom
          ((ordinaryToSimplicialNerve KanCat.{u}).naturality f)
          ((c.prod' σ) ⋙ H) }
  let diagP : K ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} := curry diagMap
  have hDiagVert (s : J) :
      let D := (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm
        (diagP.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)))
      (∀ O ≤ W s, IsFinal spaces.{u} (D.app (op ⦋0⦌) (posetOpVertex O))) ∧
      (∀ O, ¬ O ≤ W s → IsEmpty ((spaces.vertexEquiv (D.app (op ⦋0⦌) (posetOpVertex O))).obj _⦋0⦌)) := by
    intro D
    have hVal (O : Opens X) : D.app (op ⦋0⦌) (posetOpVertex O) =
        spaces.ofKan (H.obj (op O, ULift.up s)) := by
      apply spaces.vertexEquiv.injective
      rw [spaces.vertexEquiv_ofKan]
      dsimp only [D, diagP]
      rw [curry_vertex]
      rfl
    constructor
    · intro O hO
      rw [hVal O]
      dsimp only [H, openSubterminalFamilyFunctor]
      simp only [hO, ↓reduceIte]
      exact isFinal_onePointSpace
    · intro O hO
      rw [hVal O]
      dsimp only [H, openSubterminalFamilyFunctor]
      simp only [hO, ↓reduceIte, spaces.vertexEquiv_ofKan]
      exact inferInstanceAs (IsEmpty PEmpty)
  have hRange : Subcomplex.range diagP ≤ sheavesOfSpace X spaces.{u} := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨⟨s⟩, rfl⟩ := nerveEquiv.symm.surjective v
    have hmem : diagP.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)) ∈
        (sheavesOfSpace X spaces.{u}).obj (op ⦋0⦌) := by
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u})
        (diagP.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)))]
      exact (mem_sheavesOfSpace_vertex _).2
        (isSheaf_of_isFinal_of_isEmpty (hDiagVert s).1 (hDiagVert s).2)
    exact (mem_fullSubcategory_obj_zero (sheafObjects X spaces.{u}) _).1 hmem
  let diagShv : K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) := Subcomplex.lift diagP hRange
  have hdiagShv_ι : diagShv ≫ (sheavesOfSpace X spaces.{u}).ι = diagP := Subcomplex.lift_ι _ _
  -- Take a colimit cone `q` of `diagShv` in `Shv(X)`.
  obtain ⟨q, hq_base, hq_colim⟩ :=
    admitsSmallColimitsOfSize_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X) K diagShv
  let F := colimitConeApex q
  -- By left exactness of filtered colimits in `Shv(X)`, `F` is `(-1)`-truncated.
  have hF_trunc : IsTruncatedObject (-1) F := by
    have hKu : HigherToposTheory.IsFiltered K := by
      have h := (isKappaFiltered_lift_iff.{u + 1, v, u + 1} K Cardinal.aleph0).2 hK_filt
      rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{v, u + 1}] at h
      exact (isKappaFiltered_lift_iff.{u + 1, u + 1, v} K Cardinal.aleph0).1 h
    obtain ⟨L_ex⟩ := (IsInfinityTopos.hasLeftExactFilteredColimits
      (isInfinityTopos_sheavesOfSpace X)) K hKu
    have hFinLim : AdmitsFiniteColimits (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).op :=
      IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)
    refine L_ex.isTruncatedObject_colimitConeApex hFinLim hq_colim fun v ↦ ?_
    obtain ⟨⟨s⟩, rfl⟩ := nerveEquiv.symm.surjective v
    rw [hq_base]
    dsimp only [Functor.id_obj]
    have hEq : (diagShv.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))) =
        sheafOfDiagram ((functionSpaceVertexEquiv _ spaces.{u}).symm
          (diagP.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))))
          (isSheaf_of_isFinal_of_isEmpty (hDiagVert s).1 (hDiagVert s).2) := by
      apply Subtype.ext
      change ((diagShv ≫ (sheavesOfSpace X spaces.{u}).ι).app (op ⦋0⦌) _) =
        functionSpaceVertexEquiv _ spaces.{u} ((functionSpaceVertexEquiv _ spaces.{u}).symm _)
      rw [hdiagShv_ι, Equiv.apply_symm_apply]
    rw [hEq]
    refine IsTruncatedObject.of_fullSubcategory (isTruncatedObject_functionSpace_of_forall _ fun x ↦ ?_)
    obtain ⟨O, rfl⟩ : ∃ O, posetOpVertex O = x := ⟨(nerveEquiv x).unop, ComposableArrows.ext₀ rfl⟩
    by_cases hO : O ≤ W s
    · exact ((isTruncatedObject_neg_two_iff_isFinal _).2 ((hDiagVert s).1 O hO)).mono (by decide)
    · let val := (((functionSpaceVertexEquiv _ spaces.{u}).symm
        (diagP.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)))).app (op ⦋0⦌) (posetOpVertex O))
      let : (spaces.vertexEquiv val).obj.KanComplex := (spaces.vertexEquiv val).property
      have : IsEmpty ((spaces.vertexEquiv val).obj _⦋0⦌) := (hDiagVert s).2 O hO
      change IsTruncatedObject (-1) val
      rw [← spaces.ofKan_vertexEquiv val]
      exact (isTruncatedObject_spaces_iff (-1) (spaces.vertexEquiv val).obj).2
        (isHomotopyTruncated_of_isEmpty (by decide))
  -- Every stage `W s` admits a section in `F`, so `U = ⨆ s, W s ≤ sectionSupport F`,
  -- hence `F(U)` has a vertex!
  have hFU_nonempty : Nonempty ((sheafSections F U) _⦋0⦌) := by
    rw [SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hF_trunc U, ← hSupW]
    apply iSup_le
    intro s
    have hEdge : Nonempty (SSet.Edge (diagShv.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))) F) := by
      let leg : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            ((SSet.const (nerveEquiv.symm (ULift.up s)) : (Δ[0] : SSet.{u + 1}) ⟶ K),
              𝟙 (Δ[0] : SSet.{u + 1})) ≫ q
      refine ⟨SSet.Edge.mk (SSet.yonedaEquiv leg) ?_ ?_⟩
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        dsimp only [leg]
        rw [← Category.assoc, ← Category.assoc]
        have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
          apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
            CosimplicialObject.δ]
          congr 1; ext i : 3; fin_cases i; rfl
        rw [hδ1, simplicialJoinInl_naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.const (nerveEquiv.symm (ULift.up s)) ≫
          simplicialRightConeDiagram.app K ≫ q) = _
        rw [hq_base, SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        dsimp only [leg]
        rw [← Category.assoc, ← Category.assoc]
        have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
          apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
            CosimplicialObject.δ]
          congr 1; ext i : 3; fin_cases i; rfl
        rw [hδ0, simplicialJoinInr_naturality, Category.id_comp]
        rfl
    obtain ⟨e⟩ := hEdge
    have hWs : Nonempty ((sheafSections (diagShv.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))) (W s)) _⦋0⦌) := by
      have hEq : (diagShv.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))) =
          sheafOfDiagram ((functionSpaceVertexEquiv _ spaces.{u}).symm
            (diagP.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))))
            (isSheaf_of_isFinal_of_isEmpty (hDiagVert s).1 (hDiagVert s).2) := by
        apply Subtype.ext
        change ((diagShv ≫ (sheavesOfSpace X spaces.{u}).ι).app (op ⦋0⦌) _) =
          functionSpaceVertexEquiv _ spaces.{u} ((functionSpaceVertexEquiv _ spaces.{u}).symm _)
        rw [hdiagShv_ι, Equiv.apply_symm_apply]
      rw [hEq, sheafSections, sheafValue, sheafDiagram_sheafOfDiagram]
      exact nonempty_vertex_of_isFinal_spaces ((hDiagVert s).1 (W s) le_rfl)
    exact (SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hF_trunc (W s)).1
      (nonempty_sheafSections_of_edge e (W s) hWs)
  -- Suppose for contradiction that no finite subcover exists: then `U ≤ W s` is false for all `s`,
  -- so `diagShv ≫ sheafEvaluation spaces U` is constantly `presheaves.emptySpace`, contradicting `hFU_nonempty`!
  by_contra hNoFin
  have hNotLe : ∀ s : J, ¬ U ≤ W s := by
    intro s hUs
    apply hNoFin
    refine ⟨s.image idx, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := Opens.mem_iSup.1 (hUs hx)
    obtain ⟨hy_s, hy_V⟩ := Opens.mem_iSup.1 hy
    exact Set.mem_iUnion₂.2 ⟨idx y, Finset.mem_image_of_mem idx hy_s, hy_V.1⟩
  have hEvalColim : IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} U) :=
    hCont.preserves_colimit hK_filt q hq_colim
  -- The base of `q ≫ sheafEvaluation spaces U` is the constant empty-space diagram.
  have hBaseEmpty : simplicialRightConeDiagram.app K ≫ q ≫ sheafEvaluation spaces.{u} U =
      SSet.const (spaces.ofKan presheaves.emptySpace) := by
    rw [← Category.assoc, hq_base, sheafEvaluation, ← Category.assoc, hdiagShv_ι]
    dsimp only [diagP]
    rw [comp_evalAtVertex, uncurry_curry]
    ext ⟨n⟩ σ
    induction n using SimplexCategory.rec with | _ n => ?_
    let σ' : K _⦋n⦌ := σ
    have hConstEmp : (SSet.const (spaces.ofKan presheaves.emptySpace) : K ⟶ spaces.{u}).app (op ⦋n⦌) σ' =
        ordinaryChainSimplex ((Functor.const (Fin (n + 1))).obj presheaves.emptySpace) := by
      have h0 : (SSet.const (spaces.ofKan presheaves.emptySpace) : K ⟶ spaces.{u}) =
          (stdSimplex.isTerminalObj₀.from K) ≫
            (SSet.yonedaEquiv.symm (spaces.ofKan presheaves.emptySpace)) := rfl
      rw [h0]
      change (spaces.{u}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
          (spaces.ofKan presheaves.emptySpace) =
        ordinaryChainSimplex ((Functor.const (Fin (n + 1))).obj presheaves.emptySpace)
      have hNat := ConcreteCategory.congr_hom
        ((ordinaryToSimplicialNerve KanCat.{u}).naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
        (ComposableArrows.mk₀ presheaves.emptySpace)
      have hEq0 : spaces.ofKan presheaves.emptySpace =
          (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌)
            (ComposableArrows.mk₀ presheaves.emptySpace) := by
        apply spaces.vertexEquiv.injective; rw [spaces.vertexEquiv_ofKan]; rfl
      rw [hEq0]
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans (hNat.symm.trans
        (congrArg ordinaryChainSimplex (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)))
    change ordinaryChainSimplex ((((Functor.const (Fin (n + 1))).obj (op U)).prod' σ') ⋙ H) =
      (SSet.const (spaces.ofKan presheaves.emptySpace) : K ⟶ spaces.{u}).app (op ⦋n⦌) σ'
    rw [hConstEmp]
    refine congrArg ordinaryChainSimplex (CategoryTheory.Functor.ext (fun k ↦ ?_) fun {i j} h ↦ ?_)
    · change (if U ≤ W (σ'.obj k).down then onePointSpace.{u} else presheaves.emptySpace) =
        presheaves.emptySpace
      simp only [hNotLe _, ↓reduceIte]
    · apply ObjectProperty.hom_ext
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
      have hx : IsEmpty (((((Functor.const (Fin (n + 1))).obj (op U)).prod' σ' ⋙ H).obj i).obj.obj m) := by
        change IsEmpty ((if U ≤ W (σ'.obj i).down then onePointSpace.{u} else presheaves.emptySpace).obj.obj m)
        simp only [hNotLe _, ↓reduceIte]
        exact inferInstanceAs (IsEmpty PEmpty)
      exact False.elim (hx.false x)
  -- Since `q' := q ≫ sheafEvaluation spaces U` is a colimit cone with base `b`, it is initial in
  -- `simplicialUndercategory b` and therefore maps to the constant empty cone `cEmp`, yielding an
  -- edge `sheafValue F U ⟶ spaces.ofKan presheaves.emptySpace` and contradicting `hFU_nonempty`!
  let q' := q ≫ sheafEvaluation spaces.{u} U
  let b := simplicialRightConeDiagram.app K ≫ q'
  let cEmp : simplicialRightCone K ⟶ spaces.{u} := SSet.const (spaces.ofKan presheaves.emptySpace)
  have hcEmp_b : simplicialRightConeDiagram.app K ≫ cEmp = b :=
    (SSet.comp_const _ _).trans hBaseEmpty.symm
  let c_q' : (simplicialUndercategory b) _⦋0⦌ := (simplicialUndercategoryVertexEquiv b).symm ⟨q', rfl⟩
  let c_emp : (simplicialUndercategory b) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv b).symm ⟨cEmp, hcEmp_b⟩
  have hInit : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory b) c_q' :=
    hEvalColim
  obtain ⟨eUnder, hsrc, htgt⟩ :=
    LeanFormalizations.Quasicategories.IsInitial.exists_hom hInit c_emp
  have hProj (v : (simplicialUndercategory b) _⦋0⦌) :
      (simplicialUndercategoryProjection b).app (op ⦋0⦌) v =
        colimitConeApex ((simplicialUndercategoryVertexEquiv b) v).val := by
    have h := congrArg SSet.yonedaEquiv
      (simplicialUndercategoryProjection_homEquiv b (SSet.yonedaEquiv.symm v))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [h, simplicialUndercategoryVertexEquiv_apply_val]
  have hq'_proj : (simplicialUndercategoryProjection b).app (op ⦋0⦌) c_q' = sheafValue F U := by
    rw [hProj c_q', Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q ≫ sheafEvaluation spaces.{u} U) =
      (sheafDiagram F).app (op ⦋0⦌) (posetOpVertex U)
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    change ((sheafEvaluation spaces.{u} U).app (op ⦋0⦌) F) =
      (sheafDiagram F).app (op ⦋0⦌) (posetOpVertex U)
    dsimp only [sheafEvaluation, sheafDiagram]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    change (evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋0⦌) F.val = _
    have hEv := congrArg SSet.yonedaEquiv
      (comp_evalAtVertex (posetOpVertex U) (SSet.yonedaEquiv.symm F.val))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hEv
    rw [hEv]
    have hU : SSet.const (posetOpVertex U) ≫
        (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm F.val =
        CartesianMonoidalCategory.lift (SSet.const (posetOpVertex U)) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
          uncurry (SSet.yonedaEquiv.symm F.val) := by
      have hV := slice_uncurry_aux (SSet.yonedaEquiv.symm F.val) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      rw [show (SSet.yonedaEquiv.symm F.val).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = F.val from
        Equiv.apply_symm_apply SSet.yonedaEquiv F.val] at hV
      rw [← hV, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hU, SSet.const_comp, SSet.yonedaEquiv_const]
  have hemp_proj : (simplicialUndercategoryProjection b).app (op ⦋0⦌) c_emp =
      spaces.ofKan presheaves.emptySpace := by
    rw [hProj c_emp, Equiv.apply_symm_apply]
    rfl
  let edge : SSet.Edge (sheafValue F U) (spaces.ofKan presheaves.emptySpace) :=
    ((SSet.Edge.mk eUnder hsrc htgt).map (simplicialUndercategoryProjection b)).ofEq
      hq'_proj hemp_proj
  obtain ⟨e₀⟩ := (nonempty_edge_onePointSpace_iff (sheafValue F U)).2 hFU_nonempty
  obtain ⟨e₁, _⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk e₀ ≫ SSet.HomotopyCategory.homMk edge)
  obtain ⟨z⟩ := (nonempty_edge_onePointSpace_iff (spaces.ofKan presheaves.emptySpace)).1 ⟨e₁⟩
  have hEmpty : IsEmpty ((spaces.vertexEquiv (spaces.ofKan presheaves.emptySpace)).obj _⦋0⦌) := by
    rw [spaces.vertexEquiv_ofKan]
    exact inferInstanceAs (IsEmpty PEmpty)
  exact hEmpty.false z

/-- **Unconditional necessity of compactness for global sections (no separation assumption)**:
if `X` is a small topological space and `Γ : Shv(X) ⟶ 𝒮` preserves small filtered colimits, then
`X` is compact. -/
theorem compactSpace_of_isSmallKappaContinuous_sheafGlobalSections
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hCont : IsSmallKappaContinuous.{u + 1, v, u}
      (sheafGlobalSections X spaces.{u}) Cardinal.aleph0) :
    CompactSpace X :=
  ⟨isCompact_of_isSmallKappaContinuous_sheafEvaluation hCont⟩

/-- **Sharp characterization of filtered-colimit preservation for global sections on small
Hausdorff spaces (HTT Remark 7.3.4.13, partial)**: for a small Hausdorff space `X : Type (u + 1)`,
global sections `Γ : Shv(X) ⟶ 𝒮` preserve small filtered colimits if and only if `X` is compact. -/
theorem isSmallKappaContinuous_sheafGlobalSections_iff_compactSpace
    (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] [Small.{u} X] :
    IsSmallKappaContinuous.{u + 1, v, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 ↔
      CompactSpace X :=
  ⟨compactSpace_of_isSmallKappaContinuous_sheafGlobalSections,
    fun _ ↦ isSmallKappaContinuous_sheafGlobalSections_geometric X⟩

/-- **Sharp characterization for `X : Type u` (`ULift`) (HTT Remark 7.3.4.13, partial)**: for a
Hausdorff space `X : Type u`, global sections `Γ : Shv(ULift X) ⟶ 𝒮` preserve small filtered
colimits if and only if `X` is compact. -/
theorem isSmallKappaContinuous_sheafGlobalSections_ulift_iff_compactSpace
    (X : Type u) [TopologicalSpace X] [T2Space X] :
    IsSmallKappaContinuous.{u + 1, v, u}
      (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) Cardinal.aleph0 ↔
      CompactSpace X :=
  ⟨fun h ↦
      haveI : CompactSpace (ULift.{u + 1} X) :=
        compactSpace_of_isSmallKappaContinuous_sheafGlobalSections h
      Homeomorph.ulift.compactSpace,
    fun _ ↦ isSmallKappaContinuous_sheafGlobalSections_geometric_ulift X⟩

end SharpCharacterization

end

end GeometricCompactGlobalSections
end HigherToposTheory
