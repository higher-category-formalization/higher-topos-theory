module

public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter7.SmallColimitsLeftExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.ReflectiveTopos
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.IndObjects
import all HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import all HigherToposTheory.Chapter6.PresentableOrdinaryCategories
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
# Filtered colimits in the nerve of an ordinary category

Let `A` be an ordinary category with finite limits and small colimits. We prove that filtered
colimits in the ∞-category `N(A)` are left exact in the sense of
[HTT Definition 7.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787) (April 9, 2017,
printed p. 769), which refers to all small filtered ∞-categories, if and only if filtered colimits
in `A` are exact, which refers to filtered categories.

## Main statements

In the namespace `FunctorFilteredColimits`:

* `filteredColimitsAreLeftExact_nerve_iff_AB5OfSize`: the equivalence. Only finite limits and small
  filtered colimits are needed. For categories with small sets of morphisms see
  `filteredColimitsAreLeftExact_nerve_largeCategory_iff_AB5OfSize`.
* `areHomotopic_nerveMap_colim`: the colimit functors `Fun(N(J), N(A)) ⟶ N(A)` are equivalent to the
  nerve of `colim : (J ⥤ A) ⥤ A`. So they are left exact if and only if `colim` preserves finite
  limits (`isLeftExact_colimitFunctorFromSection_nerve_iff`).
* `areHomotopic_colimitFunctorFromSection_comp`: the comparison of colimit functors for a change of
  the shape and of the target. It applies to cofinal maps of shapes and to equivalences of targets.
* `admitsFiniteColimits_nerve`, `admitsFiniteColimits_op_nerve`: the nerve of a category with finite
  colimits or finite limits has them as an ∞-category.

## The argument

The colimits of the evaluation functors `(J ⥤ A) ⥤ A` give a cone of functors with cone point
`colim`. Its nerve is a pointwise colimit diagram, and colimit functors are unique up to
equivalence.
For a small filtered ∞-category `I` there is a cofinal map `N(P) ⟶ I` from the nerve of a small
filtered poset. The colimit functor of `I` is the restriction to `N(P)` followed by the colimit
functor of `N(P)`, and restriction preserves limits.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-! ### Comparison of colimit functors -/

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_postcomp {I T C D : SSet.{u}} (f : T ⟶ (ihom I).obj C)
    (φ : C ⟶ D) :
    transposeFamily (f ≫ (ihom I).map φ) = transposeFamily f ≫ (ihom T).map φ := by
  apply uncurry_injective
  rw [uncurry_natural_right, transposeFamily, transposeFamily, uncurry_curry, uncurry_curry,
    uncurry_natural_right, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Let `j : K ⟶ I` and `φ : C ⟶ D` be such that `φ` and restriction along `j` turn colimit diagrams
of shape `I` in `C` into colimit diagrams of shape `K` in `D`. Then the colimit functor of shape `I`
in `C`, followed by `φ`, is equivalent to the colimit functor of shape `K` in `D` after restriction
along `j` and composition with `φ`. -/
theorem areHomotopic_colimitFunctorFromSection_comp {I K C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (j : K ⟶ I) (φ : C ⟶ D)
    (h : ∀ r : simplicialRightCone I ⟶ C, IsColimitDiagram r →
      IsColimitDiagram (simplicialRightConeFunctor.map j ≫ r ≫ φ))
    {s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u})}
    {s' : functorSimplicialSet K D ⟶ (colimitDiagrams K D : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction I C = 𝟙 _)
    (hs' : s' ≫ colimitDiagramRestriction K D = 𝟙 _) :
    AreHomotopic (colimitFunctorFromSection s ≫ φ)
      (((MonoidalClosed.pre j).app C ≫ (ihom K).map φ) ≫ colimitFunctorFromSection s') := by
  let T := (ihom I).obj C
  let g : T ⟶ (ihom (simplicialRightCone I)).obj C := s ≫ (colimitDiagrams I C).ι
  let r : simplicialRightCone I ⟶ (ihom T).obj C := transposeFamily g
  let q : simplicialRightCone K ⟶ (ihom T).obj D :=
    simplicialRightConeFunctor.map j ≫ r ≫ (ihom T).map φ
  have hr (x) : IsColimitDiagram (r ≫ evalAtVertex x C) := by
    dsimp only [r]
    rw [transposeFamily_apply, ← diagramVertexEquiv_eq]
    exact (mem_colimitDiagrams_vertex _).1 (s.app (op ⦋0⦌) x).property
  have hq (x) : IsColimitDiagram (q ≫ evalAtVertex x D) := by
    dsimp only [q]
    rw [Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc r]
    exact h _ (hr x)
  have hbase : transposeFamily (simplicialRightConeDiagram.app I ≫ r) = 𝟙 _ := by
    rw [transposeFamily_pre, transposeFamily_twice]
    exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) colimitDiagramRestriction_eq.symm).trans
      hs)
  have hbase' : transposeFamily (simplicialRightConeDiagram.app K ≫ q) =
      (MonoidalClosed.pre j).app C ≫ (ihom K).map φ := by
    have e : simplicialRightConeDiagram.app K ≫ q =
        (j ≫ simplicialRightConeDiagram.app I ≫ r) ≫ (ihom T).map φ := by
      dsimp only [q]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality]
      simp only [Category.assoc, Functor.id_map]
    rw [e, transposeFamily_postcomp, transposeFamily_pre, hbase]
    exact congrArg (· ≫ _) (Category.id_comp _)
  have hap : (functionSpaceVertexEquiv T D).symm (colimitConeApex q) =
      colimitFunctorFromSection s ≫ φ := by
    have e : (simplicialRightConeFunctor.map j).app (op ⦋0⦌) (coneApex K) = coneApex I := by
      have := simplicialJoinInr_naturality j (𝟙 (Δ[0] : SSet.{u}))
      rw [Category.id_comp] at this
      exact ConcreteCategory.congr_hom (congr_app this (op ⦋0⦌)) _
    have hq' : transposeFamily q =
        (g ≫ (MonoidalClosed.pre (simplicialRightConeFunctor.map j)).app C) ≫
          (ihom (simplicialRightCone K)).map φ := by
      have e' : q = (simplicialRightConeFunctor.map j ≫ r) ≫ (ihom T).map φ :=
        (Category.assoc _ _ _).symm
      rw [e', transposeFamily_postcomp, transposeFamily_pre, transposeFamily_twice]
    rw [colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, hq', Category.assoc,
      ihom_map_comp_evalAtVertex, Category.assoc, ← Category.assoc (NatTrans.app _ _),
      evalAtVertex_pre, e, colimitFunctor_eq_apex]
    simp only [g, Category.assoc]
  have key := areHomotopic_apex_transpose hs' q hq
  rwa [hbase', hap] at key

/-! ### Colimit functors of the nerve of a category -/

section Nerve

variable {A J : Type u} [SmallCategory A] [SmallCategory J]

/-- The ordinary evaluation `J ⥤ ((J ⥤ A) ⥤ A)` becomes the transpose of the comparison
`N(J ⥤ A) ⟶ Fun(N(J), N(A))`. -/
private theorem transposeFamily_nerveFunctorCategoryComparison :
    transposeFamily (nerveFunctorCategoryComparison J A) =
      nerveMap (evaluation J A) ≫ nerveFunctorCategoryComparison (J ⥤ A) A := by
  apply uncurry_injective
  rw [transposeFamily, uncurry_curry, uncurry_natural_left,
    uncurry_nerveFunctorCategoryComparison, uncurry_nerveFunctorCategoryComparison]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  change (nerveMap (ordinaryDiagramEvaluation J A)).app n
      ((nerveProdComparison J (J ⥤ A)).app n (y, x)) =
    (nerveMap (ordinaryDiagramEvaluation (J ⥤ A) A)).app n
      ((nerveProdComparison (J ⥤ A) ((J ⥤ A) ⥤ A)).app n
        (x, (nerveMap (evaluation J A)).app n y))
  rw [show (nerveProdComparison J (J ⥤ A)).app n (y, x) = _ from
      nerveProdComparison_app J (J ⥤ A) n (y, x),
    show (nerveProdComparison (J ⥤ A) ((J ⥤ A) ⥤ A)).app n
        (x, (nerveMap (evaluation J A)).app n y) = _ from
      nerveProdComparison_app (J ⥤ A) ((J ⥤ A) ⥤ A) n (x, (nerveMap (evaluation J A)).app n y)]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  change (x.obj i).map (y.map f) ≫ (x.map f).app (y.obj j) =
    𝟙 _ ≫ ((x.map f).app (y.obj i) ≫ (x.obj j).map (y.map f)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, NatTrans.naturality]

/-- Evaluation at an object `j` of `J`. -/
private theorem nerveFunctorCategoryComparison_evalAtVertex (j : J) :
    nerveFunctorCategoryComparison J A ≫ evalAtVertex (nerveEquiv.symm j) (nerve A) =
      nerveMap ((evaluation J A).obj j) := by
  have h := transposeFamily_apply (transposeFamily (nerveFunctorCategoryComparison J A))
    (nerveEquiv.symm j)
  rw [transposeFamily_twice] at h
  rw [h, transposeFamily_nerveFunctorCategoryComparison,
    ← nerveFunctorCategoryComparison_vertex ((evaluation J A).obj j)]
  exact congrArg (fun x ↦ (functionSpaceVertexEquiv _ _).symm
    ((nerveFunctorCategoryComparison (J ⥤ A) A).app (op ⦋0⦌) x)) (nerveMap_app_mk₀ _ j)

/-- The universal cocone of the evaluation functors, with cone point `colim`. -/
private def evaluationCocone [HasColimitsOfShape J A] : Cocone (evaluation J A) where
  pt := colim
  ι := { app j := { app F := colimit.ι F j } }

/-- **The colimit functor of a nerve.** Under the isomorphism between `N(J ⥤ A)` and
`Fun(N(J), N(A))`, every colimit functor of the ∞-category `N(A)` of shape `N(J)` is equivalent to
the nerve of the ordinary colimit functor. -/
theorem areHomotopic_nerveMap_colim [HasColimitsOfShape J A]
    {s : functorSimplicialSet (nerve J) (nerve A) ⟶
      (colimitDiagrams (nerve J) (nerve A) : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction (nerve J) (nerve A) = 𝟙 _) :
    AreHomotopic (nerveMap (colim : (J ⥤ A) ⥤ A))
      ((nerveFunctorCategoryIso J A).hom ≫ colimitFunctorFromSection s) := by
  let q : simplicialRightCone (nerve J) ⟶ (ihom (nerve (J ⥤ A))).obj (nerve A) :=
    nerveCoconeDiagram evaluationCocone ≫ nerveFunctorCategoryComparison (J ⥤ A) A
  have hq (x) : IsColimitDiagram (q ≫ evalAtVertex x (nerve A)) := by
    obtain ⟨F, rfl⟩ := nerveEquiv.symm.surjective x
    have e : q ≫ evalAtVertex (nerveEquiv.symm F) (nerve A) =
        nerveCoconeDiagram (((evaluation (J ⥤ A) A).obj F).mapCocone evaluationCocone) :=
      (Category.assoc _ _ _).trans ((congrArg (nerveCoconeDiagram evaluationCocone ≫ ·)
        (nerveFunctorCategoryComparison_evalAtVertex F)).trans (nerveCoconeDiagram_nerveMap _ _))
    exact (congrArg IsColimitDiagram e).mpr
      ((isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨colimit.isColimit F⟩)
  have hbase : transposeFamily (simplicialRightConeDiagram.app (nerve J) ≫ q) =
      (nerveFunctorCategoryIso J A).hom := by
    have e : simplicialRightConeDiagram.app (nerve J) ≫ q =
        nerveMap (evaluation J A) ≫ nerveFunctorCategoryComparison (J ⥤ A) A :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (nerveCoconeDiagram_inl _))
    rw [e, ← transposeFamily_nerveFunctorCategoryComparison, transposeFamily_twice,
      nerveFunctorCategoryIso_hom]
  have hap : (functionSpaceVertexEquiv (nerve (J ⥤ A)) (nerve A)).symm (colimitConeApex q) =
      nerveMap (colim : (J ⥤ A) ⥤ A) := by
    rw [← nerveFunctorCategoryComparison_vertex]
    congr 1
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (nerveCoconeDiagram_inr _)))).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).trans (congrArg _ ?_)
    exact SSet.yonedaEquiv.apply_symm_apply _
  have key := areHomotopic_apex_transpose hs q hq
  rwa [hbase, hap] at key

/-- The nerve of a category with finite colimits has finite colimits. -/
theorem admitsFiniteColimits_nerve [HasFiniteColimits A] : AdmitsFiniteColimits (nerve A) := by
  refine (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).2
    ⟨⟨_, (isInitial_nerve_iff_nonempty_isInitial (⊥_ A)).2 ⟨initialIsInitial⟩⟩, fun p ↦ ?_⟩
  have : HasColimitsOfShape SpanPoset.{u} A := inferInstance
  exact exists_isColimitDiagram_nerve (isCofinal_of_isIso horn20IsoNerveSpan.inv) p

private theorem admitsFiniteColimits_of_iso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (hC : AdmitsFiniteColimits C) : AdmitsFiniteColimits D := by
  intro K _ p
  obtain ⟨q, hq, h⟩ := hC K (p ≫ e.inv)
  refine ⟨q ≫ e.hom, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).2 h⟩
  rw [← Category.assoc, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The nerve of a category with finite limits has finite limits. -/
theorem admitsFiniteColimits_op_nerve [HasFiniteLimits A] :
    AdmitsFiniteColimits (nerve A).op :=
  have : (nerve A).op.Quasicategory := quasicategory_op
  admitsFiniteColimits_of_iso (nerveOpIso A) admitsFiniteColimits_nerve

private theorem isLeftExact_of_areHomotopic {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {F G : C ⟶ D} (h : AreHomotopic F G) (hF : IsLeftExact F) :
    IsLeftExact G := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hC] at hF ⊢
  exact fun K _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hF K q hq)

/-- A colimit functor of `N(A)` of shape `N(J)` is left exact if and only if the ordinary colimit
functor `(J ⥤ A) ⥤ A` preserves finite limits. -/
theorem isLeftExact_colimitFunctorFromSection_nerve_iff [HasFiniteLimits A]
    [HasColimitsOfShape J A]
    {s : functorSimplicialSet (nerve J) (nerve A) ⟶
      (colimitDiagrams (nerve J) (nerve A) : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction (nerve J) (nerve A) = 𝟙 _) :
    IsLeftExact (colimitFunctorFromSection s) ↔
      PreservesFiniteLimits (colim : (J ⥤ A) ⥤ A) := by
  have : HasFiniteLimits (J ⥤ A) := ⟨fun K _ _ ↦ inferInstance⟩
  let e := nerveFunctorCategoryIso J A
  let : ((ihom (nerve J)).obj (nerve A)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h := areHomotopic_nerveMap_colim hs
  have hC := admitsFiniteColimits_op_nerve (A := J ⥤ A)
  rw [← isLeftExact_nerveMap_iff_preservesFiniteLimits]
  constructor
  · intro hs'
    exact isLeftExact_of_areHomotopic hC h.symm ((isLeftExact_of_isIso e.hom).comp hs')
  · intro h'
    have h'' := (isLeftExact_of_isIso e.inv).comp (isLeftExact_of_areHomotopic hC h h')
    exact e.inv_hom_id_assoc (colimitFunctorFromSection s) ▸ h''

end Nerve

/-! ### Left exactness of filtered colimits -/

/-- If `φ` is an equivalence and `F ≫ φ` is left exact, then `F` is left exact. -/
private theorem isLeftExact_of_comp {B C D : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    [D.Quasicategory] (hB : AdmitsFiniteColimits B.op) {F : B ⟶ C} {φ : C ⟶ D}
    (hφ : categoricalEquivalences φ) (h : IsLeftExact (F ≫ φ)) : IsLeftExact F := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hB] at h ⊢
  intro K _ q hq
  rw [← isLimitDiagram_comp_iff_of_categoricalEquivalences hφ, Category.assoc]
  exact h K q hq

/-- Restriction of diagrams along a map of shapes is left exact. -/
private theorem isLeftExact_pre {I K C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (j : K ⟶ I) :
    IsLeftExact ((MonoidalClosed.pre j).app C) := by
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteLimits_functor I C hC) _).2 fun L _ q hq ↦ ?_
  refine limitDiagram_of_pointwise _ fun k ↦ ?_
  rw [Category.assoc, evalAtVertex_pre]
  exact (isFiniteLimitDiagram_functor_iff hC q).1 hq _

/-- Let `C ⟶ D` be an equivalence of ∞-categories with finite limits, where `D` has small colimits.
If filtered colimits in `D` are left exact, then filtered colimits in `C` are left exact. -/
private theorem filteredColimitsAreLeftExact_of_equivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {φ : C ⟶ D} (hφ : categoricalEquivalences φ)
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsSmallColimits.{v} D)
    (h : FilteredColimitsAreLeftExact.{u, v} D) : FilteredColimitsAreLeftExact.{u, v} C := by
  intro I _ hI s hs
  obtain ⟨s', hs'⟩ := exists_colimitDiagramSection_of_colimits fun d : I ⟶ D ↦ hD d
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have key := areHomotopic_colimitFunctorFromSection_comp (𝟙 I) φ (fun r hr ↦ by
    have e : simplicialRightConeFunctor.map (𝟙 I) ≫ r ≫ φ = r ≫ φ :=
      (congrArg (· ≫ r ≫ φ) (simplicialRightConeFunctor.map_id I)).trans (Category.id_comp _)
    exact (congrArg IsColimitDiagram e).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences hφ r).2 hr)) hs hs'
  have hφ' : IsLeftExact ((ihom I).map φ) := isLeftExact_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (hφ.ihom_map I))
  exact isLeftExact_of_comp (admitsFiniteLimits_functor I C hC) hφ
    (isLeftExact_of_areHomotopic (admitsFiniteLimits_functor I C hC) key.symm
      (((isLeftExact_pre hC (𝟙 I)).comp hφ').comp (h I hI s' hs')))

/-- Filteredness is tested on finite simplicial sets, so the universe of `ℵ₀` does not matter. -/
private theorem isKappaFiltered_aleph0_lift {I : SSet.{u}}
    (h : IsKappaFiltered I Cardinal.aleph0.{v}) : IsKappaFiltered I Cardinal.aleph0.{w} :=
  ⟨h.1, Cardinal.isRegular_aleph0, fun _ hK f ↦
    h.2.2 ((hasCardinalLT_aleph0_iff _).2 ((hasCardinalLT_aleph0_iff _).1 hK)) f⟩

/-- **Filtered colimits in the nerve of a category.** Let `A` be a category with finite limits and
small filtered colimits. Filtered colimits in the ∞-category `N(A)`, indexed by all small filtered
∞-categories, are left exact in the sense of HTT Definition 7.3.4.2 if and only if filtered colimits
in `A`, indexed by small filtered categories, are exact. -/
theorem filteredColimitsAreLeftExact_nerve_iff_AB5OfSize {A : Type (u + 1)} [SmallCategory A]
    [HasFiniteLimits A] [HasFilteredColimitsOfSize.{u, u} A] :
    FilteredColimitsAreLeftExact.{u + 1, u} (nerve A) ↔ AB5OfSize.{u, u} A := by
  constructor
  · intro h
    refine ⟨fun J _ _ ↦ ?_⟩
    have : FunctorToTypes.Small.{u} (nerve (AsSmall.{u + 1} J)) := fun d ↦
      small_of_injective
        (f := fun x ↦ (((nerveAsSmallIso.{u, u, u + 1} J).app d).toEquiv.symm x).down)
        (ULift.down_injective.comp (Equiv.injective _))
    have : HasColimitsOfShape (AsSmall.{u + 1} J) A :=
      hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := J))
    have : CategoryTheory.IsFiltered (AsSmall.{u + 1} J) :=
      IsFiltered.of_equivalence (AsSmall.equiv (C := J))
    obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits
      fun d : nerve (AsSmall.{u + 1} J) ⟶ nerve A ↦
        exists_isColimitDiagram_nerve (isCofinal_of_isIso (𝟙 _)) d
    have : HasExactColimitsOfShape (AsSmall.{u + 1} J) A :=
      ⟨(isLeftExact_colimitFunctorFromSection_nerve_iff hs).1
        (h _ (isFiltered_nerve_iff_ordinary.2 inferInstance) s hs)⟩
    exact HasExactColimitsOfShape.of_domain_equivalence A (AsSmall.equiv (C := J)).symm
  · intro _ I _ hI s hs
    obtain ⟨P, _, _, j, hP, hj⟩ :=
      exists_small_cofinal_filteredPoset (isKappaFiltered_aleph0_lift.{u + 1, u + 1, u} hI)
    have : CategoryTheory.IsFiltered P :=
      isFiltered_nerve_iff_ordinary.1 (isKappaFiltered_aleph0_lift hP)
    have : CategoryTheory.IsFiltered (SmallModel.{u} P) :=
      IsFiltered.of_equivalence (equivSmallModel.{u} P)
    have : HasColimitsOfShape P A :=
      hasColimitsOfShape_of_equivalence (equivSmallModel.{u} P).symm
    have : HasExactColimitsOfShape P A :=
      HasExactColimitsOfShape.of_domain_equivalence A (equivSmallModel.{u} P).symm
    obtain ⟨s', hs'⟩ := exists_colimitDiagramSection_of_colimits fun d : nerve P ⟶ nerve A ↦
      exists_isColimitDiagram_nerve (isCofinal_of_isIso (𝟙 _)) d
    have hA := admitsFiniteColimits_op_nerve (A := A)
    let : ((ihom I).obj (nerve A)).Quasicategory := functorSimplicialSet_quasicategory _ _
    have key := areHomotopic_colimitFunctorFromSection_comp j (𝟙 (nerve A)) (fun r hr ↦ by
      rw [Category.comp_id]
      exact (hj.isColimitDiagram_reindex_iff r).2 hr) hs hs'
    have : ((ihom (nerve P)).obj (nerve A)).Quasicategory := functorSimplicialSet_quasicategory _ _
    rw [← Category.comp_id (colimitFunctorFromSection s)]
    exact isLeftExact_of_areHomotopic (admitsFiniteLimits_functor I _ hA) key.symm
      (((isLeftExact_pre hA j).comp (isLeftExact_of_isIso _)).comp
        ((isLeftExact_colimitFunctorFromSection_nerve_iff hs').2
          HasExactColimitsOfShape.preservesFiniteLimits))

/-- **Filtered colimits in the nerve of a category**, for a category with small sets of morphisms.
-/
theorem filteredColimitsAreLeftExact_nerve_largeCategory_iff_AB5OfSize {A : Type (u + 1)}
    [Category.{u} A] [HasFiniteLimits A] [HasColimitsOfSize.{u, u} A] :
    FilteredColimitsAreLeftExact.{u + 1, u} (nerve A) ↔ AB5OfSize.{u, u} A := by
  have e := AsSmall.equiv.{u, u + 1, u + 1} (C := A)
  have : HasColimitsOfSize.{u, u} (AsSmall.{u + 1} A) :=
    Adjunction.has_colimits_of_equivalence e.inverse
  have : HasFiniteLimits (AsSmall.{u + 1} A) :=
    ⟨fun K _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  have hC : AdmitsFiniteColimits (nerve (AsSmall.{u + 1} A)).op := admitsFiniteColimits_op_nerve
  have : (nerve A).op.Quasicategory := quasicategory_op
  have : (nerve (AsSmall.{u + 1} A)).op.Quasicategory := quasicategory_op
  have hC' : AdmitsFiniteColimits (nerve A).op :=
    admitsFiniteColimits_of_iso (opFunctor.mapIso (nerveRaiseHomsIso A)) hC
  have h : FilteredColimitsAreLeftExact.{u + 1, u} (nerve A) ↔
      FilteredColimitsAreLeftExact.{u + 1, u} (nerve (AsSmall.{u + 1} A)) :=
    ⟨filteredColimitsAreLeftExact_of_equivalence (nerveRaiseHomsIso_hom_mem A) hC
        (admitsSmallColimits_nerve_largeCategory_iff_hasColimitsOfSize.2 inferInstance),
      filteredColimitsAreLeftExact_of_equivalence (nerveRaiseHomsIso_inv_mem A) hC'
        (admitsSmallColimits_nerve_iff_hasColimitsOfSize.2 inferInstance)⟩
  refine h.trans (filteredColimitsAreLeftExact_nerve_iff_AB5OfSize.trans ?_)
  exact ⟨fun _ ↦ ⟨fun J _ _ ↦ HasExactColimitsOfShape.of_codomain_equivalence J e.symm⟩,
    fun _ ↦ ⟨fun J _ _ ↦ HasExactColimitsOfShape.of_codomain_equivalence J e⟩⟩

end FunctorFilteredColimits

end

end HigherToposTheory
