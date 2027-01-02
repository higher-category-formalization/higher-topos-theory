module

public import HigherToposTheory.Chapter5.PrintedYonedaNaturality
public import HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PresheafLimitsColimits
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter1.GeometricEnrichedComparison
import all HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Locally small Yoneda embedding and universe enlargement

For a locally `u`-small quasicategory `D : SSet.{u + 1}`, the large Yoneda
embedding `printedYonedaEmbedding D` takes values in essentially `u`-small
spaces. Because `spacesValueUniverseLift : U(spaces.{u}) ⟶ spaces.{u + 1}` is
a categorical equivalence onto the full subcategory `essSmallSpaces` of
essentially `u`-small spaces, `printedYonedaEmbedding D` factors uniquely up to
homotopy through `D ⟶ (ihom D.op).obj spaces.{u}`.

We also prove:
- `spacesValueUniverseLift` preserves `u`-small colimits;
- `printedYonedaEmbedding (L.obj C)` is homotopic to the value-universe lift of
  `printedYonedaEmbedding C`;
- restricting `printedYonedaEmbedding (printedPresheaves C)` along
  `printedYonedaEmbedding C` is homotopic to the value-universe lift on
  `printedPresheaves C`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private local instance (priority := 2000) instEnrichedSSetLocallySmallYonedaU :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}
private local instance (priority := 2000) instEnrichedSSetLocallySmallYonedaU1 :
    EnrichedCategory SSet.{u + 1} SSet.{u + 1} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u + 1}

/-! ### Essential smallness image of `spacesValueUniverseLift` -/

/-- The full subcategory of `spaces.{u + 1}` spanned by the essentially `u`-small
Kan complexes. -/
def essSmallSpaces : (spaces.{u + 1}).Subcomplex :=
  fullSubcategory spaces.{u + 1} (fun x ↦
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)).obj)

instance essSmallSpaces_quasicategory : (essSmallSpaces.{u} : SSet.{u + 2}).Quasicategory :=
  fullSubcategory_quasicategory _

private theorem enrichedFunctor_map_eq {V : Type*} [Category V] [MonoidalCategory V]
    {A B : Type*} [EnrichedCategory V A] [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (h : F = G) (i j : A) :
    F.map i j = G.map i j ≫ eqToHom (by rw [h]) := by
  subst h
  simp

private theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [Y.KanComplex] :
    X.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n i faces compatible
  obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling (compatible.desc ≫ e.hom)
  refine ⟨g ≫ e.inv, fun j hj ↦ ?_⟩
  calc
    SSet.stdSimplex.δ j ≫ (g ≫ e.inv) =
        (SSet.horn.ι i j hj ≫ (Λ[n + 1, i].ι ≫ g)) ≫ e.inv := by simp [Category.assoc]
    _ = (SSet.horn.ι i j hj ≫ compatible.desc) ≫ (e.hom ≫ e.inv) := by rw [← hg]; simp [Category.assoc]
    _ = faces j hj := by rw [e.hom_inv_id, Category.comp_id, compatible.ι_desc j hj]

private theorem evalAtVertex_functionSpaceVertexEquiv {A B : SSet.{u}} (g : A ⟶ B) (s : A _⦋0⦌) :
    (evalAtVertex s B).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv A B g) = g.app (op ⦋0⦌) s := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.functionSpaceVertexEquiv A B g),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex]
  have hu : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B g)) =
      fst A (Δ[0] : SSet.{u}) ≫ g := by
    change uncurry (curry (fst A (Δ[0] : SSet.{u}) ≫ g)) = _
    rw [uncurry_curry]
  rw [hu, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, SSet.yonedaEquiv_const]

private theorem uncurry_eval_at_vertex {A B C : SSet.{u}} (f : B ⟶ (ihom A).obj C)
    (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (uncurry f).app (op ⦋0⦌) (a, b) =
      ((SSet.functionSpaceVertexEquiv A C).symm (f.app (op ⦋0⦌) b)).app (op ⦋0⦌) a := by
  have hpair : (lift (SSet.const a) (𝟙 B)).app (op ⦋0⦌) b = (a, b) := by
    apply Prod.ext
    · have hfst := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst (SSet.const a) (𝟙 B)) (op ⦋0⦌)) b
      have hc : (SSet.const a : B ⟶ A).app (op ⦋0⦌) b = a := by
        rw [SSet.const_app]
        have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
          SimplexCategory.Hom.ext_zero_left _ _ rfl
        simp [hid]
      exact hfst.trans hc
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd (SSet.const a) (𝟙 B)) (op ⦋0⦌)) b
  have h1 : (uncurry f).app (op ⦋0⦌) (a, b) = (evalAtVertex a C).app (op ⦋0⦌) (f.app (op ⦋0⦌) b) := by
    rw [← hpair]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalAtVertex a f) (op ⦋0⦌)) b).symm
  have h2 : (evalAtVertex a C).app (op ⦋0⦌) (f.app (op ⦋0⦌) b) =
      ((SSet.functionSpaceVertexEquiv A C).symm (f.app (op ⦋0⦌) b)).app (op ⦋0⦌) a := by
    conv_lhs => rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv A C) (f.app (op ⦋0⦌) b)]
    exact evalAtVertex_functionSpaceVertexEquiv _ a
  exact h1.trans h2

private theorem geometric_of_cospan_eq {A B₁ B₂ E : SSet.{u}}
    [A.Quasicategory] [B₁.Quasicategory] [B₂.Quasicategory] [E.Quasicategory]
    {t₁ : A ⟶ B₁} {t₂ : A ⟶ B₂} {f₁ : B₁ ⟶ E} {f₂ : B₂ ⟶ E}
    (hc : t₁ ≫ f₁ = t₂ ≫ f₂) (a b : A _⦋0⦌)
    (ht₁ : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap t₁ a b))
    (ht₂ : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap t₂ a b))
    (hf₂ : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f₂
        (t₂.app (op ⦋0⦌) a) (t₂.app (op ⦋0⦌) b))) :
    simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁
        (t₁.app (op ⦋0⦌) a) (t₁.app (op ⦋0⦌) b)) := by
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hComp : LeanFormalizations.Quasicategories.rightMappingSpaceMap t₁ a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁
        (t₁.app (op ⦋0⦌) a) (t₁.app (op ⦋0⦌) b) =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap t₂ a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap f₂
        (t₂.app (op ⦋0⦌) a) (t₂.app (op ⦋0⦌) b) ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
        (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) a).symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) b).symm) := by
    rw [← Category.assoc, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact sharedRightMappingSpaceMap_congr hc a b
  have hCompGeom : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap t₁ a b ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁
          (t₁.app (op ⦋0⦌) a) (t₁.app (op ⦋0⦌) b)) := by
    rw [hComp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ ht₂
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hf₂
        (simplicialGeometricWeakEquivalences.of_isIso _))
  exact (MorphismProperty.precomp_iff simplicialGeometricWeakEquivalences _ _ ht₁).1 hCompGeom

private theorem ulift_lift_const {K S : SSet.{u}} (x : S _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).map (lift (𝟙 K) (SSet.const x)) =
      lift (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj K)) (SSet.const (ULift.up x)) ≫
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) K S := by
  let U := SSet.uliftFunctor.{u + 1, u}
  rw [← IsIso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · have hfst : inv (Functor.LaxMonoidal.μ U K S) ≫ fst (U.obj K) (U.obj S) = U.map (fst K S) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    rw [Category.assoc, hfst, ← U.map_comp, CartesianMonoidalCategory.lift_fst, U.map_id,
      CartesianMonoidalCategory.lift_fst]
  · have hsnd : inv (Functor.LaxMonoidal.μ U K S) ≫ snd (U.obj K) (U.obj S) = U.map (snd K S) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    rw [Category.assoc, hsnd, ← U.map_comp, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

private theorem isPullback_of_comp_eq {A B C D : SSet.{u}}
    {f : A ⟶ C} {g : B ⟶ C} {h : D ⟶ C} (e : B ≅ D) (he : g = e.hom ≫ h) :
    IsPullback (pullback.fst f g) (pullback.snd f g ≫ e.hom) f h := by
  subst he
  exact (IsPullback.of_hasPullback f (e.hom ≫ h)).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
private theorem spacesValueUniverseLift_vertex
    (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    spacesValueUniverseLift.{u}.app (op ⦋0⦌) x =
      spaces.ofKan (liftKanObj (spaces.vertexEquiv x.down)) := by
  let X := spaces.vertexEquiv x.down
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  unfold spacesValueUniverseLift
  change kanValueUniverseLift.obj
    (((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋0⦌) x.down).obj ⟨⟨0⟩⟩) =
      liftKanObj X
  apply congrArg kanValueUniverseLift.obj
  have h := simplicialNerveEnrichmentULiftIso_ofObjects.{u, u + 1} KanCat.{u} X
  have hinv : ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋0⦌)
      (spaces.ofKan X)) =
      (coherentNerveVertexEquiv (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})).symm X := by
    change (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv KanCat.{u}).symm X) = _
    rw [← h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom_inv_id (op ⦋0⦌)) _
  have hx : x.down = spaces.ofKan X := (Equiv.symm_apply_apply spaces.vertexEquiv x.down).symm
  rw [hx, hinv]
  exact (coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem spacesValueUniverseLift_range_le_essSmallSpaces :
    Subcomplex.range spacesValueUniverseLift.{u} ≤ essSmallSpaces.{u} := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  let X := spaces.vertexEquiv x.down
  change IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (spacesValueUniverseLift.{u}.app (op ⦋0⦌) x)).obj
  rw [spacesValueUniverseLift_vertex x, spaces.vertexEquiv_ofKan]
  refine ⟨(rawKanLift.obj X).obj, IndAmbient.small_lift X.obj, (rawKanLift.obj X).property,
    (liftKanObjIso X).hom.hom, ?_⟩
  let e : (rawKanLift.obj X).obj ≅ (liftKanObj X).obj :=
    (ObjectProperty.ι SSet.KanComplex.{u + 1}).mapIso (liftKanObjIso X)
  exact simplicialGeometricWeakEquivalences.of_isIso e.hom

/-- Corestriction of `spacesValueUniverseLift` to the full subcategory of
essentially `u`-small spaces. -/
def spacesValueUniverseLiftToEssSmall :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ (essSmallSpaces.{u} : SSet.{u + 2}) :=
  Subcomplex.lift spacesValueUniverseLift.{u} spacesValueUniverseLift_range_le_essSmallSpaces

@[reassoc (attr := simp)]
theorem spacesValueUniverseLiftToEssSmall_ι :
    spacesValueUniverseLiftToEssSmall.{u} ≫ essSmallSpaces.{u}.ι = spacesValueUniverseLift.{u} :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- `spacesValueUniverseLift` is an isomorphism on Book right mapping spaces. -/
theorem isIso_rightMappingSpaceMap_spacesValueUniverseLift
    (a b : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    IsIso (rightMappingSpaceMap spacesValueUniverseLift.{u} a b) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let e := U.mapIso (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).symm
  unfold spacesValueUniverseLift
  change IsIso (rightMappingSpaceMap (e.hom ≫ liftedSimplicialNerveMap kanValueUniverseLift.{u}) a b)
  rw [rightMappingMap_comp]
  let : IsIso (rightMappingSpaceMap e.hom a b) := isIso_rightMappingSpaceMap_of_iso e a b
  let : IsIso (rightMappingSpaceMap (liftedSimplicialNerveMap kanValueUniverseLift.{u})
      (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)) :=
    isIso_rightMappingSpaceMap_liftedSimplicialNerveMap kanValueUniverseLift.{u} _ _
      (kanValueUniverseLift_isIso_map _ _)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- `spacesValueUniverseLift` is fully faithful. -/
theorem spacesValueUniverseLift_isFullyFaithful :
    SimplicialMap.IsFullyFaithful spacesValueUniverseLift.{u} := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro a b
  let : IsIso (rightMappingSpaceMap spacesValueUniverseLift.{u} a b) :=
    isIso_rightMappingSpaceMap_spacesValueUniverseLift a b
  have hIso := rightMappingSpaceIso_naturality spacesValueUniverseLift.{u} a b
  let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap spacesValueUniverseLift.{u} a b) := by
    rw [← isIso_comp_left_iff (rightMappingSpaceIso a b).hom, ← hIso]
    infer_instance
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (spacesValueUniverseLift.{u}.app (op ⦋0⦌) a)
      (spacesValueUniverseLift.{u}.app (op ⦋0⦌) b)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance

private theorem rightMappingSpaceMap_congr_book {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : f = g) (a b : X _⦋0⦌) :
    rightMappingSpaceMap f a b =
      rightMappingSpaceMap g a b ≫ eqToHom (by rw [h]) := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- `spacesValueUniverseLift` induces a categorical equivalence onto the full
subcategory of essentially `u`-small spaces. -/
theorem categoricalEquivalences_spacesValueUniverseLiftToEssSmall :
    categoricalEquivalences spacesValueUniverseLiftToEssSmall.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  constructor
  · refine ⟨fun z ↦ ?_⟩
    let y : (essSmallSpaces.{u} : SSet.{u + 2}) _⦋0⦌ := SSet.HomotopyCategory.objEquiv z
    have hy : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv y.val).obj :=
      (mem_fullSubcategory_obj_zero _ y.val).1 y.property
    obtain ⟨K, hKsmall, hKkan, g, hg⟩ := hy
    let : FunctorToTypes.Small.{u} K := hKsmall
    let : K.KanComplex := hKkan
    let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
    let eK : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
    let : ((SSet.uliftFunctor.{u + 1, u}).obj K₀).KanComplex := kanComplex_of_iso eK
    let : K₀.KanComplex := (kanComplex_ulift_iff K₀).1 inferInstance
    let X : KanCat.{u} := ⟨K₀, inferInstance⟩
    let x : (U.obj spaces.{u}) _⦋0⦌ := ULift.up (spaces.ofKan X)
    let f : liftKanObj X ⟶ spaces.vertexEquiv y.val :=
      (liftKanObjIso X).inv ≫ ObjectProperty.homMk (eK.hom ≫ g)
    have hf : simplicialGeometricWeakEquivalences f.hom := by
      have hLift : simplicialGeometricWeakEquivalences (liftKanObjIso X).inv.hom := by
        let e : (liftKanObj X).obj ≅ (rawKanLift.obj X).obj :=
          (ObjectProperty.ι SSet.KanComplex.{u + 1}).mapIso (liftKanObjIso X).symm
        exact simplicialGeometricWeakEquivalences.of_isIso e.hom
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hLift
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso eK.hom) hg)
    have hIsoSpace : Nonempty (SSet.HomotopyCategory.mk (spaces.ofKan (liftKanObj X)) ≅
        SSet.HomotopyCategory.mk y.val) := by
      let : IsIso (SSet.HomotopyCategory.homMk (kanOrdinaryEdge f)) :=
        isIso_homMk_kanOrdinaryEdge f hf
      have hy' : spaces.ofKan (spaces.vertexEquiv y.val) = y.val :=
        Equiv.symm_apply_apply spaces.vertexEquiv y.val
      exact ⟨asIso (SSet.HomotopyCategory.homMk (kanOrdinaryEdge f)) ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk hy')⟩
    obtain ⟨iso⟩ := hIsoSpace
    have hEq : (essSmallSpaces.{u}.ι).app (op ⦋0⦌)
        (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) x) = spaces.ofKan (liftKanObj X) := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app spacesValueUniverseLiftToEssSmall_ι.{u} (op ⦋0⦌)) x
      change (essSmallSpaces.{u}.ι).app (op ⦋0⦌)
          (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) x) =
        spacesValueUniverseLift.{u}.app (op ⦋0⦌) x at h1
      rw [h1, spacesValueUniverseLift_vertex x]
      simp [x]
    let iso' : (SSet.mapHomotopyCategory essSmallSpaces.{u}.ι).obj
        (SSet.HomotopyCategory.mk (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) x)) ≅
        (SSet.mapHomotopyCategory essSmallSpaces.{u}.ι).obj (SSet.HomotopyCategory.mk y) :=
      eqToIso (congrArg SSet.HomotopyCategory.mk hEq) ≪≫ iso
    obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι (C := spaces.{u + 1}) _).ordinary
    refine ⟨SSet.HomotopyCategory.mk x, ⟨hFF.preimageIso iso' ≪≫
      eqToIso (Equiv.symm_apply_apply SSet.HomotopyCategory.objEquiv z)⟩⟩
  · intro a b
    let : IsIso (rightMappingSpaceMap spacesValueUniverseLift.{u} a b) :=
      isIso_rightMappingSpaceMap_spacesValueUniverseLift a b
    let : IsIso (rightMappingSpaceMap essSmallSpaces.{u}.ι
        (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) a)
        (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) b)) :=
      isIso_bookRightMap_full (C := spaces.{u + 1})
        (fun x ↦ IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)).obj)
        (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) a)
        (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) b)
    have hcomp : rightMappingSpaceMap spacesValueUniverseLiftToEssSmall.{u} a b ≫
        rightMappingSpaceMap essSmallSpaces.{u}.ι
          (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) a)
          (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) b) =
        rightMappingSpaceMap spacesValueUniverseLift.{u} a b ≫
          eqToHom (congrArg₂ rightMappingSpace
            (ConcreteCategory.congr_hom (NatTrans.congr_app spacesValueUniverseLiftToEssSmall_ι.{u} (op ⦋0⦌)) a).symm
            (ConcreteCategory.congr_hom (NatTrans.congr_app spacesValueUniverseLiftToEssSmall_ι.{u} (op ⦋0⦌)) b).symm) := by
      rw [← rightMappingMap_comp]
      exact rightMappingSpaceMap_congr_book spacesValueUniverseLiftToEssSmall_ι.{u} a b
    let : IsIso (rightMappingSpaceMap spacesValueUniverseLiftToEssSmall.{u} a b) := by
      have : IsIso (rightMappingSpaceMap spacesValueUniverseLiftToEssSmall.{u} a b ≫
          rightMappingSpaceMap essSmallSpaces.{u}.ι _ _) := by
        rw [hcomp]
        infer_instance
      exact IsIso.of_isIso_comp_right (rightMappingSpaceMap spacesValueUniverseLiftToEssSmall.{u} a b)
        (rightMappingSpaceMap essSmallSpaces.{u}.ι
          (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) a)
          (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) b))
    have hIso := rightMappingSpaceIso_naturality spacesValueUniverseLiftToEssSmall.{u} a b
    let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        spacesValueUniverseLiftToEssSmall.{u} a b) := by
      rw [← isIso_comp_left_iff (rightMappingSpaceIso a b).hom, ← hIso]
      infer_instance
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) a)
        (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) b)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance

/-! ### Colimit preservation of `spacesValueUniverseLift` -/

set_option backward.isDefEq.respectTransparency false in
/-- `spacesValueUniverseLift` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_spacesValueUniverseLift :
    PresheafAmbient.PreservesSmallColimits.{u} spacesValueUniverseLift.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  intro K hK c hc
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let q := IndAmbient.descendCone.{u + 1, u + 2} (t ≫ c)
  have hLift : IndAmbient.liftCone.{u + 1, u + 2} q = t ≫ c := IndAmbient.liftCone_descendCone _
  have he := isCofinal_of_isIso e.hom
  have hq : IsColimitDiagram q :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} q).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff he c).1 hc)
  have hqGeom : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection.{u} q)
        (simplicialRightConeDiagram.app J)) :=
    (isColimitDiagram_iff_geometric_pointedBaseInclusion q).1 hq
  let a := uliftJoinStdIso.{u + 1, u + 2} J ⦋0⦌
  let pbIso := pointedSpacesValueUniverseLiftPullbackIso.{u} q
  let : PreservesLimitsOfShape WalkingCospan U := by
    unfold U SSet.uliftFunctor
    infer_instance
  let pb1 := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection.{u} q)
    (simplicialRightConeDiagram.app J)).map U
  let q' := IndAmbient.liftCone.{u + 1, u + 2} q ≫ spacesValueUniverseLift.{u}
  have hq' : U.map q ≫ spacesValueUniverseLift.{u} = a.hom ≫ q' := by
    dsimp only [q', IndAmbient.liftCone, a]
    rw [← Category.assoc, Iso.hom_inv_id_assoc]
  let P₁ := pullback.snd pointedSpacesProjection.{u + 1} (U.map q ≫ spacesValueUniverseLift.{u})
  let P₂ := pullback.snd pointedSpacesProjection.{u + 1} q'
  have hP : IsPullback
      (pullback.fst pointedSpacesProjection.{u + 1} (U.map q ≫ spacesValueUniverseLift.{u}))
      (P₁ ≫ a.hom) pointedSpacesProjection.{u + 1} q' :=
    isPullback_of_comp_eq a hq'
  let eP : pullback pointedSpacesProjection.{u + 1} (U.map q ≫ spacesValueUniverseLift.{u}) ≅
      pullback pointedSpacesProjection.{u + 1} q' :=
    IsPullback.isoPullback hP
  have heP_snd : eP.hom ≫ P₂ = P₁ ≫ a.hom := hP.isoPullback_hom_snd
  let eTotal := ((Over.forget _).mapIso pbIso) ≪≫ eP
  have heTotal_snd : eTotal.hom ≫ P₂ =
      U.map (pullback.snd pointedSpacesProjection.{u} q) ≫ a.hom := by
    change pbIso.hom.left ≫ eP.hom ≫ P₂ = _
    rw [heP_snd, ← Category.assoc]
    exact congrArg (· ≫ a.hom) (Over.w pbIso.hom)
  have hj : U.map (simplicialRightConeDiagram.app J) ≫ a.hom =
      (Iso.refl (U.obj J)).hom ≫ simplicialRightConeDiagram.app (U.obj J) :=
    (uliftJoinStdIso_inl J ⦋0⦌).trans (Category.id_comp _).symm
  let sq := pb1.of_iso (Iso.refl _) eTotal (Iso.refl _) a
    (Category.id_comp _).symm (Category.id_comp _).symm heTotal_snd.symm hj
  have hGeomLift : simplicialGeometricWeakEquivalences
      (pullback.fst P₂ (simplicialRightConeDiagram.app (U.obj J))) := by
    have : simplicialGeometricWeakEquivalences.{u + 2}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    have hU : simplicialGeometricWeakEquivalences
        (U.map (pullback.fst (pullback.snd pointedSpacesProjection.{u} q)
          (simplicialRightConeDiagram.app J))) :=
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 hqGeom
    have hfst : sq.isoPullback.hom ≫ pullback.fst P₂ (simplicialRightConeDiagram.app (U.obj J)) =
        U.map (pullback.fst (pullback.snd pointedSpacesProjection.{u} q)
          (simplicialRightConeDiagram.app J)) ≫ eTotal.hom := sq.isoPullback_hom_fst
    rw [← MorphismProperty.precomp_iff simplicialGeometricWeakEquivalences _ _
      (simplicialGeometricWeakEquivalences.of_isIso sq.isoPullback.hom), hfst]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hU
      (simplicialGeometricWeakEquivalences.of_isIso eTotal.hom)
  let : FunctorToTypes.Small.{u + 1} (U.obj J) :=
    fun d ↦ Small.mk' (Equiv.ulift.{u + 2, u + 1} (α := J.obj d))
  have hq'Colim : IsColimitDiagram q' :=
    (isColimitDiagram_iff_geometric_pointedBaseInclusion q').2 hGeomLift
  apply (isColimitDiagram_restrict_iff he (c ≫ spacesValueUniverseLift.{u})).2
  change IsColimitDiagram (t ≫ c ≫ spacesValueUniverseLift.{u})
  rw [← Category.assoc, ← hLift]
  exact hq'Colim

/-! ### Value-universe lift on presheaves and homotopy reflection -/

/-- Postcomposition with `spacesValueUniverseLift` on small-space-valued presheaves
over a large simplicial set `D : SSet.{u + 1}`. -/
def presheavesValueLift (D : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom D.op).obj spaces.{u}) ⟶
      printedPresheaves D :=
  simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
    (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.op)).map spacesValueUniverseLift.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Lifting the value universe of a presheaf commutes with evaluation at the corresponding
lifted vertex of the original indexing shape. -/
theorem presheavesValueLift_comp_evalAtVertex (D : SSet.{u + 1})
    (a : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.op) _⦋0⦌) :
    presheavesValueLift D ≫ evalAtVertex a spaces.{u + 1} =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (evalAtVertex a.down spaces.{u}) ≫
        spacesValueUniverseLift.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have h₁ : (ihom (U.obj D.op)).map spacesValueUniverseLift.{u} ≫ evalAtVertex a spaces.{u + 1} =
      evalAtVertex a (U.obj spaces.{u}) ≫ spacesValueUniverseLift.{u} := by
    rw [← Category.id_comp ((ihom (U.obj D.op)).map spacesValueUniverseLift.{u}),
      comp_evalAtVertex, uncurry_natural_right, ← Category.assoc, ← comp_evalAtVertex,
      Category.id_comp]
  have h₂ : simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
      evalAtVertex a (U.obj spaces.{u}) = U.map (evalAtVertex a.down spaces.{u}) := by
    rw [comp_evalAtVertex, ← Category.id_comp (evalAtVertex a.down spaces.{u}), comp_evalAtVertex,
      uncurry_id_eq_ev, simplicialULiftExpComparison, uncurry_curry, Functor.map_comp,
      ← Category.assoc]
    congr 1
    have h : lift (SSet.const a) (𝟙 (U.obj ((ihom D.op).obj spaces.{u}))) =
        U.map (lift (SSet.const a.down) (𝟙 ((ihom D.op).obj spaces.{u}))) ≫
          Functor.OplaxMonoidal.δ U D.op ((ihom D.op).obj spaces.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [h, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [presheavesValueLift, Category.assoc, h₁, ← Category.assoc, h₂]

/-- `presheavesValueLift D` factors through `essSmallSpaces` as a categorical equivalence. -/
theorem categoricalEquivalences_presheavesValueLiftToEssSmall (D : SSet.{u + 1}) :
    categoricalEquivalences
      (simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.op)).map
          spacesValueUniverseLiftToEssSmall.{u}) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  let : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u}) :=
    isIso_simplicialULiftExpComparison D.op spaces.{u}
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.ihom_map categoricalEquivalences_spacesValueUniverseLiftToEssSmall _)

/-- Postcomposition with `presheavesValueLift D` reflects `AreHomotopic`. -/
theorem areHomotopic_of_comp_presheavesValueLift {K : SSet.{u + 2}} (D : SSet.{u + 1})
    {f g : K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom D.op).obj spaces.{u})}
    (h : AreHomotopic (f ≫ presheavesValueLift D) (g ≫ presheavesValueLift D)) :
    AreHomotopic f g := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let e := simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
    (ihom (U.obj D.op)).map spacesValueUniverseLiftToEssSmall.{u}
  let ι := (ihom (U.obj D.op)).map essSmallSpaces.{u}.ι
  have hfac : presheavesValueLift D = e ≫ ι := by
    unfold presheavesValueLift
    rw [Category.assoc, ← Functor.map_comp, spacesValueUniverseLiftToEssSmall_ι]
  rw [hfac, ← Category.assoc, ← Category.assoc] at h
  have hι : AreHomotopic (f ≫ e) (g ≫ e) := by
    let : ((ihom (U.obj D.op)).obj (essSmallSpaces.{u} : SSet.{u + 2})).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
    have hIso : IsIso (toFullVertexImage ι) := isIso_toFullVertexImage_ihom_fullSubcategory (U.obj D.op) _
    have hFFι : SimplicialMap.IsFullyFaithful ((ihom K).map ι) := by
      have hPost : (ihom K).map ι = (ihom K).map (toFullVertexImage ι) ≫
          (ihom K).map (fullVertexImage ι).ι := by
        rw [← Functor.map_comp, toFullVertexImage_ι]
      rw [hPost]
      let : IsIso ((ihom K).map (toFullVertexImage ι)) := inferInstance
      let : IsIso (toFullVertexImage ((ihom K).map (fullVertexImage ι).ι)) :=
        isIso_toFullVertexImage_ihom_fullSubcategory K _
      rw [← toFullVertexImage_ι ((ihom K).map (fullVertexImage ι).ι)]
      exact fullyFaithful_comp _ _
        (fullyFaithful_of_categorical _ (categoricalEquivalences.of_isIso _))
        (fullyFaithful_comp _ _
          (fullyFaithful_of_categorical _ (categoricalEquivalences.of_isIso _))
          (isFullyFaithful_fullSubcategory_ι _))
    obtain ⟨hFull⟩ := hFFι.ordinary
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h ⊢
    obtain ⟨iso⟩ := h
    have hsrc : (SSet.mapHomotopyCategory ((ihom K).map ι)).obj
        (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K _ (f ≫ e))) =
        SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K _ ((f ≫ e) ≫ ι)) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_post (f ≫ e) ι).symm
    have htgt : (SSet.mapHomotopyCategory ((ihom K).map ι)).obj
        (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K _ (g ≫ e))) =
        SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K _ ((g ≫ e) ≫ ι)) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_post (g ≫ e) ι).symm
    exact ⟨hFull.preimageIso (eqToIso hsrc ≪≫ iso ≪≫ eqToIso htgt.symm)⟩
  let : (U.obj ((ihom D.op).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
  let : ((ihom (U.obj D.op)).obj (essSmallSpaces.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨r, hr, _⟩ := (categoricalEquivalences_iff_exists_inverse e).1
    (categoricalEquivalences_presheavesValueLiftToEssSmall D)
  have hre : AreHomotopic (e ≫ r) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  have hf' : AreHomotopic f ((f ≫ e) ≫ r) := by
    rw [Category.assoc]
    exact (((hre.comp_left f).trans (by rw [Category.comp_id]; exact AreHomotopic.refl f)).symm)
  have hg' : AreHomotopic ((g ≫ e) ≫ r) g := by
    rw [Category.assoc]
    exact (hre.comp_left g).trans (by rw [Category.comp_id]; exact AreHomotopic.refl g)
  exact hf'.trans ((hι.comp_right r).trans hg')

/-- `SSet.uliftFunctor` reflects `AreHomotopic` into a quasicategory. -/
theorem areHomotopic_of_uliftFunctor_map {K C : SSet.{u}} [C.Quasicategory] {f g : K ⟶ C}
    (h : AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g)) :
    AreHomotopic f g := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  let : (U.obj coherentIso.{u}).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
  have hWC : IsWeaklyContractible (U.obj coherentIso.{u}) :=
    (isWeaklyContractible_ulift_iff coherentIso.{u}).2 coherentIso_isWeaklyContractible
  have hne : (ULift.up coherentIso.x₀ : (U.obj coherentIso.{u}) _⦋0⦌) ≠ ULift.up coherentIso.x₁ :=
    fun e ↦ coherentIso_x₀_ne_x₁ (ULift.up.inj e)
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom hWC hne _ _).1 h
  let H₀ : K ⊗ coherentIso.{u} ⟶ C :=
    fullyFaithfulSSetULift.preimage (inv (Functor.LaxMonoidal.μ U K coherentIso.{u}) ≫ H)
  have hH₀ : U.map H₀ = inv (Functor.LaxMonoidal.μ U K coherentIso.{u}) ≫ H :=
    fullyFaithfulSSetULift.map_preimage _
  apply (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).2
  refine ⟨H₀, ?_, ?_⟩
  · apply fullyFaithfulSSetULift.map_injective
    rw [U.map_comp, hH₀, ← Category.assoc]
    have hEnd : U.map (lift (𝟙 K) (SSet.const coherentIso.x₀)) ≫
        inv (Functor.LaxMonoidal.μ U K coherentIso.{u}) =
        lift (𝟙 (U.obj K)) (SSet.const (ULift.up coherentIso.x₀)) := by
      rw [IsIso.comp_inv_eq]
      exact ulift_lift_const coherentIso.x₀
    rw [hEnd, h₀]
  · apply fullyFaithfulSSetULift.map_injective
    rw [U.map_comp, hH₀, ← Category.assoc]
    have hEnd : U.map (lift (𝟙 K) (SSet.const coherentIso.x₁)) ≫
        inv (Functor.LaxMonoidal.μ U K coherentIso.{u}) =
        lift (𝟙 (U.obj K)) (SSet.const (ULift.up coherentIso.x₁)) := by
      rw [IsIso.comp_inv_eq]
      exact ulift_lift_const coherentIso.x₁
    rw [hEnd, h₁]

/-! ### Compatibility of `printedYonedaEmbedding` with `ulift` and `spacesValueUniverseLift` -/

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_rawKanLift_kanValueUniverseLift :
    AreHomotopic (liftedSimplicialNerveMap rawKanLift.{u})
      (liftedSimplicialNerveMap kanValueUniverseLift.{u}) := by
  refine areHomotopic_of_enrichedKanNatTrans rawKanLift.{u} kanValueUniverseLift.{u}
    (fun X ↦ (liftKanObjIso X).hom) ?_ ?_
  · intro X Y
    let X₀ := rawKanLift.{u}.obj X
    let Y₀ := rawKanLift.{u}.obj Y
    let X₁ := kanValueUniverseLift.{u}.obj X
    let Y₁ := kanValueUniverseLift.{u}.obj Y
    change (rawKanLift.{u}.map X Y ⊗ₘ eHomEquiv SSet.{u + 1} (liftKanObjIso Y).hom) ≫
        eComp SSet.{u + 1} X₀ Y₀ Y₁ =
      (β_ (X ⟶[SSet.{u + 1}] Y) (𝟙_ SSet.{u + 1})).hom ≫
        (eHomEquiv SSet.{u + 1} (liftKanObjIso X).hom ⊗ₘ
          (rawKanLift.{u}.map X Y ≫ (Iso.eHomCongr SSet.{u + 1} (liftKanObjIso X) (liftKanObjIso Y)).hom)) ≫
        eComp SSet.{u + 1} X₀ X₁ Y₁
    rw [RelativeNerve.kanComposition, RelativeNerve.kanComposition]
    apply uncurry_injective
    simp only [uncurry_natural_left]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, f, ⟨⟩⟩
    -- Directly evaluate both sides: `eHomCongr (liftKanObjIso X) (liftKanObjIso Y)` conjugates by `liftKanObjIso`.
    have hL1 := eval_curry (A := Y₀.obj) (K := 𝟙_ SSet.{u + 1}) (Y := Y₁.obj)
      ((ρ_ Y₀.obj).hom ≫ (liftKanObjIso Y).hom.hom) (d := d)
      (((ihom.ev X₀.obj).app Y₀.obj).app d ⟨h, (rawKanLift.{u}.map X Y).app d f⟩) PUnit.unit
    have hR1 := eval_curry (A := X₀.obj) (K := 𝟙_ SSet.{u + 1}) (Y := X₁.obj)
      ((ρ_ X₀.obj).hom ≫ (liftKanObjIso X).hom.hom) (d := d) h PUnit.unit
    -- `eHomCongr` is precomp by `(liftKanObjIso X).inv` and postcomp by `(liftKanObjIso Y).hom`.
    have hCongr : ∀ (g : ((ihom X₀.obj).obj Y₀.obj).obj d) (a : X₁.obj.obj d),
        ((ihom.ev X₁.obj).app Y₁.obj).app d
          ⟨a, ((Iso.eHomCongr SSet.{u + 1} (liftKanObjIso X) (liftKanObjIso Y)).hom).app d g⟩ =
        (liftKanObjIso Y).hom.hom.app d
          (((ihom.ev X₀.obj).app Y₀.obj).app d ⟨(liftKanObjIso X).inv.hom.app d a, g⟩) := by
      intro g a
      let eX := liftKanObjIso X
      let eY := liftKanObjIso Y
      have hEv := ConcreteCategory.congr_hom (NatTrans.congr_app
        (MonoidalClosed.whiskerLeft_curry_ihom_ev_app X₁.obj Y₁.obj
          ((eX.inv.hom ▷ _) ≫ (ihom.ev X₀.obj).app Y₀.obj ≫ eY.hom.hom)) d) ⟨a, g⟩
      -- Note `Iso.eHomCongr.hom` is `pre eX.inv ≫ post eY.hom`, whose uncurry is `(eX.inv ▷ _) ≫ ev ≫ eY.hom`.
      have hDef : (Iso.eHomCongr SSet.{u + 1} eX eY).hom =
          curry ((eX.inv.hom ▷ (ihom X₀.obj).obj Y₀.obj) ≫ (ihom.ev X₀.obj).app Y₀.obj ≫ eY.hom.hom) := by
        apply uncurry_injective
        rw [uncurry_curry]
        change uncurry ((eHomWhiskerLeft SSet.{u + 1} X₀ eY.hom) ≫
          (eHomWhiskerRight SSet.{u + 1} eX.inv Y₁)) = _
        rw [uncurry_natural_left]
        change (X₁.obj ◁ eHomWhiskerLeft SSet.{u + 1} X₀ eY.hom) ≫
          uncurry (curry ((eX.inv.hom ▷ _) ≫ (ihom.ev X₀.obj).app Y₁.obj)) = _
        rw [uncurry_curry, ← Category.assoc, whisker_exchange, Category.assoc]
        congr 1
      rw [hDef]
      exact hEv
    have hCancel : (liftKanObjIso X).inv.hom.app d ((liftKanObjIso X).hom.hom.app d h) = h := by
      have hid : (liftKanObjIso X).hom.hom ≫ (liftKanObjIso X).inv.hom = 𝟙 X₀.obj :=
        ((ObjectProperty.ι SSet.KanComplex.{u + 1}).mapIso (liftKanObjIso X)).hom_inv_id
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hid d) h
    have hLHS : ((ihom.ev Y₀.obj).app Y₁.obj).app d
        ⟨((ihom.ev X₀.obj).app Y₀.obj).app d ⟨h, (rawKanLift.{u}.map X Y).app d f⟩,
          (curry ((ρ_ Y₀.obj).hom ≫ (liftKanObjIso Y).hom.hom)).app d PUnit.unit⟩ =
        (liftKanObjIso Y).hom.hom.app d
          (((ihom.ev X₀.obj).app Y₀.obj).app d ⟨h, (rawKanLift.{u}.map X Y).app d f⟩) := hL1
    have hRHS : ((ihom.ev X₁.obj).app Y₁.obj).app d
        ⟨((ihom.ev X₀.obj).app X₁.obj).app d
            ⟨h, (curry ((ρ_ X₀.obj).hom ≫ (liftKanObjIso X).hom.hom)).app d PUnit.unit⟩,
          ((Iso.eHomCongr SSet.{u + 1} (liftKanObjIso X) (liftKanObjIso Y)).hom).app d
            ((rawKanLift.{u}.map X Y).app d f)⟩ =
        (liftKanObjIso Y).hom.hom.app d
          (((ihom.ev X₀.obj).app Y₀.obj).app d ⟨h, (rawKanLift.{u}.map X Y).app d f⟩) := by
      have hStep : ((ihom.ev X₁.obj).app Y₁.obj).app d
          ⟨((ihom.ev X₀.obj).app X₁.obj).app d
              ⟨h, (curry ((ρ_ X₀.obj).hom ≫ (liftKanObjIso X).hom.hom)).app d PUnit.unit⟩,
            ((Iso.eHomCongr SSet.{u + 1} (liftKanObjIso X) (liftKanObjIso Y)).hom).app d
              ((rawKanLift.{u}.map X Y).app d f)⟩ =
          ((ihom.ev X₁.obj).app Y₁.obj).app d
            ⟨(liftKanObjIso X).hom.hom.app d h,
              ((Iso.eHomCongr SSet.{u + 1} (liftKanObjIso X) (liftKanObjIso Y)).hom).app d
                ((rawKanLift.{u}.map X Y).app d f)⟩ :=
        congrArg (fun z ↦ ((ihom.ev X₁.obj).app Y₁.obj).app d ⟨z, _⟩) hR1
      rw [hStep, hCongr, hCancel]
    exact hLHS.trans hRHS.symm
  · intro X
    let e : (rawKanLift.{u}.obj X).obj ≅ (kanValueUniverseLift.{u}.obj X).obj :=
      (ObjectProperty.ι SSet.KanComplex.{u + 1}).mapIso (liftKanObjIso X)
    exact simplicialGeometricWeakEquivalences.of_isIso e.hom

private theorem ulift_μ_app (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{u + 1, u}).obj X).obj d)
    (y : ((SSet.uliftFunctor.{u + 1, u}).obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} X Y).app d (x, y) =
      ULift.up (x.down, y.down) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_fst L X Y) d) ⟨x, y⟩)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_snd L X Y) d) ⟨x, y⟩)

private theorem ulift_braiding_μ (X Y : SSet.{u}) :
    (β_ ((SSet.uliftFunctor.{u + 1, u}).obj X) ((SSet.uliftFunctor.{u + 1, u}).obj Y)).hom ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} Y X =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} X Y ≫
        (SSet.uliftFunctor.{u + 1, u}).map (β_ X Y).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} Y X).app d (y, x) =
    ULift.up ((β_ X Y).hom.app d ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} X Y).app d (x, y)).down)
  rw [ulift_μ_app, ulift_μ_app]
  rfl

private theorem eqToHom_prod_fst {X₁ X₂ Y₁ Y₂ : SSet.{u}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) :
    eqToHom (congrArg₂ (· ⊗ ·) hX hY) ≫ fst X₂ Y₂ = fst X₁ Y₁ ≫ eqToHom hX := by
  subst hX; subst hY; simp

private theorem eqToHom_prod_snd {X₁ X₂ Y₁ Y₂ : SSet.{u}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) :
    eqToHom (congrArg₂ (· ⊗ ·) hX hY) ≫ snd X₂ Y₂ = snd X₁ Y₁ ≫ eqToHom hY := by
  subst hX; subst hY; simp

set_option backward.isDefEq.respectTransparency false in
private def liftCoherentFunctor {A : SmallSimplicialCategory.{u}}
    {B₀ : SmallSimplicialCategory.{u}} (F : A ⟶ B₀) :
    EnrichedFunctor SSet.{u + 1} (TransportEnrichment SSet.uliftFunctor.{u + 1, u} A)
      (coherentYonedaLift B₀) where
  obj i := ULift.up (F.obj i)
  map i j := (SSet.uliftFunctor.{u + 1, u}).map (F.map i j)
  map_id i := by
    let i₀ : A := i
    change Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eId SSet.{u} i₀) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (F.map i₀ i₀) =
      Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eId SSet.{u} (F.obj i₀))
    rw [← Functor.map_comp, F.map_id]
  map_comp i j k := by
    let i₀ : A := i; let j₀ : A := j; let k₀ : A := k
    change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} _ _ ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} i₀ j₀ k₀)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (F.map i₀ k₀) =
      ((SSet.uliftFunctor.{u + 1, u}).map (F.map i₀ j₀) ⊗ₘ
          (SSet.uliftFunctor.{u + 1, u}).map (F.map j₀ k₀)) ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} _ _ ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} (F.obj i₀) (F.obj j₀) (F.obj k₀))
    rw [Category.assoc, ← Functor.map_comp, F.map_comp, Functor.map_comp,
      ← Functor.LaxMonoidal.μ_natural_assoc]

set_option backward.isDefEq.respectTransparency false in
private def liftCoherentOpFunctor {A : SmallSimplicialCategory.{u}}
    {B₀ : SmallSimplicialCategory.{u}} (F : A ⟶ NativeCoherentOpposite.O B₀) :
    EnrichedFunctor SSet.{u + 1} (TransportEnrichment SSet.uliftFunctor.{u + 1, u} A)
      (NativeCoherentOpposite.O (coherentYonedaLift B₀)) where
  obj i := op (ULift.up (F.obj i).unop)
  map i j := (SSet.uliftFunctor.{u + 1, u}).map (F.map i j)
  map_id i := by
    let i₀ : A := i
    change Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eId SSet.{u} i₀) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (F.map i₀ i₀) =
      Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eId SSet.{u} (F.obj i₀))
    rw [← Functor.map_comp, F.map_id]
  map_comp i j k := by
    let i₀ : A := i; let j₀ : A := j; let k₀ : A := k
    let L := SSet.uliftFunctor.{u + 1, u}
    have hF := F.map_comp i₀ j₀ k₀
    have hStep : Functor.LaxMonoidal.μ L (i₀ ⟶[SSet.{u}] j₀) (j₀ ⟶[SSet.{u}] k₀) ≫
        L.map (eComp SSet.{u} i₀ j₀ k₀ ≫ F.map i₀ k₀) =
        (L.map (F.map i₀ j₀) ⊗ₘ L.map (F.map j₀ k₀)) ≫
          Functor.LaxMonoidal.μ L (F.obj i₀ ⟶[SSet.{u}] F.obj j₀)
            (F.obj j₀ ⟶[SSet.{u}] F.obj k₀) ≫
          L.map (eComp SSet.{u} (F.obj i₀) (F.obj j₀) (F.obj k₀)) := by
      rw [hF, L.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]
    have hOppComp : eComp SSet.{u} (F.obj i₀) (F.obj j₀) (F.obj k₀) =
        (β_ (F.obj i₀ ⟶[SSet.{u}] F.obj j₀) (F.obj j₀ ⟶[SSet.{u}] F.obj k₀)).hom ≫
          eComp SSet.{u} (F.obj k₀).unop (F.obj j₀).unop (F.obj i₀).unop := rfl
    rw [hOppComp] at hStep
    rw [L.map_comp (β_ _ _).hom, ← Category.assoc (Functor.LaxMonoidal.μ L _ _),
      ← ulift_braiding_μ] at hStep
    change (Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u} i₀ j₀ k₀)) ≫ L.map (F.map i₀ k₀) = _
    rw [Category.assoc, ← L.map_comp]
    exact hStep.trans (by simp only [Category.assoc]; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem twoVariableHom_of_projections
    {A : SmallSimplicialCategory.{u}} {B₀ : SmallSimplicialCategory.{u}}
    (hB₀ : ∀ x y : B₀, (x ⟶[SSet.{u}] y).KanComplex)
    (F₁ : A ⟶ NativeCoherentOpposite.O B₀) (F₂ : A ⟶ B₀)
    (G : EnrichedFunctor SSet.{u + 1} (TransportEnrichment SSet.uliftFunctor.{u + 1, u} A)
      (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (coherentYonedaLift B₀))
        (coherentYonedaLift B₀)))
    (hG₁ : G.comp SSet.{u + 1} (SimplicialCategoryProduct.π₁ _ _) = liftCoherentOpFunctor F₁)
    (hG₂ : G.comp SSet.{u + 1} (SimplicialCategoryProduct.π₂ _ _) = liftCoherentFunctor F₂) :
    G.comp SSet.{u + 1}
        (coherentTwoVariableHom (coherentYonedaLift B₀)
          (fun a b ↦ (kanComplex_ulift_iff _).2 (hB₀ a.down b.down))) =
      (enrichedFunctorTransport SSet.uliftFunctor.{u + 1, u}
        ((SimplicialCategoryProduct.pair F₁ F₂).comp SSet.{u}
          (coherentTwoVariableHom B₀ hB₀))).comp SSet.{u + 1} rawKanLift.{u} := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let B₁ := coherentYonedaLift B₀
  have hB₁ : ∀ a b : B₁, (a ⟶[SSet.{u + 1}] b).KanComplex := fun a b ↦
    (kanComplex_ulift_iff _).2 (hB₀ a.down b.down)
  let pairL : EnrichedFunctor SSet.{u + 1} (TransportEnrichment L A)
      (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B₁) B₁) :=
    { obj := fun i ↦ (op (ULift.up (F₁.obj i).unop), ULift.up (F₂.obj i))
      map := fun i j ↦ CartesianMonoidalCategory.lift (L.map (F₁.map i j)) (L.map (F₂.map i j))
      map_id := fun i ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
          exact (liftCoherentOpFunctor F₁).map_id i
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
          exact (liftCoherentFunctor F₂).map_id i
      map_comp := fun i j k ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
          have h1 := (liftCoherentOpFunctor F₁).map_comp i j k
          refine h1.trans ?_
          rw [Category.assoc]
          change (L.map (F₁.map i j) ⊗ₘ L.map (F₁.map j k)) ≫ _ =
            (lift _ _ ⊗ₘ lift _ _) ≫
              (lift ((fst _ _ ⊗ₘ fst _ _) ≫ _) ((snd _ _ ⊗ₘ snd _ _) ≫ _) ≫ fst _ _)
          rw [CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            MonoidalCategory.tensorHom_comp_tensorHom,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
          have h2 := (liftCoherentFunctor F₂).map_comp i j k
          refine h2.trans ?_
          rw [Category.assoc]
          change (L.map (F₂.map i j) ⊗ₘ L.map (F₂.map j k)) ≫ _ =
            (lift _ _ ⊗ₘ lift _ _) ≫
              (lift ((fst _ _ ⊗ₘ fst _ _) ≫ _) ((snd _ _ ⊗ₘ snd _ _) ≫ _) ≫ snd _ _)
          rw [CartesianMonoidalCategory.lift_snd, ← Category.assoc,
            MonoidalCategory.tensorHom_comp_tensorHom,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
          rfl }
  have hGeq : G = pairL := by
    have hObj (i : TransportEnrichment L A) : G.obj i = pairL.obj i :=
      Prod.ext (congrArg (fun K ↦ K.obj i) hG₁) (congrArg (fun K ↦ K.obj i) hG₂)
    refine EnrichedFunctor.ext SSet.{u + 1} hObj fun i j ↦ ?_
    apply CartesianMonoidalCategory.hom_ext
    · have h1 := enrichedFunctor_map_eq hG₁ i j
      have hX : ((G.obj i).1 ⟶[SSet.{u + 1}] (G.obj j).1) =
          ((pairL.obj i).1 ⟶[SSet.{u + 1}] (pairL.obj j).1) :=
        congrArg₂ (fun (x y : NativeCoherentOpposite.O B₁) ↦ EnrichedCategory.Hom (V := SSet.{u + 1}) x y)
          (congrArg Prod.fst (hObj i)) (congrArg Prod.fst (hObj j))
      have hY : ((G.obj i).2 ⟶[SSet.{u + 1}] (G.obj j).2) =
          ((pairL.obj i).2 ⟶[SSet.{u + 1}] (pairL.obj j).2) :=
        congrArg₂ (fun (x y : B₁) ↦ EnrichedCategory.Hom (V := SSet.{u + 1}) x y)
          (congrArg Prod.snd (hObj i)) (congrArg Prod.snd (hObj j))
      have hfst := eqToHom_prod_fst hX hY
      rw [Category.assoc, hfst, ← Category.assoc]
      change (G.comp SSet.{u + 1} (SimplicialCategoryProduct.π₁ _ _)).map i j ≫ eqToHom _ = _
      rw [h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact (CartesianMonoidalCategory.lift_fst _ _).symm
    · have h2 := enrichedFunctor_map_eq hG₂ i j
      have hX : ((G.obj i).1 ⟶[SSet.{u + 1}] (G.obj j).1) =
          ((pairL.obj i).1 ⟶[SSet.{u + 1}] (pairL.obj j).1) :=
        congrArg₂ (fun (x y : NativeCoherentOpposite.O B₁) ↦ EnrichedCategory.Hom (V := SSet.{u + 1}) x y)
          (congrArg Prod.fst (hObj i)) (congrArg Prod.fst (hObj j))
      have hY : ((G.obj i).2 ⟶[SSet.{u + 1}] (G.obj j).2) =
          ((pairL.obj i).2 ⟶[SSet.{u + 1}] (pairL.obj j).2) :=
        congrArg₂ (fun (x y : B₁) ↦ EnrichedCategory.Hom (V := SSet.{u + 1}) x y)
          (congrArg Prod.snd (hObj i)) (congrArg Prod.snd (hObj j))
      have hsnd := eqToHom_prod_snd hX hY
      rw [Category.assoc, hsnd, ← Category.assoc]
      change (G.comp SSet.{u + 1} (SimplicialCategoryProduct.π₂ _ _)).map i j ≫ eqToHom _ = _
      rw [h2, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact (CartesianMonoidalCategory.lift_snd _ _).symm
  rw [hGeq]
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun i j ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  apply uncurry_injective
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  rintro ⟨h, t⟩
  change (uncurry (pairL.map i j ≫ (coherentTwoVariableHom B₁ hB₁).map _ _)).app k (h, t) =
    (uncurry (L.map ((SimplicialCategoryProduct.pair F₁ F₂).map i j ≫
      (coherentTwoVariableHom B₀ hB₀).map _ _) ≫
        simplicialULiftExpComparison _ _)).app k (h, t)
  rw [uncurry_natural_left, uncurry_map_simplicialULiftExpComparison, uncurry_natural_left]
  simp only [coherentTwoVariableHom, uncurry_curry]
  change (homAction (pairL.obj i) (pairL.obj j)).app k
      (h, (pairL.map i j).app k t) =
    ULift.up ((homValue B₀ ((SimplicialCategoryProduct.pair F₁ F₂).obj i) ◁
      (SimplicialCategoryProduct.pair F₁ F₂).map i j ≫
      homAction ((SimplicialCategoryProduct.pair F₁ F₂).obj i)
        ((SimplicialCategoryProduct.pair F₁ F₂).obj j)).app k
      ((Functor.LaxMonoidal.μ L _ _).app k (h, t)).down)
  rw [ulift_μ_app]
  have hPairApp : (pairL.map i j).app k t =
      (ULift.up ((F₁.map i j).app k t.down), ULift.up ((F₂.map i j).app k t.down)) := by
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst (L.map (F₁.map i j)) (L.map (F₂.map i j))) k) t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd (L.map (F₁.map i j)) (L.map (F₂.map i j))) k) t
  rw [hPairApp]
  change ULift.up ((eComp SSet.{u} (F₁.obj j).unop (F₁.obj i).unop (F₂.obj j)).app k
      ((Functor.LaxMonoidal.μ L _ _).app k
        (ULift.up ((F₁.map i j).app k t.down),
          ULift.up ((eComp SSet.{u} (F₁.obj i).unop (F₂.obj i) (F₂.obj j)).app k
            ((Functor.LaxMonoidal.μ L _ _).app k (h, ULift.up ((F₂.map i j).app k t.down))).down))).down) =
    ULift.up ((eComp SSet.{u} (F₁.obj j).unop (F₁.obj i).unop (F₂.obj j)).app k
      ((F₁.map i j).app k t.down,
        (eComp SSet.{u} (F₁.obj i).unop (F₂.obj i) (F₂.obj j)).app k
          (h.down, (F₂.map i j).app k t.down)))
  rw [ulift_μ_app, ulift_μ_app]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Enlarging the universe of a small simplicial set `C : SSet.{u}` makes its
large Yoneda embedding homotopic to the value-universe lift of its small Yoneda
embedding. -/
theorem areHomotopic_printedYonedaEmbedding_ulift (C : SSet.{u}) [C.Quasicategory] :
    AreHomotopic (printedYonedaEmbedding ((SSet.uliftFunctor.{u + 1, u}).obj C))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (printedYonedaEmbedding C) ≫
        presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let N₀ := simplicialNerveFunctor.{u}
  let N₁ := simplicialNerveFunctor.{u + 1}
  let B₀ := realizationSingularCategory C
  let B₁ := coherentYonedaLift B₀
  have hB₁ : ∀ a b : B₁, (a ⟶[SSet.{u + 1}] b).KanComplex := fun a b ↦
    (kanComplex_ulift_iff _).2 (rsKan C a.down b.down)
  let u₀ : L.obj C ⟶ N₁.obj B₁ :=
    L.map (topUnit C) ≫ (coherentYonedaLiftNerveIso B₀).hom
  let Φ : coherentRealization.{u + 1}.obj (L.obj C) ⟶ B₁ :=
    (coherentRealizationAdjunction.{u + 1}.homEquiv (L.obj C) B₁).symm u₀
  have hΦ : coherentRealizationAdjunction.{u + 1}.unit.app (L.obj C) ≫ N₁.map Φ = u₀ :=
    (coherentRealizationAdjunction.{u + 1}.homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  let E : SmallSimplicialCategory.{u + 1} :=
    cgSingularEnrichmentFunctor.{u + 1}.obj (cgRealizationEnrichmentFunctor.{u + 1}.obj B₁)
  have hE : ∀ a b : E, (a ⟶[SSet.{u + 1}] b).KanComplex := fun a b ↦
    singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.{u + 1}.obj B₁) a b
  let Ψ : realizationSingularCategory (L.obj C) ⟶ E :=
    cgSingularEnrichmentFunctor.{u + 1}.map (cgRealizationEnrichmentFunctor.{u + 1}.map Φ)
  let ι : B₁ ⟶ E := cgEnrichmentAdjunction.{u + 1}.unit.app B₁
  have hCospan : topUnit (L.obj C) ≫ N₁.map Ψ = u₀ ≫ N₁.map ι := by
    have hnat : rsUnit (L.obj C) ≫ Ψ = Φ ≫ ι :=
      (cgEnrichmentAdjunction.{u + 1}.unit.naturality Φ).symm
    rw [topologicalUnit_eq (L.obj C), Category.assoc, ← N₁.map_comp, hnat,
      N₁.map_comp, ← Category.assoc, hΦ]
  have hιGeom : ∀ a b : B₁, simplicialGeometricWeakEquivalences (ι.map a b) := fun a b ↦
    cgGeometricRealization_unit_weakEquivalence (a ⟶[SSet.{u + 1}] b)
  have hΨGeom : ∀ a b : realizationSingularCategory (L.obj C),
      simplicialGeometricWeakEquivalences (Ψ.map a b) := by
    let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    let : (N₁.obj (realizationSingularCategory (L.obj C))).Quasicategory :=
      nerve_quasicategory_of_locallyKan _ (rsKan (L.obj C))
    let : (N₁.obj B₁).Quasicategory := nerve_quasicategory_of_locallyKan B₁ hB₁
    let : (N₁.obj E).Quasicategory := nerve_quasicategory_of_locallyKan E hE
    have hu₀ : categoricalEquivalences u₀ :=
      categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map
          (topologicalCoherentRealizationUnit_isCategoricalEquivalence C).categoricalEquivalences)
        (categoricalEquivalences.of_isIso _)
    have hιFF : ∀ x y : B₁, simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N₁.map ι)
          ((coherentNerveVertexEquiv B₁).symm x) ((coherentNerveVertexEquiv B₁).symm y)) := fun x y ↦
      (geometric_bookRightMappingSpaceMap_iff_shared _ _ _).1
        ((geometric_enrichedMap_iff_rightMappingSpaceMap hB₁ hE ι x y).1 (hιGeom x y))
    have hTop : categoricalEquivalences (topUnit (L.obj C)) :=
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence (L.obj C)).categoricalEquivalences
    intro x y
    obtain ⟨a, ha⟩ := topUnit_surjective_vertices (L.obj C) x
    obtain ⟨b, hb⟩ := topUnit_surjective_vertices (L.obj C) y
    rw [geometric_enrichedMap_iff_rightMappingSpaceMap (rsKan (L.obj C)) hE Ψ x y,
      geometric_bookRightMappingSpaceMap_iff_shared, ← ha, ← hb]
    have : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    have hMapTop : simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit (L.obj C)) a b) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hTop).2 a b)
    have hMapu₀ : simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap u₀ a b) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hu₀).2 a b)
    have hMapι : simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N₁.map ι)
          (u₀.app (op ⦋0⦌) a) (u₀.app (op ⦋0⦌) b)) := by
      obtain ⟨x', hx'⟩ := (coherentNerveVertexEquiv B₁).symm.surjective (u₀.app (op ⦋0⦌) a)
      obtain ⟨y', hy'⟩ := (coherentNerveVertexEquiv B₁).symm.surjective (u₀.app (op ⦋0⦌) b)
      rw [← hx', ← hy']
      exact hιFF x' y'
    exact geometric_of_cospan_eq hCospan a b hMapTop hMapu₀ hMapι
  -- Construct `baseB₁ : (L.obj C).op ⊗ L.obj C ⟶ N₁.obj (O B₁ × B₁)` via the product limit of `N₁`.
  let prodB₁ := SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B₁) B₁
  let prodE := SimplicialCategoryProduct.obj (NativeCoherentOpposite.O E) E
  let hLimB₁ : IsLimit (BinaryFan.mk
      (N₁.map (SimplicialCategoryProduct.π₁ (NativeCoherentOpposite.O B₁) B₁))
      (N₁.map (SimplicialCategoryProduct.π₂ (NativeCoherentOpposite.O B₁) B₁))) :=
    letI : PreservesLimits N₁ := coherentRealizationAdjunction.{u + 1}.rightAdjoint_preservesLimits
    mapIsLimitOfPreservesOfIsLimit N₁ _ _ (SimplicialCategoryProduct.isLimit _ _)
  let baseB₁ : (L.obj C).op ⊗ L.obj C ⟶ N₁.obj prodB₁ :=
    hLimB₁.lift (BinaryFan.mk
      (fst (L.obj C).op (L.obj C) ≫ opFunctor.map u₀ ≫ (reversedNerveIso B₁).hom)
      (snd (L.obj C).op (L.obj C) ≫ u₀))
  have hbaseB₁_π₁ : baseB₁ ≫ N₁.map (SimplicialCategoryProduct.π₁ _ _) =
      fst (L.obj C).op (L.obj C) ≫ opFunctor.map u₀ ≫ (reversedNerveIso B₁).hom :=
    hLimB₁.fac _ ⟨WalkingPair.left⟩
  have hbaseB₁_π₂ : baseB₁ ≫ N₁.map (SimplicialCategoryProduct.π₂ _ _) =
      snd (L.obj C).op (L.obj C) ≫ u₀ :=
    hLimB₁.fac _ ⟨WalkingPair.right⟩
  have hSameE : twoVarBase (L.obj C) ≫
      N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom Ψ) Ψ) =
      baseB₁ ≫ N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ι) ι) := by
    refine nerve_product_ext ?_ ?_
    · calc
        (twoVarBase (L.obj C) ≫ N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom Ψ) Ψ)) ≫
            N₁.map (SimplicialCategoryProduct.π₁ _ _)
          = (twoVarBase (L.obj C) ≫ N₁.map (SimplicialCategoryProduct.π₁ _ _)) ≫
              N₁.map (NativeCoherentOpposite.opHom Ψ) := by
              rw [Category.assoc, ← N₁.map_comp, SimplicialCategoryProduct.map_π₁, N₁.map_comp, ← Category.assoc]
        _ = fst (L.obj C).op (L.obj C) ≫
              (opFunctor.map (topUnit (L.obj C)) ≫
                (reversedNerveIso (realizationSingularCategory (L.obj C))).hom) ≫
              N₁.map (NativeCoherentOpposite.opHom Ψ) := by
              rw [twoVarBase_π₁ (L.obj C), Category.assoc, Category.assoc]
        _ = fst (L.obj C).op (L.obj C) ≫
              opFunctor.map (topUnit (L.obj C) ≫ N₁.map Ψ) ≫ (reversedNerveIso E).hom := by
              rw [Category.assoc (opFunctor.map _), ← reverseNerve_naturality Ψ,
                ← Category.assoc (opFunctor.map _), ← opFunctor.map_comp]
        _ = fst (L.obj C).op (L.obj C) ≫
              (opFunctor.map u₀ ≫ (reversedNerveIso B₁).hom) ≫
              N₁.map (NativeCoherentOpposite.opHom ι) := by
              rw [hCospan, opFunctor.map_comp, Category.assoc, reverseNerve_naturality ι]
              simp only [Category.assoc]
              rfl
        _ = (baseB₁ ≫ N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ι) ι)) ≫
              N₁.map (SimplicialCategoryProduct.π₁ _ _) := by
              rw [Category.assoc baseB₁, ← N₁.map_comp, SimplicialCategoryProduct.map_π₁, N₁.map_comp,
                ← Category.assoc baseB₁, hbaseB₁_π₁]
              simp only [Category.assoc]
    · calc
        (twoVarBase (L.obj C) ≫ N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom Ψ) Ψ)) ≫
            N₁.map (SimplicialCategoryProduct.π₂ _ _)
          = (twoVarBase (L.obj C) ≫ N₁.map (SimplicialCategoryProduct.π₂ _ _)) ≫ N₁.map Ψ := by
              rw [Category.assoc, ← N₁.map_comp, SimplicialCategoryProduct.map_π₂, N₁.map_comp, ← Category.assoc]
        _ = snd (L.obj C).op (L.obj C) ≫ (topUnit (L.obj C) ≫ N₁.map Ψ) := by
              rw [twoVarBase_π₂ (L.obj C), Category.assoc]
        _ = snd (L.obj C).op (L.obj C) ≫ (u₀ ≫ N₁.map ι) := by rw [hCospan]
        _ = (baseB₁ ≫ N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ι) ι)) ≫
              N₁.map (SimplicialCategoryProduct.π₂ _ _) := by
              rw [Category.assoc baseB₁, ← N₁.map_comp, SimplicialCategoryProduct.map_π₂, N₁.map_comp,
                ← Category.assoc baseB₁, hbaseB₁_π₂]
              simp only [Category.assoc]
  -- Step 1: `printedYonedaMap (L.obj C)` is homotopic to `U.map baseB₁ ≫ lifted(twoVarHom B₁)`.
  have hStep1 : AreHomotopic (printedYonedaMap (L.obj C))
      (U.map baseB₁ ≫ liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁)) := by
    have hA : AreHomotopic (printedYonedaMap (L.obj C))
        (U.map (twoVarBase (L.obj C)) ≫
          liftedSimplicialNerveMap (pulledTwoVariableHom hE Ψ)) := by
      rw [printedYonedaMap_eq_twoVarBase (L.obj C)]
      exact (areHomotopic_twoVariableHom (rsKan (L.obj C)) hE Ψ hΨGeom).comp_left _
    have hB : AreHomotopic
        (U.map baseB₁ ≫ liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁))
        (U.map baseB₁ ≫ liftedSimplicialNerveMap (pulledTwoVariableHom hE ι)) :=
      (areHomotopic_twoVariableHom hB₁ hE ι hιGeom).comp_left _
    have hEqMid : U.map (twoVarBase (L.obj C)) ≫
        liftedSimplicialNerveMap (pulledTwoVariableHom hE Ψ) =
        U.map baseB₁ ≫ liftedSimplicialNerveMap (pulledTwoVariableHom hE ι) := by
      have h1 : U.map (twoVarBase (L.obj C)) ≫
          liftedSimplicialNerveMap (pulledTwoVariableHom hE Ψ) =
          U.map (twoVarBase (L.obj C) ≫
            N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom Ψ) Ψ)) ≫
          liftedSimplicialNerveMap (coherentTwoVariableHom E hE) := by
        rw [U.map_comp, Category.assoc]; rfl
      have h2 : U.map baseB₁ ≫ liftedSimplicialNerveMap (pulledTwoVariableHom hE ι) =
          U.map (baseB₁ ≫
            N₁.map (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ι) ι)) ≫
          liftedSimplicialNerveMap (coherentTwoVariableHom E hE) := by
        rw [U.map_comp, Category.assoc]; rfl
      rw [h1, h2, hSameE]
    exact hA.trans (hEqMid ▸ hB.symm)
  -- Step 2: `U.map baseB₁ ≫ lifted(twoVarHom B₁)` equals the `rawKanLift` of `printedYonedaMap C`.
  have hStep2 : U.map baseB₁ ≫ liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁) =
      U.map (Functor.LaxMonoidal.μ L C.op C ≫ printedYonedaMap C ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv) ≫
        liftedSimplicialNerveMap rawKanLift.{u} := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    obtain ⟨⟨a, b⟩⟩ := s
    -- Compare both enriched functors `cosimplicialThickening.{u + 1}.obj d.unop ⟶ KanCat.{u + 1}`
    -- by transporting along `ordinalPrecomp` (precomposition with `uliftOrdinalEnrichedFunctor`).
    have hEqComp :
        (baseB₁.app d (a, b)).comp SSet.{u + 1} (coherentTwoVariableHom B₁ hB₁) =
        ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app d
          ((printedYonedaMap C).app d (ULift.up (a.down, b.down)))).comp SSet.{u + 1} rawKanLift.{u} := by
      -- Identify both sides after precomposing with `uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len`.
      let eOrd := uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len
      let preE := EnrichedFunctor.precompEquiv (C := KanCat.{u + 1}) eOrd (ordinalComparison.{u} d.unop)
        (fun _ ↦ rfl) (fun x y ↦ by
          change IsIso (SimplicialThickening.uliftOrdinalHomIso.{u, u + 1} d.unop.len x.as.down y.as.down).hom
          infer_instance)
      apply preE.injective
      simp only [preE, EnrichedFunctor.precompEquiv_apply]
      rw [← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.comp_assoc]
      -- Compute the RHS: `eOrd ≫ (simplicialNerveEnrichmentULiftIso.inv s) = enrichedFunctorTransport L s`.
      have hRHS_base : eOrd.comp SSet.{u + 1}
          ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app d
            ((printedYonedaMap C).app d (ULift.up (a.down, b.down)))) =
          enrichedFunctorTransport L ((printedYonedaMap C).app d (ULift.up (a.down, b.down))) := by
        have hs := nerveSimplexEquiv_transport (C := KanCat.{u}) d
          ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app d
            ((printedYonedaMap C).app d (ULift.up (a.down, b.down))))
        have hInv : (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom.app d
            ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app d
              ((printedYonedaMap C).app d (ULift.up (a.down, b.down)))) =
            (printedYonedaMap C).app d (ULift.up (a.down, b.down)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv_hom_id d) _
        exact hs.symm.trans (congrArg (enrichedFunctorTransport L) hInv)
      rw [hRHS_base]
      -- Identify both projections of `eOrd ≫ baseB₁ (a, b)` with `liftCoherentOpFunctor F₁` and `liftCoherentFunctor F₂`.
      let F₁ := (opFunctor.map (topUnit C) ≫ (reversedNerveIso B₀).hom).app d a.down
      let F₂ := (topUnit C).app d b.down
      have hπ₂_eq : (baseB₁.app d (a, b)).comp SSet.{u + 1} (SimplicialCategoryProduct.π₂ _ _) =
          (coherentYonedaLiftNerveIso B₀).hom.app d (ULift.up F₂) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hbaseB₁_π₂ d) ⟨a, b⟩
      have hπ₂_pre := nerveSimplexEquiv_precomp B₀ d (ULift.up F₂)
      simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at hπ₂_pre
      have hπ₂_lift : eOrd.comp SSet.{u + 1}
          ((coherentYonedaLiftNerveIso B₀).hom.app d (ULift.up F₂)) =
          liftCoherentFunctor F₂ := by
        refine EnrichedFunctor.ext SSet.{u + 1}
          (fun i ↦ congrArg (fun (K : EnrichedFunctor SSet.{u + 1} _ B₁) ↦ K.obj i) hπ₂_pre)
          (fun i j ↦ ?_)
        have hM := enrichedFunctor_map_eq (B := B₁) hπ₂_pre i j
        refine (congrArg (· ≫ eqToHom _) hM).trans ?_
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rfl
      have hπ₂ : (eOrd.comp SSet.{u + 1} (baseB₁.app d (a, b))).comp SSet.{u + 1}
          (SimplicialCategoryProduct.π₂ _ _) = liftCoherentFunctor F₂ :=
        (EnrichedFunctor.comp_assoc eOrd (baseB₁.app d (a, b))
          (SimplicialCategoryProduct.π₂ (NativeCoherentOpposite.O B₁) B₁)).trans
          ((congrArg (eOrd.comp SSet.{u + 1}) hπ₂_eq).trans hπ₂_lift)
      have hπ₁_eq : (baseB₁.app d (a, b)).comp SSet.{u + 1} (SimplicialCategoryProduct.π₁ _ _) =
          (reversedNerveIso B₁).hom.app d (opObjEquiv.symm
            ((coherentYonedaLiftNerveIso B₀).hom.app d
              (ULift.up ((topUnit C).app d (opObjEquiv a.down))))) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hbaseB₁_π₁ d) ⟨a, b⟩
      have hπ₁_pre := nerveSimplexEquiv_precomp B₀ d (ULift.up ((topUnit C).app d (opObjEquiv a.down)))
      simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at hπ₁_pre
      have hπ₁_lift : eOrd.comp SSet.{u + 1}
          ((coherentYonedaLiftNerveIso B₀).hom.app d
            (ULift.up ((topUnit C).app d (opObjEquiv a.down)))) =
          liftCoherentFunctor ((topUnit C).app d (opObjEquiv a.down)) := by
        refine EnrichedFunctor.ext SSet.{u + 1}
          (fun i ↦ congrArg (fun (K : EnrichedFunctor SSet.{u + 1} _ B₁) ↦ K.obj i) hπ₁_pre)
          (fun i j ↦ ?_)
        have hM := enrichedFunctor_map_eq (B := B₁) hπ₁_pre i j
        refine (congrArg (· ≫ eqToHom _) hM).trans ?_
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rfl
      have hπ₁ : (eOrd.comp SSet.{u + 1} (baseB₁.app d (a, b))).comp SSet.{u + 1}
          (SimplicialCategoryProduct.π₁ _ _) = liftCoherentOpFunctor F₁ := by
        rw [EnrichedFunctor.comp_assoc, hπ₁_eq]
        change eOrd.comp SSet.{u + 1}
            ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u + 1}
              (enrichedOppositeFunctor ((coherentYonedaLiftNerveIso B₀).hom.app d
                (ULift.up ((topUnit C).app d (opObjEquiv a.down)))))) = _
        rw [← EnrichedFunctor.comp_assoc, liftOrdinalEnrichedFunctor_reverse.{u} d.unop,
          EnrichedFunctor.comp_assoc, EnrichedFunctor.comp_assoc]
        have hOpp : (enrichedOppositeFunctor eOrd).comp SSet.{u + 1}
            (enrichedOppositeFunctor ((coherentYonedaLiftNerveIso B₀).hom.app d
              (ULift.up ((topUnit C).app d (opObjEquiv a.down))))) =
            enrichedOppositeFunctor (liftCoherentFunctor ((topUnit C).app d (opObjEquiv a.down))) :=
          congrArg enrichedOppositeFunctor hπ₁_lift
        rw [hOpp]
        refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun i j ↦ ?_
        rw [eqToHom_refl, Category.comp_id]
        change L.map ((NativeCoherentOpposite.revForward d.unop).map i j) ≫
            𝟙 _ ≫ L.map (((topUnit C).app d (opObjEquiv a.down)).map _ _) =
          L.map (F₁.map i j)
        rw [Category.id_comp, ← L.map_comp]
        rfl
      rw [printedYonedaMap_simplex C d (a.down, b.down)]
      exact twoVariableHom_of_projections (rsKan C) F₁ F₂
        (eOrd.comp SSet.{u + 1} (baseB₁.app d (a, b))) hπ₁ hπ₂
    have hμ : (Functor.LaxMonoidal.μ L C.op C).app d ⟨a, b⟩ = ULift.up (a.down, b.down) := by
      apply ULift.ext
      apply Prod.ext
      · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Functor.Monoidal.μ_fst L C.op C) d) ⟨a, b⟩)
      · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Functor.Monoidal.μ_snd L C.op C) d) ⟨a, b⟩)
    change (baseB₁.app d (a, b)).comp SSet.{u + 1} (coherentTwoVariableHom B₁ hB₁) =
      ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app d
        ((printedYonedaMap C).app d ((Functor.LaxMonoidal.μ L C.op C).app d ⟨a, b⟩))).comp
          SSet.{u + 1} rawKanLift.{u}
    rw [hμ]
    exact hEqComp
  -- Step 3: combine Steps 1, 2 and `areHomotopic_rawKanLift_kanValueUniverseLift` to get the uncurried homotopy.
  have hUncurried : AreHomotopic (printedYonedaMap (L.obj C))
      (U.map (Functor.LaxMonoidal.μ L C.op C ≫ printedYonedaMap C) ≫ spacesValueUniverseLift.{u}) := by
    refine hStep1.trans (hStep2 ▸ ?_)
    have hRaw := areHomotopic_rawKanLift_kanValueUniverseLift.{u}.comp_left
      (U.map (Functor.LaxMonoidal.μ L C.op C ≫ printedYonedaMap C ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv))
    simpa only [spacesValueUniverseLift, Functor.map_comp, Category.assoc] using hRaw
  -- Step 4: curry the uncurried homotopy using `coherentIso`.
  let : coherentIso.{u + 2}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hUncurried
  apply (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
  refine ⟨curry ((α_ (U.obj (L.obj C).op) (U.obj (L.obj C)) coherentIso.{u + 2}).inv ≫
    (Functor.LaxMonoidal.μ U (L.obj C).op (L.obj C) ▷ coherentIso.{u + 2}) ≫ H), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h : ((U.obj (L.obj C).op ◁ endpoint (U.obj (L.obj C)) coherentIso.x₀) ≫
        (α_ (U.obj (L.obj C).op) (U.obj (L.obj C)) coherentIso.{u + 2}).inv) ≫
        (Functor.LaxMonoidal.μ U (L.obj C).op (L.obj C) ▷ coherentIso.{u + 2}) =
        Functor.LaxMonoidal.μ U (L.obj C).op (L.obj C) ≫
          endpoint (U.obj ((L.obj C).op ⊗ L.obj C)) coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, h₀]
    unfold printedYonedaEmbedding
    rw [uncurry_curry]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h : ((U.obj (L.obj C).op ◁ endpoint (U.obj (L.obj C)) coherentIso.x₁) ≫
        (α_ (U.obj (L.obj C).op) (U.obj (L.obj C)) coherentIso.{u + 2}).inv) ≫
        (Functor.LaxMonoidal.μ U (L.obj C).op (L.obj C) ▷ coherentIso.{u + 2}) =
        Functor.LaxMonoidal.μ U (L.obj C).op (L.obj C) ≫
          endpoint (U.obj ((L.obj C).op ⊗ L.obj C)) coherentIso.x₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, h₁]
    unfold presheavesValueLift printedYonedaEmbedding
    change Functor.LaxMonoidal.μ U (L.obj C).op (L.obj C) ≫
        U.map (Functor.LaxMonoidal.μ L C.op C ≫ printedYonedaMap C) ≫ spacesValueUniverseLift.{u} =
      uncurry ((U.map (curry (Functor.LaxMonoidal.μ L C.op C ≫ printedYonedaMap C)) ≫
          simplicialULiftExpComparison.{u + 1, u + 2} (L.obj C).op spaces.{u}) ≫
        (ihom (U.obj (L.obj C).op)).map spacesValueUniverseLift.{u})
    rw [uncurry_natural_right,
      uncurry_map_simplicialULiftExpComparison (X := (L.obj C).op) (Y := spaces.{u})
        (curry (Functor.LaxMonoidal.μ L C.op C ≫ printedYonedaMap C)),
      uncurry_curry]
    simp only [Functor.map_comp, Category.assoc]
    rfl

/-! ### Locally small Yoneda embedding -/

/-- Predicate characterizing a locally small Yoneda embedding `j' : D ⟶ Fun(Dᵒᵖ, S)`
for a large quasicategory `D : SSet.{u + 1}`: enlarging its space values recovers
the printed Yoneda embedding `printedYonedaEmbedding D` up to homotopy. -/
@[expose] def IsLocallySmallYonedaEmbedding (D : SSet.{u + 1})
    (j' : D ⟶ (ihom D.op).obj spaces.{u}) : Prop :=
  AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map j' ≫ presheavesValueLift D)
    (printedYonedaEmbedding D)

set_option backward.isDefEq.respectTransparency false in
/-- For any locally `u`-small quasicategory `D : SSet.{u + 1}`, the large Yoneda
embedding factors strictly through the full subcategory of essentially `u`-small
spaces. -/
private theorem printedYonedaEmbedding_factors_essSmallSpaces (D : SSet.{u + 1}) [D.Quasicategory]
    (hD : ∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    ∃ jEss : (SSet.uliftFunctor.{u + 2, u + 1}).obj D ⟶
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.op)).obj (essSmallSpaces.{u} : SSet.{u + 2}),
      jEss ≫ (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.op)).map essSmallSpaces.{u}.ι =
        printedYonedaEmbedding D := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have hRange : Subcomplex.range (uncurry (printedYonedaEmbedding D)) ≤ essSmallSpaces.{u} := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨a, b⟩
    let x : D _⦋0⦌ := opObjEquiv a.down
    let y : D _⦋0⦌ := b.down
    have ha : a = printedYonedaEvaluationVertex x := by
      apply ULift.ext
      exact (Equiv.symm_apply_apply opObjEquiv a.down).symm
    have hVal : (uncurry (printedYonedaEmbedding D)).app (op ⦋0⦌) (a, b) =
        (printedYonedaPresheaf y).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) := by
      rw [ha]
      exact uncurry_eval_at_vertex (printedYonedaEmbedding D) (printedYonedaEvaluationVertex x) b
    change IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv ((uncurry (printedYonedaEmbedding D)).app (op ⦋0⦌) (a, b))).obj
    rw [hVal, printedYonedaPresheaf_vertex]
    -- `Hom_{RS(D)}(x, y)` is geometrically weakly equivalent to `rightMappingSpace x y`.
    let CD := realizationSingularCategory D
    let : (simplicialNerveFunctor.obj CD).Quasicategory :=
      nerve_quasicategory_of_locallyKan CD (rsKan D)
    have hTop : categoricalEquivalences (topUnit D) :=
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence D).categoricalEquivalences
    have hHomGeom : simplicialGeometricWeakEquivalences
        (coherentHomToRightMapping (printedYonedaObject x) (printedYonedaObject y)) :=
      coherentHomToRightMapping_geometric _ _ (rsKan D _ _)
    have hTopMap : simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (topUnit D) x y) := by
      rw [geometric_bookRightMappingSpaceMap_iff_shared]
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hTop).2 x y)
    have hx : (topUnit D).app (op ⦋0⦌) x =
        (coherentNerveVertexEquiv CD).symm (printedYonedaObject x) := by
      apply (coherentNerveVertexEquiv CD).injective
      rw [Equiv.apply_symm_apply]
      exact printedYonedaObject_unit x
    have hy : (topUnit D).app (op ⦋0⦌) y =
        (coherentNerveVertexEquiv CD).symm (printedYonedaObject y) := by
      apply (coherentNerveVertexEquiv CD).injective
      rw [Equiv.apply_symm_apply]
      exact printedYonedaObject_unit y
    -- Both `Hom_{RS(D)}(x, y)` and `rightMappingSpace x y` are Kan complexes with a
    -- cospan of geometric weak equivalences into `rightMappingSpace ((topUnit D) x) ((topUnit D) y)`.
    let M : SSet.{u + 1} := (printedYonedaObject x ⟶[SSet.{u + 1}] printedYonedaObject y)
    let : M.KanComplex := rsKan D _ _
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace ((topUnit D).app (op ⦋0⦌) x) ((topUnit D).app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let m : M ⟶ rightMappingSpace ((topUnit D).app (op ⦋0⦌) x) ((topUnit D).app (op ⦋0⦌) y) :=
      coherentHomToRightMapping (printedYonedaObject x) (printedYonedaObject y) ≫
        eqToHom (by rw [hx, hy])
    have hm : simplicialGeometricWeakEquivalences m :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ hHomGeom
        (simplicialGeometricWeakEquivalences.of_isIso _)
    obtain ⟨mInv, hmL, hmR⟩ := (geometricEquivalence_iff_homotopyInverse m).1 hm
    have hmInv : simplicialGeometricWeakEquivalences mInv :=
      (geometricEquivalence_iff_homotopyInverse mInv).2 ⟨m, hmR, hmL⟩
    obtain ⟨K, hKsmall, hKkan, g, hg⟩ := hD x y
    exact ⟨K, hKsmall, hKkan, g ≫ rightMappingSpaceMap (topUnit D) x y ≫ mInv,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hTopMap hmInv)⟩
  refine ⟨curry (Subcomplex.lift (uncurry (printedYonedaEmbedding D)) hRange), ?_⟩
  rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]

/-- Canonical locally small Yoneda embedding `j' : D ⟶ Fun(Dᵒᵖ, S)` for any
locally `u`-small quasicategory `D : SSet.{u + 1}`. -/
def locallySmallYonedaEmbedding (D : SSet.{u + 1}) [D.Quasicategory]
    (hD : ∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    D ⟶ (ihom D.op).obj spaces.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let e := simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
    (ihom (U.obj D.op)).map spacesValueUniverseLiftToEssSmall.{u}
  let : (U.obj ((ihom D.op).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
  let : ((ihom (U.obj D.op)).obj (essSmallSpaces.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let r := ((categoricalEquivalences_iff_exists_inverse e).1
    (categoricalEquivalences_presheavesValueLiftToEssSmall D)).choose
  let jEss := (printedYonedaEmbedding_factors_essSmallSpaces D hD).choose
  exact fullyFaithfulSSetULift.preimage (jEss ≫ r)

/-- `locallySmallYonedaEmbedding D hD` satisfies `IsLocallySmallYonedaEmbedding D`. -/
theorem isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding (D : SSet.{u + 1})
    [D.Quasicategory]
    (hD : ∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    IsLocallySmallYonedaEmbedding D (locallySmallYonedaEmbedding D hD) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let e := simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
    (ihom (U.obj D.op)).map spacesValueUniverseLiftToEssSmall.{u}
  let ι := (ihom (U.obj D.op)).map essSmallSpaces.{u}.ι
  let : (U.obj ((ihom D.op).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
  let : ((ihom (U.obj D.op)).obj (essSmallSpaces.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let hrSpec := ((categoricalEquivalences_iff_exists_inverse e).1
    (categoricalEquivalences_presheavesValueLiftToEssSmall D)).choose_spec
  let r := ((categoricalEquivalences_iff_exists_inverse e).1
    (categoricalEquivalences_presheavesValueLiftToEssSmall D)).choose
  let jEss := (printedYonedaEmbedding_factors_essSmallSpaces D hD).choose
  have hjEss : jEss ≫ ι = printedYonedaEmbedding D :=
    (printedYonedaEmbedding_factors_essSmallSpaces D hD).choose_spec
  have hMap : U.map (locallySmallYonedaEmbedding D hD) = jEss ≫ r :=
    fullyFaithfulSSetULift.map_preimage _
  have hfac : presheavesValueLift D = e ≫ ι := by
    unfold presheavesValueLift
    rw [Category.assoc, ← Functor.map_comp, spacesValueUniverseLiftToEssSmall_ι]
  unfold IsLocallySmallYonedaEmbedding
  rw [hMap, hfac, ← Category.assoc, Category.assoc jEss]
  have hre : AreHomotopic (r ≫ e) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hrSpec.2
  have h1 : AreHomotopic (jEss ≫ r ≫ e) jEss :=
    (Category.comp_id jEss) ▸ (hre.comp_left jEss)
  exact (h1.comp_right ι).trans (hjEss ▸ AreHomotopic.refl _)

/-- Any two locally small Yoneda embeddings of `D` are homotopic. -/
theorem areHomotopic_of_isLocallySmallYonedaEmbedding {D : SSet.{u + 1}}
    {j₁ j₂ : D ⟶ (ihom D.op).obj spaces.{u}}
    (h₁ : IsLocallySmallYonedaEmbedding D j₁)
    (h₂ : IsLocallySmallYonedaEmbedding D j₂) :
    AreHomotopic j₁ j₂ := by
  let : ((ihom D.op).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact areHomotopic_of_uliftFunctor_map
    (areHomotopic_of_comp_presheavesValueLift D (h₁.trans h₂.symm))

/-! ### Restricting `printedYonedaEmbedding (printedPresheaves C)` along `printedYonedaEmbedding C` -/

private theorem castZigzagPullbackSnd {X Y B : SSet.{u}} {p : X ⟶ Y} {f g : B ⟶ Y}
    (h : f = g) (P : Over B)
    (hZ : LeftFibrationCovariantZigzag P (Over.mk (pullback.snd p f))) :
    LeftFibrationCovariantZigzag P (Over.mk (pullback.snd p g)) := by
  subst h
  exact hZ

set_option backward.isDefEq.respectTransparency false in
private theorem evaluationPresentation_vertex {B : SSet.{u + 1}} (x : B _⦋0⦌) :
    (evaluationPresentation B).app (op ⦋0⦌) (ULift.up x) =
      coherentCovariantYonedaVertex (op (sourceObject x)) := by
  let C' := NativeCoherentOpposite.O (realizationSingularCategory B)
  let c : C' := op (sourceObject x)
  apply opObjEquiv.injective
  apply (coherentNerveVertexEquiv (coherentYonedaLift C')).injective
  rw [coherentCovariantYonedaVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (coherentNerveVertexEquiv (coherentYonedaLift C'))
    ((coherentYonedaLiftNerveIso C').hom.app (op ⦋0⦌) (ULift.up _)) = _
  rw [coherentYonedaLiftNerveIso_vertex]
  apply ULift.ext
  change coherentNerveVertexEquiv C'
    ((reversedNerveIso C').inv.app (op ⦋0⦌)
      ((simplicialNerveFunctor.map (NativeCoherentOpposite.toOpOpHom
        (realizationSingularCategory B))).app (op ⦋0⦌) ((topUnit B).app (op ⦋0⦌) x))) = c
  have hv : coherentNerveVertexEquiv (realizationSingularCategory B) ((topUnit B).app (op ⦋0⦌) x) =
      sourceObject x := printedYonedaObject_unit x
  have hNat : ((simplicialNerveFunctor.map (NativeCoherentOpposite.toOpOpHom
      (realizationSingularCategory B))).app (op ⦋0⦌) ((topUnit B).app (op ⦋0⦌) x)) =
      (coherentNerveVertexEquiv (NativeCoherentOpposite.O C')).symm (op c) := by
    apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O C')).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality]
    exact congrArg (fun z : realizationSingularCategory B ↦ op (op z)) hv
  rw [hNat]
  have hRev : (reversedNerveIso C').hom.app (op ⦋0⦌)
      (opObjEquiv.symm ((coherentNerveVertexEquiv C').symm c)) =
      (coherentNerveVertexEquiv (NativeCoherentOpposite.O C')).symm (op c) := by
    apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O C')).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    have h0 : ((coherentNerveVertexEquiv C').symm c).obj ⟨0⟩ = c :=
      (coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _)
    change op (((coherentNerveVertexEquiv C').symm c).obj ⟨0⟩) = op c
    exact congrArg op h0
  rw [← hRev]
  have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app (reversedNerveIso C').hom_inv_id (op ⦋0⦌))
    (opObjEquiv.symm ((coherentNerveVertexEquiv C').symm c))
  change (reversedNerveIso C').inv.app (op ⦋0⦌)
    ((reversedNerveIso C').hom.app (op ⦋0⦌) (opObjEquiv.symm ((coherentNerveVertexEquiv C').symm c))) = _ at hInv
  rw [hInv]
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_classifiedBy_fixedSource {B : SSet.{u + 1}} [B.Quasicategory]
    (x : B _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (fixedSourceArrowsTarget
        (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj B) (ULift.up x)))
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 1}
        (printedYonedaEmbedding B ≫
          evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1}))) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  have hEq : printedYonedaEmbedding B ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1} =
      coherentCovariantYonedaDiagram (evaluationPresentation B) (op (sourceObject x))
        (fun b ↦ rsKan B _ b.unop) := embedding_evaluation x
  apply castZigzagPullbackSnd hEq.symm
    (Over.mk (fixedSourceArrowsTarget (X := U.obj B) (ULift.up x)))
  let C' := NativeCoherentOpposite.O (realizationSingularCategory B)
  let c : C' := op (sourceObject x)
  let i := evaluationPresentation B
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift C')).op
  have hKan : ∀ b₁ b₂ : coherentYonedaLift C', (b₁ ⟶[SSet.{u + 2}] b₂).KanComplex := fun b₁ b₂ ↦
    (kanComplex_ulift_iff _).2 (rsKan B b₂.down.unop b₁.down.unop)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift C')).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (coherentYonedaLift C')) _ _ hKan
  let : D.Quasicategory := quasicategory_op
  have hi : categoricalEquivalences i :=
    (evaluationPresentation_isCategoricalEquivalence B).categoricalEquivalences
  have hiVertex : i.app (op ⦋0⦌) (ULift.up x) = coherentCovariantYonedaVertex c :=
    evaluationPresentation_vertex x
  have hUnder : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ U.obj B)))
      ((Over.pullback i).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (coherentCovariantYonedaVertex c) : Δ[0] ⟶ D)))) := by
    have h := pointUnderComparison_pullback_zigzag i (ULift.up x) (𝟙 (U.obj B))
      (fun z ↦ geometric_rightMap_of_categorical i hi (ULift.up x) z)
    rw [hiVertex] at h
    have h' := castZigzagPullbackTarget (Category.id_comp i)
      ((Over.pullback (𝟙 (U.obj B))).obj
        (Over.mk (simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ U.obj B))))
      (Over.mk (simplicialUndercategoryProjection (SSet.const (coherentCovariantYonedaVertex c) : Δ[0] ⟶ D))) h
    have hp := (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ U.obj B))
    exact Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := U.obj B)).app _).symm
        (leftFibration_pullback hp (𝟙 (U.obj B)))) h'
  have hIso := coherentCovariantYonedaDiagramIso i c (fun b ↦ rsKan B _ b.unop)
  have hLF : leftFibrations (pullback.snd pointedSpacesProjection.{u + 1}
      (coherentCovariantYonedaDiagram i c (fun b ↦ rsKan B _ b.unop))) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  exact Relation.EqvGen.trans _ _ _ (fixedSource_zigzag_pointUnder (C := U.obj B) (ULift.up x))
    (Relation.EqvGen.trans _ _ _ hUnder (LeftFibrationCovariantZigzag.of_iso hIso hLF))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of `printedYonedaEmbedding (printedPresheaves C)` at a representable
presheaf `printedYonedaVertex a` preserves `u`-small colimits. -/
private theorem preservesSmallColimits_printedPresheaves_eval_representable (C : SSet.{u})
    (a : C _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{u}
      (printedYonedaEmbedding (printedPresheaves C) ≫
        evalAtVertex (printedYonedaEvaluationVertex (printedYonedaVertex a)) spaces.{u + 1}) := by
  let B := printedPresheaves C
  let x := printedYonedaVertex a
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let f := printedYonedaEmbedding B ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1}
  let : (U.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  intro K hK c hc
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let q := IndAmbient.descendCone.{u + 1, u + 2} (t ≫ c)
  have hLift : IndAmbient.liftCone.{u + 1, u + 2} q = t ≫ c := IndAmbient.liftCone_descendCone _
  have he := isCofinal_of_isIso e.hom
  have hq : IsColimitDiagram q :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} q).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff he c).1 hc)
  have hCompact : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) q)
        (simplicialRightConeDiagram.app J)) :=
    isCompletelyCompact_printedYonedaVertex a q hq
  have hCompactLift : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget (ULift.up x))
        (IndAmbient.liftCone.{u + 1, u + 2} q)) (simplicialRightConeDiagram.app (U.obj J))) :=
    (geometric_fixedSource_liftCone_iff x q).2 hCompact
  let : FunctorToTypes.Small.{u + 1} (U.obj J) :=
    fun d ↦ Small.mk' (Equiv.ulift.{u + 2, u + 1} (α := J.obj d))
  have hColimLift : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} q ≫ f) :=
    (fixedSource_comp_colimit_iff (IndAmbient.liftCone.{u + 1, u + 2} q) (ULift.up x) f
      (evalAtVertex_classifiedBy_fixedSource x)).2 hCompactLift
  apply (isColimitDiagram_restrict_iff he (c ≫ f)).2
  change IsColimitDiagram (t ≫ c ≫ f)
  rw [← Category.assoc, ← hLift]
  exact hColimLift

/-- Two `u`-small-colimit-preserving functors out of `PresheafAmbient.presheaves C`
into a quasicategory admitting `u`-small colimits are homotopic if their
restrictions along the Yoneda embedding are homotopic. -/
theorem areHomotopic_of_yonedaRestriction_colimitPreserving
    (C : SSet.{u}) {target : SSet.{u + 2}} [target.Quasicategory]
    (hTargetColim : PresheafAmbient.AdmitsSmallColimits.{u} target)
    {L₁ L₂ : PresheafAmbient.presheaves.{u, u + 2} C ⟶ target}
    (hL₁Pres : PresheafAmbient.PreservesSmallColimits.{u} L₁)
    (hL₂Pres : PresheafAmbient.PreservesSmallColimits.{u} L₂)
    (hRestr : AreHomotopic (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₁)
      (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₂)) :
    AreHomotopic L₁ L₂ := by
  have hEquiv := PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, u + 2} C hTargetColim
  let colimSub := PresheafAmbient.colimitPreservingFunctors.{u, u + 2} C target
  let Pcolim : ObjectProperty ((ihom (PresheafAmbient.presheaves.{u, u + 2} C)).obj target).HomotopyCategory :=
    fun x ↦ PresheafAmbient.PreservesSmallColimits.{u}
      ((SSet.functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x))
  let v₁ : (colimSub : SSet.{u + 2}) _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv _ _ L₁,
      (mem_fullSubcategory_obj_zero Pcolim _).2 (by
        change PresheafAmbient.PreservesSmallColimits.{u}
          ((SSet.functionSpaceVertexEquiv _ _).symm (SSet.functionSpaceVertexEquiv _ _ L₁))
        rwa [Equiv.symm_apply_apply])⟩
  let v₂ : (colimSub : SSet.{u + 2}) _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv _ _ L₂,
      (mem_fullSubcategory_obj_zero Pcolim _).2 (by
        change PresheafAmbient.PreservesSmallColimits.{u}
          ((SSet.functionSpaceVertexEquiv _ _).symm (SSet.functionSpaceVertexEquiv _ _ L₂))
        rwa [Equiv.symm_apply_apply])⟩
  let : (colimSub : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj C))).obj target).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨hFull⟩ := (fullyFaithful_of_categorical _ hEquiv).ordinary
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hRestr ⊢
  obtain ⟨iso⟩ := hRestr
  have hv1 : (SSet.mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 2} C target)).obj
      (SSet.HomotopyCategory.mk v₁) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _
        (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₁)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    change SSet.HomotopyCategory.mk (((pre (PresheafAmbient.yoneda.{u, u + 2} C)).app target).app
      (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ L₁)) = _
    exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)
  have hv2 : (SSet.mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 2} C target)).obj
      (SSet.HomotopyCategory.mk v₂) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _
        (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₂)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    change SSet.HomotopyCategory.mk (((pre (PresheafAmbient.yoneda.{u, u + 2} C)).app target).app
      (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ L₂)) = _
    exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)
  let isoSub : SSet.HomotopyCategory.mk v₁ ≅ SSet.HomotopyCategory.mk v₂ :=
    hFull.preimageIso (eqToIso hv1 ≪≫ iso ≪≫ eqToIso hv2.symm)
  let isoFull := (SSet.mapHomotopyCategory colimSub.ι).mapIso isoSub
  exact ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk colimSub.ι v₁).symm ≪≫ isoFull ≪≫
    eqToIso (SSet.mapHomotopyCategory_obj_mk colimSub.ι v₂)⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the large Yoneda embedding of `printedPresheaves C` along
`printedYonedaEmbedding C` recovers the value-universe lift `presheavesValueLift`
up to homotopy. -/
theorem areHomotopic_presheafYonedaRestriction (C : SSet.{u}) [C.Quasicategory] :
    AreHomotopic
      (printedYonedaEmbedding (printedPresheaves C) ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (opFunctor.map (printedYonedaEmbedding C)))).app spaces.{u + 1})
      (presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let target := printedPresheaves (L.obj C)
  let L₁ : PresheafAmbient.presheaves.{u, u + 2} C ⟶ target :=
    printedYonedaEmbedding (printedPresheaves C) ≫
      (pre (U.map (opFunctor.map (printedYonedaEmbedding C)))).app spaces.{u + 1}
  let L₂ : PresheafAmbient.presheaves.{u, u + 2} C ⟶ target :=
    presheavesValueLift (L.obj C)
  have hTargetColim : PresheafAmbient.AdmitsSmallColimits.{u} target := by
    intro K hK d
    let : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
      let : Small.{u} (K.obj n) := hK n
      exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
    exact (exists_limitAndColimitDiagrams_presheaves d).2
  have hL₁Pres : PresheafAmbient.PreservesSmallColimits.{u} L₁ := by
    intro K hK q hq
    let hSmallK : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
      let : Small.{u} (K.obj n) := hK n
      exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
    let : FunctorToTypes.Small.{u + 1} ((𝟭 SSet.{u + 2}).obj K) := hSmallK
    apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ L₁) (fun s ↦ by
      obtain ⟨c', hc', hcol⟩ := exists_colimitDiagram_spaces ((simplicialRightConeDiagram.app K ≫ q ≫ L₁) ≫
        evalAtVertex s spaces.{u + 1})
      exact ⟨c', hc', hcol⟩)).2
    intro s
    let a : C _⦋0⦌ := opObjEquiv s.down.down
    have hs : s = ULift.up (printedYonedaEvaluationVertex a) := by
      apply ULift.ext
      apply ULift.ext
      exact (Equiv.symm_apply_apply opObjEquiv s.down.down).symm
    have hEval : L₁ ≫ evalAtVertex s spaces.{u + 1} =
        printedYonedaEmbedding (printedPresheaves C) ≫
          evalAtVertex (printedYonedaEvaluationVertex (printedYonedaVertex a)) spaces.{u + 1} := by
      dsimp only [L₁]
      rw [Category.assoc, ParametrizedFatOvercategory.pre_eval, hs]
      rfl
    rw [Category.assoc, hEval]
    exact preservesSmallColimits_printedPresheaves_eval_representable C a q hq
  have hL₂Pres : PresheafAmbient.PreservesSmallColimits.{u} L₂ := by
    intro K hK q hq
    let hSmallK : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
      let : Small.{u} (K.obj n) := hK n
      exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
    let : FunctorToTypes.Small.{u + 1} ((𝟭 SSet.{u + 2}).obj K) := hSmallK
    apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ L₂) (fun s ↦ by
      obtain ⟨c', hc', hcol⟩ := exists_colimitDiagram_spaces ((simplicialRightConeDiagram.app K ≫ q ≫ L₂) ≫
        evalAtVertex s spaces.{u + 1})
      exact ⟨c', hc', hcol⟩)).2
    intro s
    have hEval : L₂ ≫ evalAtVertex s spaces.{u + 1} =
        U.map (evalAtVertex s.down spaces.{u}) ≫ spacesValueUniverseLift.{u} :=
      presheavesValueLift_comp_evalAtVertex (L.obj C) s
    rw [Category.assoc, hEval, ← Category.assoc]
    apply preservesSmallColimits_spacesValueUniverseLift (q ≫ U.map (evalAtVertex s.down spaces.{u}))
    let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
    let : FunctorToTypes.Small.{u + 1} K := hSmallK
    let J := FunctorToTypes.shrink.{u + 1} K
    let e := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
    let : FunctorToTypes.Small.{u} J := fun d ↦
      small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
    let t := simplicialRightConeFunctor.map e.hom
    let q₀ := IndAmbient.descendCone.{u + 1, u + 2} (t ≫ q)
    have hLift : IndAmbient.liftCone.{u + 1, u + 2} q₀ = t ≫ q := IndAmbient.liftCone_descendCone _
    have he := isCofinal_of_isIso e.hom
    have hq₀ : IsColimitDiagram q₀ :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} q₀).1
        (hLift.symm ▸ (isColimitDiagram_restrict_iff he q).1 hq)
    have hq₀Eval : IsColimitDiagram (q₀ ≫ evalAtVertex s.down spaces.{u}) :=
      (isColimitDiagram_functorSpaces_iff q₀).1 hq₀ s.down
    apply (isColimitDiagram_restrict_iff he _).2
    change IsColimitDiagram (t ≫ q ≫ U.map (evalAtVertex s.down spaces.{u}))
    rw [← Category.assoc, ← hLift]
    have hLiftComp : IndAmbient.liftCone.{u + 1, u + 2} q₀ ≫ U.map (evalAtVertex s.down spaces.{u}) =
        IndAmbient.liftCone.{u + 1, u + 2} (q₀ ≫ evalAtVertex s.down spaces.{u}) := by
      unfold IndAmbient.liftCone
      rw [Category.assoc, U.map_comp]
    rw [hLiftComp]
    exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 hq₀Eval
  -- Compare the restrictions along `PresheafAmbient.yoneda.{u, u + 2} C = U.map (printedYonedaEmbedding C)`.
  have hRestr : AreHomotopic (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₁)
      (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₂) := by
    have h1 : AreHomotopic (printedYonedaEmbedding (L.obj C))
        (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₁) := by
      let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
      exact areHomotopic_printedYonedaEmbedding_of_isFullyFaithful
        (printedYonedaEmbedding_isFullyFaithful C)
    have h2 : AreHomotopic (printedYonedaEmbedding (L.obj C))
        (PresheafAmbient.yoneda.{u, u + 2} C ≫ L₂) :=
      areHomotopic_printedYonedaEmbedding_ulift C
    exact h1.symm.trans h2
  -- Apply HTT Theorem 5.1.5.6 (`PresheafAmbient.categoricalEquivalences_yonedaRestriction`).
  exact areHomotopic_of_yonedaRestriction_colimitPreserving C hTargetColim hL₁Pres hL₂Pres hRestr

end

end HigherToposTheory
