module

public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter1.ModelCategoryHomotopyLocalSmallness
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
public import HigherToposTheory.Chapter1.NerveEdgeLocalization
public import HigherToposTheory.Chapter5.SimplicialObjectPresentation

import all HigherToposTheory.Chapter1.SimplicialModelCriterion
import all HigherToposTheory.Chapter1.SpacesComponents

/-!
# Nerves over a simplicial model category and its homotopy category

Let `C` be a simplicial model category. An enriched functor `R : E ⟶ C` with cofibrant values
induces a functor from the homotopy category of `N(E)` to the localization of `C` at the weak
equivalences. For the inclusion of the bifibrant objects this functor is an equivalence. This is the
identification of the homotopy category of the ∞-category `N(C°)` with the homotopy category of `C`
which HTT Remark 5.2.4.7 (April 2017) uses implicitly.

## Main definitions and results

- `SimplicialTensorCotensor.simplicialHomVertex_mappingVertexEquiv`: the two descriptions of the
  vertices of a simplicial Hom agree.
- `nerveToLocalization`: the functor given by `R`.
- `nerveToLocalization_map_bijective`: it is bijective where `R` is an isomorphism on simplicial
  Homs, provided that the target is fibrant.
- `bifibrantNerveToLocalization`: the equivalence for `N(C°)`.
- `nerveMapLocalizationIso`: compatibility with enriched functors into `E`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w a

namespace HigherToposTheory

noncomputable section

namespace SimplicialTensorCotensor

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  (T : SimplicialTensorCotensor.{v} (C := C))

/-- The morphism which the tensor adjunction assigns to a vertex of the simplicial Hom is the
morphism underlying this vertex. -/
theorem simplicialHomVertex_mappingVertexEquiv (X Y : C) (x : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    simplicialHomVertex (T.mappingVertexEquiv X Y x) = x := by
  let k : (T.tensor.obj X).obj Δ[0] ⟶ Y :=
    ((T.tensorHom.adj X).homEquiv Δ[0] Y).symm (SSet.yonedaEquiv.symm x)
  have h : T.mappingVertexEquiv X Y x = T.pointHomEquiv X Y k := by
    refine Eq.trans ?_ (congrArg (T.pointHomEquiv X Y) (Category.id_comp k))
    refine Eq.trans ?_ (T.pointHomEquiv_naturality_right (𝟙 _) k).symm
    exact congrArg (T.pointHomEquiv X _ (𝟙 _) ≫ ·) (Category.comp_id k)
  rw [simplicialHomVertex, h, T.pointHomEquiv_apply]
  have hk : (T.tensorHom.homEquiv k : Δ[0] ⟶ (X ⟶[SSet.{v}] Y)) = SSet.yonedaEquiv.symm x :=
    ((T.tensorHom.adj X).homEquiv Δ[0] Y).apply_symm_apply _
  rw [hk, SSet.yonedaEquiv_symm_zero]
  change (X ⟶[SSet.{v}] Y).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

theorem mappingVertexEquiv_simplicialHomVertex {X Y : C} (f : X ⟶ Y) :
    T.mappingVertexEquiv X Y (simplicialHomVertex f) = f :=
  (simplicialHomVertex_bijective X Y).1 (T.simplicialHomVertex_mappingVertexEquiv X Y _)

end SimplicialTensorCotensor

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

variable {E : Type w} [EnrichedCategory V E] {C : Type v} [EnrichedCategory V C]

/-- The vertex of a morphism is natural for enriched functors. -/
theorem app_simplicialHomVertex (R : EnrichedFunctor V E C) {x y : U E} (f : x ⟶ y) :
    (R.map x y).app (op ⦋0⦌) (simplicialHomVertex f) = simplicialHomVertex (R.forget.map f) :=
  rfl

variable [ModelCategory (U C)] (R : EnrichedFunctor V E C)

omit [ModelCategory (U C)] in
/-- An enriched functor which is an isomorphism on a simplicial Hom is surjective on the
corresponding morphisms. -/
theorem forget_map_surjective_of_isIso (R : EnrichedFunctor V E C) (x y : U E)
    [hxy : IsIso (R.map x y)] :
    Function.Surjective (R.forget.map : (x ⟶ y) → (R.forget.obj x ⟶ R.forget.obj y)) := by
  intro g
  obtain ⟨j, -, hj⟩ := hxy.out
  refine ⟨ForgetEnrichment.homOf V (ForgetEnrichment.homTo V g ≫ j), ?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (ForgetEnrichment.homTo V g ≫ ·) hj).trans (Category.comp_id _))

/-- Let `R` have cofibrant values. If two morphisms are joined by an edge of the simplicial Hom,
then their images under `R` agree in the localization at the weak equivalences. -/
theorem localized_map_eq_of_edge (hC : IsSimplicialModelCategory.{u} (U C))
    (hR : ∀ x : U E, IsCofibrant (R.forget.obj x)) {x y : U E} (f g : x ⟶ y)
    (w : Edge (simplicialHomVertex f) (simplicialHomVertex g)) :
    (R.forget ⋙ (weakEquivalences (U C)).Q).map f =
      (R.forget ⋙ (weakEquivalences (U C)).Q).map g := by
  obtain ⟨T, hT⟩ := hC
  let := hR x
  have key (f : x ⟶ y) : T.mappingVertexEquiv (R.forget.obj x) (R.forget.obj y)
      ((R.map x y).app (op ⦋0⦌) (simplicialHomVertex f)) = R.forget.map f :=
    T.mappingVertexEquiv_simplicialHomVertex (R.forget.map f)
  exact (congrArg (weakEquivalences (U C)).Q.map (key f)).symm.trans
    ((T.map_eq_of_mappingEdge hT (R.forget.obj x) (R.forget.obj y)
      (weakEquivalences (U C)).Q (w.map (R.map x y))).trans
        (congrArg (weakEquivalences (U C)).Q.map (key g)))

/-- If `R` is an isomorphism on the simplicial Hom from `x` to `y`, and the value at `y` is
fibrant, then morphisms with the same image in the localization are joined by an edge. -/
theorem nonempty_edge_of_localized_map_eq (hC : IsSimplicialModelCategory.{u} (U C))
    {x y : U E} [IsCofibrant (R.forget.obj x)] [IsFibrant (R.forget.obj y)]
    [hxy : IsIso (R.map x y)] {f g : x ⟶ y}
    (h : (weakEquivalences (U C)).Q.map (R.forget.map f) =
      (weakEquivalences (U C)).Q.map (R.forget.map g)) :
    Nonempty (Edge (simplicialHomVertex f) (simplicialHomVertex g)) := by
  obtain ⟨T, hT⟩ := hC
  have key (f : x ⟶ y) : T.mappingVertexEquiv (R.forget.obj x) (R.forget.obj y)
      ((R.map x y).app (op ⦋0⦌) (simplicialHomVertex f)) = R.forget.map f :=
    T.mappingVertexEquiv_simplicialHomVertex (R.forget.map f)
  obtain ⟨w⟩ := T.mappingEdge_of_map_eq hT (R.forget.obj x) (R.forget.obj y)
    (weakEquivalences (U C)).Q ((congrArg (weakEquivalences (U C)).Q.map (key f)).trans
      (h.trans (congrArg (weakEquivalences (U C)).Q.map (key g)).symm))
  obtain ⟨j, hj, -⟩ := hxy.out
  have hi (a : (x ⟶[V] y) _⦋0⦌) :
      j.app (op ⦋0⦌) ((R.map x y).app (op ⦋0⦌) a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hj (op ⦋0⦌)) a
  have aux {a b a' b' : (x ⟶[V] y) _⦋0⦌} (ha : a = a') (hb : b = b') (w : Edge a b) :
      Nonempty (Edge a' b') := by
    subst ha hb
    exact ⟨w⟩
  exact aux (hi _) (hi _) (w.map j)

namespace SplitUniverseQuillen.ObjectPresentation

/-- An enriched functor `R` with cofibrant values in a simplicial model category induces a functor
from the homotopy category of the simplicial nerve of its source to the localization of the model
category at the weak equivalences. An edge `f` goes to the image of `R f`. -/
@[expose] def nerveToLocalization (hC : IsSimplicialModelCategory.{u} (U C))
    (hR : ∀ x : U E, IsCofibrant (R.forget.obj x)) :
    (nerve E).HomotopyCategory ⥤ (weakEquivalences (U C)).Localization :=
  simplicialNerveHomotopyLift (R.forget ⋙ (weakEquivalences (U C)).Q)
    fun _ _ f g w ↦ localized_map_eq_of_edge R hC hR f g w

variable (hC : IsSimplicialModelCategory.{u} (U C))
  (hR : ∀ x : U E, IsCofibrant (R.forget.obj x))

@[simp]
theorem nerveToLocalization_map_homMk {x y : (nerve E) _⦋0⦌} (e : Edge x y) :
    (nerveToLocalization R hC hR).map (HomotopyCategory.homMk e) =
      (weakEquivalences (U C)).Q.map (R.forget.map (homOfNerveEdge e)) :=
  simplicialNerveHomotopyLift_map _ _ e

/-- `nerveToLocalization R` is bijective on the morphisms from `x` to `y` if `R` is an isomorphism
on their simplicial Hom and `R y` is fibrant. -/
theorem nerveToLocalization_map_bijective (x y : U E) [IsFibrant (R.forget.obj y)]
    [IsIso (R.map x y)] :
    Function.Bijective (fun φ : (toSimplicialNerveHomotopyCategory (U E)).obj x ⟶
      (toSimplicialNerveHomotopyCategory (U E)).obj y ↦
        (nerveToLocalization R hC hR).map φ) := by
  have := hR x
  refine simplicialNerveHomotopyLift_map_bijective _ _ x y ?_ fun f g h ↦
    nonempty_edge_of_localized_map_eq R hC h
  intro k
  obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization (weakEquivalences (U C)).Q
    (X := R.forget.obj x) (Y := R.forget.obj y) k
  obtain ⟨f, rfl⟩ := forget_map_surjective_of_isIso R x y g
  exact ⟨f, rfl⟩

/-- The same bijectivity, stated for arbitrary vertices of the nerve. -/
theorem nerveToLocalization_map_bijective_of_vertices (x y : (nerve E) _⦋0⦌)
    (hy : IsFibrant (R.forget.obj (simplicialNerveVertexEquiv (U E) y)))
    (hxy : IsIso (R.map (simplicialNerveVertexEquiv (U E) x)
      (simplicialNerveVertexEquiv (U E) y))) :
    Function.Bijective (fun φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦
      (nerveToLocalization R hC hR).map φ) := by
  obtain ⟨x, rfl⟩ := (simplicialNerveVertexEquiv (U E)).symm.surjective x
  obtain ⟨y, rfl⟩ := (simplicialNerveVertexEquiv (U E)).symm.surjective y
  have : IsFibrant (R.forget.obj y) := hy
  have : IsIso (R.map x y) := hxy
  exact nerveToLocalization_map_bijective R hC hR x y

variable {R} in
theorem nerveToLocalization_congr {R' : EnrichedFunctor V E C} (h : R = R')
    (hR' : ∀ x : U E, IsCofibrant (R'.forget.obj x)) :
    nerveToLocalization R hC hR = nerveToLocalization R' hC hR' := by
  subst h
  rfl

/-- The enriched inclusion of the bifibrant objects. -/
@[expose] def bifibrantInclusion (C : Type v) [EnrichedCategory V C] [ModelCategory (U C)] :
    EnrichedFunctor V (BifibrantCategory C) C where
  obj := Subtype.val
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V C).map_comp x.val y.val z.val

/-- **The homotopy category of `N(C°)`.** The comparison from the homotopy category of the nerve of
the bifibrant objects of a simplicial model category to its localization at the weak equivalences.
It sends the class of the edge of a morphism to the image of that morphism. -/
@[expose] def bifibrantNerveToLocalization : (nerve (BifibrantCategory C)).HomotopyCategory ⥤
    (weakEquivalences (U C)).Localization :=
  nerveToLocalization (bifibrantInclusion C) hC fun x ↦ x.property.1

instance : (bifibrantNerveToLocalization hC).IsEquivalence := by
  have key (x y : (nerve (BifibrantCategory C)).HomotopyCategory) :
      Function.Bijective fun φ : x ⟶ y ↦ (bifibrantNerveToLocalization hC).map φ := by
    induction x using HomotopyCategory.rec with | mk x
    induction y using HomotopyCategory.rec with | mk y
    obtain ⟨x, rfl⟩ := (simplicialNerveVertexEquiv _).symm.surjective x
    obtain ⟨y, rfl⟩ := (simplicialNerveVertexEquiv _).symm.surjective y
    have : IsFibrant ((bifibrantInclusion C).forget.obj y) := y.property.2
    have : IsIso ((bifibrantInclusion C).map x y) := inferInstanceAs (IsIso (𝟙 _))
    exact nerveToLocalization_map_bijective (bifibrantInclusion C) hC _ x y
  exact
    { faithful := ⟨fun h ↦ (key _ _).1 h⟩
      full := ⟨fun g ↦ (key _ _).2 g⟩
      essSurj := ⟨fun Z ↦ by
        let e := bifibrantHomotopyCategoryEquivLocalization (weakEquivalences (U C)).Q
        obtain ⟨X, hX⟩ := BifibrantObject.toHoCat_obj_surjective (e.functor.objPreimage Z)
        have : IsCofibrant X.obj := X.property.1
        have : IsFibrant X.obj := X.property.2
        refine ⟨(toSimplicialNerveHomotopyCategory _).obj
          (ForgetEnrichment.of V (⟨X.obj, X.property.1, X.property.2⟩ : BifibrantCategory C)), ⟨?_⟩⟩
        exact ((bifibrantHomotopyCategoryEquivLocalizationIso
          (weakEquivalences (U C)).Q).app X).symm ≪≫
            e.functor.mapIso (eqToIso hX) ≪≫ e.functor.objObjPreimageIso Z⟩ }

/-- The morphism of the image of a simplex of dimension one. -/
private theorem simplicialNerveEdgeHom_comp {E' : Type a} [EnrichedCategory V E']
    (P : EnrichedFunctor V E' E) (s : (nerve E') _⦋1⦌) :
    simplicialNerveEdgeHom (C := U E) (EnrichedFunctor.comp V s P) =
      P.forget.map (simplicialNerveEdgeHom (C := U E') s) := by
  apply (eHomEquiv V (C := U E)).injective
  refine (eHomEquiv_thickeningFunctorHom (C := U E) _ _).trans ?_
  exact (Category.assoc (obj := V) _ _ _).symm.trans (congrArg (· ≫ P.map _ _)
    (eHomEquiv_thickeningFunctorHom (C := U E') s thickenedIntervalPath).symm)

/-- The morphism underlying the image of an edge is the image of the underlying morphism. -/
theorem homOfNerveEdge_comp {E' : Type a} [EnrichedCategory V E'] (P : EnrichedFunctor V E' E)
    {x y : (nerve E') _⦋0⦌} (e : Edge x y)
    (e' : Edge (X := nerve E) (EnrichedFunctor.comp V x P) (EnrichedFunctor.comp V y P))
    (h : e'.edge = EnrichedFunctor.comp V e.edge P) :
    homOfNerveEdge e' = P.forget.map (homOfNerveEdge e) := by
  obtain ⟨s, hs⟩ : ∃ s : (nerve E') _⦋1⦌, s = e.edge := ⟨_, rfl⟩
  have hx : (nerve E').δ 1 s = x := hs ▸ e.src_eq
  have hy : (nerve E').δ 0 s = y := hs ▸ e.tgt_eq
  subst hx hy
  obtain rfl : e = Edge.mk' s := Edge.ext hs.symm
  obtain ⟨p, q, rfl⟩ : ∃ p q, e' = Edge.mk (EnrichedFunctor.comp V s P) p q :=
    ⟨h ▸ e'.src_eq, h ▸ e'.tgt_eq, Edge.ext h⟩
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans
    ((simplicialNerveEdgeHom_comp P s).trans ?_)
  exact congrArg P.forget.map ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `nerveToLocalization` is compatible with precomposition by an enriched functor `P`: on the nerve
of the source of `P`, placed in the universe of the target, it is the functor of the composite. -/
@[expose] def nerveMapLocalizationIso {E : Type (max v w)} [EnrichedCategory V E]
    {E' : Type v} [EnrichedCategory V E'] {C : Type a} [EnrichedCategory V C]
    [ModelCategory (U C)] (hC : IsSimplicialModelCategory.{u} (U C)) (R : EnrichedFunctor V E C)
    (P : EnrichedFunctor V E' E) (hR : ∀ x : U E, IsCofibrant (R.forget.obj x))
    (hP : ∀ x : U E', IsCofibrant ((P.comp V R).forget.obj x)) :
    mapHomotopyCategory (nerveMap.{u, v, max v w, max u v w} P ≫
      (simplifyNerveLift (nerve E)).hom) ⋙ nerveToLocalization R hC hR ≅
        homotopyCategoryULiftDown.{max u v w} (nerve E') ⋙
          nerveToLocalization (P.comp V R) hC hP :=
  Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) fun x y e ↦ by
    let e₀ : Edge (X := (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve E')) x y :=
      Edge.ofTruncated e
    let p := nerveMap.{u, v, max v w, max u v w} P ≫ (simplifyNerveLift (nerve E)).hom
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have h₁ : (nerveToLocalization R hC hR).map (HomotopyCategory.homMk (e₀.map p)) =
        (weakEquivalences (U C)).Q.map (R.forget.map (homOfNerveEdge (e₀.map p))) :=
      nerveToLocalization_map_homMk _ _ _ _
    have h₂ : (nerveToLocalization (P.comp V R) hC hP).map
        (HomotopyCategory.homMk (edgeULiftDown e₀)) = (weakEquivalences (U C)).Q.map
          ((P.comp V R).forget.map (homOfNerveEdge (edgeULiftDown e₀))) :=
      nerveToLocalization_map_homMk _ _ _ _
    have h₃ : homOfNerveEdge (e₀.map p) =
        P.forget.map (homOfNerveEdge (edgeULiftDown e₀)) :=
      homOfNerveEdge_comp P (edgeULiftDown e₀) (e₀.map p) rfl
    refine h₁.trans (Eq.trans ?_ (h₂.symm.trans
      (congrArg (nerveToLocalization (P.comp V R) hC hP).map
        (homotopyCategoryULiftDown_map (nerve E') e₀).symm)))
    refine congrArg (weakEquivalences (U C)).Q.map ((congrArg R.forget.map h₃).trans ?_)
    exact Category.assoc (obj := V) _ _ _

end SplitUniverseQuillen.ObjectPresentation

end

end HigherToposTheory
