module

public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.FaceWedgePullbackComparison
public import HigherToposTheory.Chapter6.SimplicialObjectDegrees
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.SimplexFaceDiagrams
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Group objects

[HTT §7.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742) (April 9, 2017, printed
pp. 724–725): pointed objects and group objects of an ∞-category, and the description of group
objects by products.

* **Definition 7.2.2.1 (pointed and group clauses).** `IsPointedObject`, an edge whose source is
  final; `IsGroupObject`, a groupoid object whose degree-zero term is final, and `groupObjects`
  (`Grp(C) ⊆ C^{Δᵒᵖ}`). Final means strongly final (Definition 1.2.12.3), which
  agrees with Definition 1.2.12.1 in an ∞-category (Corollary 1.2.12.5).
* **Proposition 7.2.2.4.** `isGroupObject_iff_isProductDiagram`. For a decomposition
  `[n] = S ∪ S′` with `S ∩ S′ = {s}`, `faceProductDiagram` is the cone `U(S) ← U([n]) → U(S′)`,
  the restriction of the face square of Proposition 6.1.2.6 `(4'')` to its two legs. The cospan
  vertex of that square is `U({s}) = U₀` (`faceCospanApex_faceSquareDiagram`). A square whose
  cospan vertex is final is a limit exactly when its legs form a product diagram
  (`isLimitDiagram_faceCospan_iff_isProductDiagram`). The proof compares the two restrictions of
  cones through `trivialKanFibrations_restrict_inl_of_isFinal`.
* **Corollary 7.2.2.5.** `IsGroupObject.comp_of_preservesFiniteProductDiagrams`, for maps
  preserving finite product diagrams (`PreservesFiniteProductDiagrams`), and
  `range_groupObjects_ihom_map_le` for the induced functor `C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}`.
* **Corollary 7.2.2.6.** `isGroupObject_fullSubcategory_iff`, for a full subcategory stable
  under finite products (`IsStableUnderFiniteProductDiagrams`: every finite family of its objects
  has a product in the ambient ∞-category with cone point in the subcategory), and
  `isGroupObject_fullSubcategory_iff_of_admitsFiniteProducts` with the printed hypotheses
  (`AdmitsFiniteProducts`, and every such product lies in the subcategory).

The general facts about finite products used here are in
`HigherToposTheory.Chapter4.FiniteProductDiagrams`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (IsFinal nerveJoinIso)
open HigherToposTheory.SimplicialObjectRestriction (FaceCospan faceSquareDiagram)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Restriction of cones along `M ⋆ Δ⁰ ≅ K` -/

/-- The transport of `trivialKanFibrations_restrict_inl_of_isFinal` along an isomorphism
`M ⋆ Δ⁰ ≅ K`. -/
private theorem categoricalEquivalences_restrict_of_joinIso {M K C : SSet.{u}}
    (e : simplicialJoin M (Δ[0] : SSet.{u}) ≅ K) {i : M ⟶ K}
    (hi : simplicialJoinInl M Δ[0] ≫ e.hom = i) (Q : K ⟶ C)
    (hQ : IsFinal C (SSet.yonedaEquiv (simplicialJoinInr M Δ[0] ≫ e.hom ≫ Q))) :
    categoricalEquivalences (simplicialOvercategoryRestrict i (p := Q) rfl) := by
  subst hi
  rw [SimplicialObjectRestriction.overcategoryRestrict_comp (simplicialJoinInl M Δ[0]) e.hom
    (a := (simplicialJoinInl M Δ[0] ≫ e.hom) ≫ Q) (b := e.hom ≫ Q) (Category.assoc _ _ _).symm
    rfl]
  have : IsIso (simplicialOvercategoryRestrict e.hom (p := Q) rfl) :=
    isIso_simplicialOvercategoryRestrict e.hom Q
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ?_
  refine (SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_congr
    (simplicialJoinInl M Δ[0]) (e.hom ≫ Q) _).2 ?_
  apply SSet.categoricalEquivalence_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact trivialKanFibrations_restrict_inl_of_isFinal (e.hom ≫ Q) hQ

/-! ### The binary product inside a face square -/

/-- The two-element index type of a binary product. -/
abbrev FacePairIndex := ULift.{u} WalkingPair

private abbrev Point := ULift.{u} (Fin 1)

private abbrev PairJoin := Join (Discrete FacePairIndex.{u}) Point.{u}

private instance : Quiver.IsThin PairJoin.{u} := by
  intro x y
  cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance

/-- The two faces `S` and `S′` among the three vertices `S → {s} ← S′` of the face cospan. -/
@[expose] def facePairInclusion : Discrete FacePairIndex.{u} ⥤ FaceCospan.{u} :=
  Discrete.functor fun j ↦ AsSmall.up.obj (some j.down)

private def pairJoinToCospan : PairJoin.{u} ⥤ FaceCospan.{u} :=
  Join.mkFunctor facePairInclusion ((Functor.const Point.{u}).obj (AsSmall.up.obj none))
    { app := fun x ↦ AsSmall.up.map (WidePullbackShape.Hom.term x.1.as.down)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def cospanToPairJoin : FaceCospan.{u} ⥤ PairJoin.{u} :=
  AsSmall.down ⋙ WidePullbackShape.wideCospan (Join.right (ULift.up 0 : Point.{u}))
    (fun j ↦ Join.left (⟨ULift.up j⟩ : Discrete FacePairIndex.{u})) (fun _ ↦ Join.edge _ _)

private def pairJoinCatIso : Cat.of PairJoin.{u} ≅ Cat.of FaceCospan.{u} where
  hom := pairJoinToCospan.toCatHom
  inv := cospanToPairJoin.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change pairJoinToCospan ⋙ cospanToPairJoin = 𝟭 _
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rcases x with ⟨⟨⟨j⟩⟩⟩ | ⟨⟨i⟩⟩
    · rfl
    · obtain rfl := Subsingleton.elim i 0
      rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    change cospanToPairJoin ⋙ pairJoinToCospan = 𝟭 _
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rcases x with ⟨_ | j⟩ <;> rfl

private theorem nerveJoinIso_inl (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclLeft A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl A B

private theorem nerveJoinIso_inr (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInr _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclRight A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr A B

/-- `N(Discrete {S, S′}) ⋆ Δ⁰ ≅ N(S → {s} ← S′)`. -/
private def faceCospanJoinIso :
    simplicialJoin (nerve (Discrete FacePairIndex.{u})) (Δ[0] : SSet.{u}) ≅
      nerve FaceCospan.{u} :=
  simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (stdSimplex.isoNerve.{u} 0)) ≪≫
    (nerveJoinIso (Discrete FacePairIndex.{u}) Point.{u}).symm ≪≫
      nerveFunctor.mapIso pairJoinCatIso

private theorem inl_faceCospanJoinIso :
    simplicialJoinInl _ _ ≫ faceCospanJoinIso.{u}.hom = nerveMap facePairInclusion.{u} := by
  change simplicialJoinInl _ _ ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso.{u} _ _).inv ≫ nerveMap pairJoinToCospan.{u} = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
    nerveJoinIso_inl, ← SimplicialObjectRestriction.nerveMap_comp]
  rfl

/-- The cospan vertex `{s}` of the face cospan. -/
@[expose] def faceCospanApex : (Δ[0] : SSet.{u}) ⟶ nerve FaceCospan.{u} :=
  (stdSimplex.isoNerve.{u} 0).hom ≫
    nerveMap ((Functor.const (ULift.{u} (Fin 1))).obj (AsSmall.up.obj (none : WalkingCospan)))

/-- `faceCospanApex` is the vertex `{s}` of the nerve of the face cospan. -/
theorem yonedaEquiv_faceCospanApex :
    SSet.yonedaEquiv faceCospanApex.{u} =
      nerveEquiv.symm ((AsSmall.up.obj (none : WalkingCospan)) : FaceCospan.{u}) :=
  ComposableArrows.ext₀ rfl

private theorem inr_faceCospanJoinIso :
    simplicialJoinInr _ _ ≫ faceCospanJoinIso.{u}.hom = faceCospanApex.{u} := by
  change simplicialJoinInr _ _ ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso.{u} _ _).inv ≫ nerveMap pairJoinToCospan.{u} = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, ← Category.assoc
    (simplicialJoinInr _ _), nerveJoinIso_inr, ← SimplicialObjectRestriction.nerveMap_comp]
  rfl

/-- The join associator, typed with the Book's joins. -/
private abbrev assocIso (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem inl_assocIso (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (assocIso X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

private theorem mapInr_assocIso (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (assocIso X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z

private theorem inr_assocIso (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ (assocIso X Y Z).hom =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  rw [← mapInr_assocIso, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- `(Δ⁰ ⋆ N(Discrete {S, S′})) ⋆ Δ⁰ ≅ Δ⁰ ⋆ N(S → {s} ← S′)`. -/
private def faceSquareJoinIso :
    simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete FacePairIndex.{u})))
        (Δ[0] : SSet.{u}) ≅
      simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) :=
  assocIso _ _ _ ≪≫ simplicialJoinBifunctor.mapIso ((Iso.refl _).prod faceCospanJoinIso)

private theorem inl_faceSquareJoinIso :
    simplicialJoinInl _ _ ≫ faceSquareJoinIso.{u}.hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap facePairInclusion.{u}) := by
  change simplicialJoinInl _ _ ≫ (assocIso.{u} _ _ _).hom ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ faceCospanJoinIso.{u}.hom) = _
  rw [reassoc_of% inl_assocIso, ← Functor.map_comp, prod_comp,
    Category.id_comp, inl_faceCospanJoinIso]

private theorem inr_faceSquareJoinIso :
    simplicialJoinInr _ _ ≫ faceSquareJoinIso.{u}.hom =
      faceCospanApex.{u} ≫ simplicialJoinInr _ _ := by
  change simplicialJoinInr _ _ ≫ (assocIso.{u} _ _ _).hom ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ faceCospanJoinIso.{u}.hom) = _
  rw [reassoc_of% inr_assocIso, simplicialJoinInr_naturality, reassoc_of% inr_faceCospanJoinIso]

/-- Restriction of a cone over the face cospan `S → {s} ← S′` to its two legs. -/
@[expose] def faceProductRestriction :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete FacePairIndex.{u})) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap facePairInclusion.{u})

/-- A square over the face cospan `S → {s} ← S′` whose cospan vertex is strongly final is a limit
diagram exactly when its two legs exhibit its cone point as a product. -/
theorem isLimitDiagram_faceCospan_iff_isProductDiagram {C : SSet.{u}} [C.Quasicategory]
    (σ : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C)
    (hσ : IsFinal C (SSet.yonedaEquiv (faceCospanApex ≫ simplicialJoinInr _ _ ≫ σ))) :
    IsLimitDiagram σ ↔ IsProductDiagram (faceProductRestriction ≫ σ) := by
  let ι := nerveMap facePairInclusion.{u}
  have hIndex : simplicialJoinInr _ _ ≫ faceProductRestriction.{u} = ι ≫ simplicialJoinInr _ _ :=
    simplicialJoinInr_naturality _ _
  have hl : categoricalEquivalences
      (simplicialOvercategoryRestrict faceProductRestriction.{u} (p := σ) rfl) :=
    categoricalEquivalences_restrict_of_joinIso faceSquareJoinIso inl_faceSquareJoinIso σ (by
      rw [reassoc_of% inr_faceSquareJoinIso]
      exact hσ)
  have hr : categoricalEquivalences
      (simplicialOvercategoryRestrict ι (p := simplicialJoinInr _ _ ≫ σ) rfl) :=
    categoricalEquivalences_restrict_of_joinIso faceCospanJoinIso inl_faceCospanJoinIso _ (by
      rw [reassoc_of% inr_faceCospanJoinIso]
      exact hσ)
  have hSq := SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_of_square
    (simplicialJoinInr _ _) (simplicialJoinInr _ _) faceProductRestriction ι hIndex σ _ rfl hl hr
  rw [← SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram,
    IsProductDiagram,
    ← SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram]
  exact hSq

/-! ### Group objects (HTT Definition 7.2.2.1 and Proposition 7.2.2.4) -/

/-- **HTT Definition 7.2.2.1 (pointed objects).** A pointed object of `C` is a morphism
`1 ⟶ X` of `C`, given as a map `Δ¹ ⟶ C`, whose source `1` is a final object. -/
@[expose] def IsPointedObject {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  IsFinal C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))

/-- **HTT Definition 7.2.2.1 (group objects).** A simplicial object `U` of `C` is a group object
when it is a groupoid object whose degree-zero term `U₀` is a final object of `C`. -/
@[expose] def IsGroupObject {C : SSet.{u}} (U : SimplicialObjectIn C) : Prop :=
  IsGroupoidObject U ∧ IsFinal C (SSet.yonedaEquiv (U.degree 0))

/-- The object property on `h(C^{Δᵒᵖ})` selecting the group objects of `C`. -/
@[expose] def groupObjectProperty (C : SSet.{u}) :
    ObjectProperty (simplicialObjectCategory C).HomotopyCategory := fun X ↦
  IsGroupObject (simplicialObjectVertexEquiv C (SSet.HomotopyCategory.objEquiv X))

/-- **HTT Definition 7.2.2.1.** The full subcategory `Grp(C) ⊆ C^{Δᵒᵖ}` spanned by the group
objects of `C`. -/
@[expose] def groupObjects (C : SSet.{u}) : (simplicialObjectCategory C).Subcomplex :=
  fullSubcategory (simplicialObjectCategory C) (groupObjectProperty C)

/-- A vertex of `C^{Δᵒᵖ}` lies in `groupObjects C` exactly when the corresponding simplicial
object is a group object. -/
theorem mem_groupObjects_obj_zero_iff {C : SSet.{u}} (x : (simplicialObjectCategory C) _⦋0⦌) :
    x ∈ (groupObjects C).obj (op ⦋0⦌) ↔ IsGroupObject (simplicialObjectVertexEquiv C x) := by
  rw [groupObjects, mem_fullSubcategory_obj_zero]
  rfl

/-- Every group object is a groupoid object, so `Grp(C) ⊆ Gpd(C)`. -/
theorem groupObjects_le_groupoidObjects (C : SSet.{u}) : groupObjects C ≤ groupoidObjects C :=
  fun _ _ hx v ↦ (hx v).1

/-- The cone `U(S) ← U([n]) → U(S′)` of a decomposition `[n] = S ∪ S′` with `S ∩ S′ = {s}`: the
restriction of the face square of Proposition 6.1.2.6 `(4'')` to its two legs. -/
@[expose] def faceProductDiagram {C : SSet.{u}} (U : SimplicialObjectIn C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete FacePairIndex.{u})) ⟶ C :=
  faceProductRestriction ≫ faceSquareDiagram U S T s h

/-- The common vertex of the face square of `S ∪ S′ = [n]` is `U({s}) = U₀`. -/
-- The proof unfolds private definitions of `SimplicialObjectFaceSquare`, `SimplexFaceDiagrams`
-- and `AugmentedSimplicialObjects` through `import all`: `squareShapeIso`, `squareData`,
-- `ordinalProjection` and `ordinaryIndexIso`. Changes to those definitions require changes here.
theorem faceCospanApex_faceSquareDiagram {C : SSet.{u}} (U : SimplicialObjectIn C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceCospanApex ≫ simplicialJoinInr _ _ ≫ faceSquareDiagram U S T s h = U.degree 0 := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  obtain ⟨hS, hT⟩ := Finset.mem_inter.1 hs
  have e1 : simplicialJoinInr Δ[0] (nerve FaceCospan.{u}) ≫
      SimplicialObjectRestriction.squareShapeIso.hom =
        nerveMap SimplicialObjectRestriction.cospanInclusion :=
    SimplicialObjectRestriction.squareShapeIso_inr
  have hΦ : faceCospanApex ≫ nerveMap SimplicialObjectRestriction.cospanInclusion ≫
      nerveMap (opOp SimplicialObjectRestriction.FaceSquare.{u}) ≫
        nerveMap (SimplicialObjectRestriction.squareData S T s hS hT ⋙
          SimplicialObjectRestriction.ordinalProjection Δ[n]).op =
        SSet.const (nerveVertex (op ⟨⦋0⦌⟩ : OrdinaryIndex.{u})) := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext₀ ?_
    rfl
  have key : faceCospanApex ≫ nerveMap SimplicialObjectRestriction.cospanInclusion ≫
      ((SimplicialObjectRestriction.nerveOppositeIso SimplicialObjectRestriction.FaceSquare).hom ≫
        opFunctor.map (nerveMap (SimplicialObjectRestriction.squareData S T s hS hT))) ≫
          SimplicialObjectRestriction.projection Δ[n] =
      SSet.const (nerveVertex (op ⟨⦋0⦌⟩ : OrdinaryIndex.{u})) ≫ ordinaryIndexIso.inv := by
    show faceCospanApex ≫ nerveMap SimplicialObjectRestriction.cospanInclusion ≫
      (nerveMap (opOp SimplicialObjectRestriction.FaceSquare.{u}) ≫
        (nerveOpIso SimplicialObjectRestriction.FaceSquare.{u}ᵒᵖ).hom ≫
          opFunctor.map (nerveMap (SimplicialObjectRestriction.squareData S T s hS hT))) ≫
            opFunctor.map (nerveMap (SimplicialObjectRestriction.ordinalProjection Δ[n])) =
      SSet.const (nerveVertex (op ⟨⦋0⦌⟩ : OrdinaryIndex.{u})) ≫ (nerveOpIso _).hom
    simp only [Category.assoc]
    rw [← Functor.map_comp, ← SimplicialObjectRestriction.nerveMap_comp,
      ← nerveMap_op_comp_nerveOpIso_hom, reassoc_of% hΦ]
  calc faceCospanApex ≫ simplicialJoinInr _ _ ≫ faceSquareDiagram U S T s h
      = (faceCospanApex ≫ (simplicialJoinInr Δ[0] (nerve FaceCospan.{u}) ≫
          SimplicialObjectRestriction.squareShapeIso.hom) ≫
          ((SimplicialObjectRestriction.nerveOppositeIso
            SimplicialObjectRestriction.FaceSquare).hom ≫
            opFunctor.map (nerveMap (SimplicialObjectRestriction.squareData S T s hS hT))) ≫
              SimplicialObjectRestriction.projection Δ[n]) ≫ U := rfl
    _ = (faceCospanApex ≫ nerveMap SimplicialObjectRestriction.cospanInclusion ≫
          ((SimplicialObjectRestriction.nerveOppositeIso
            SimplicialObjectRestriction.FaceSquare).hom ≫
            opFunctor.map (nerveMap (SimplicialObjectRestriction.squareData S T s hS hT))) ≫
              SimplicialObjectRestriction.projection Δ[n]) ≫ U :=
        congrArg (fun z ↦ (faceCospanApex ≫ z ≫
          ((SimplicialObjectRestriction.nerveOppositeIso
            SimplicialObjectRestriction.FaceSquare).hom ≫
            opFunctor.map (nerveMap (SimplicialObjectRestriction.squareData S T s hS hT))) ≫
              SimplicialObjectRestriction.projection Δ[n]) ≫ U) e1
    _ = U.degree 0 := by rw [key]; rfl

/-- **HTT Proposition 7.2.2.4.** A simplicial object `U` of an ∞-category `C` is a group object
exactly when `U₀` is a final object and, for every decomposition `[n] = S ∪ S′` with
`S ∩ S′ = {s}`, the two face maps `U(S) ← U([n]) → U(S′)` exhibit `U([n])` as a product of
`U(S)` and `U(S′)`. -/
theorem isGroupObject_iff_isProductDiagram {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupObject U ↔ IsFinal C (SSet.yonedaEquiv (U.degree 0)) ∧
      ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
        ∀ h : S ∩ T = {s}, IsProductDiagram (faceProductDiagram U S T s h) := by
  have hσ (h0 : IsFinal C (SSet.yonedaEquiv (U.degree 0))) {n : ℕ} (S T : Finset (Fin (n + 1)))
      (s : Fin (n + 1)) (h : S ∩ T = {s}) :
      IsFinal C (SSet.yonedaEquiv
        (faceCospanApex ≫ simplicialJoinInr _ _ ≫ faceSquareDiagram U S T s h)) := by
    rwa [faceCospanApex_faceSquareDiagram]
  constructor
  · rintro ⟨hG, h0⟩
    exact ⟨h0, fun n S T s hU h ↦
      (isLimitDiagram_faceCospan_iff_isProductDiagram _ (hσ h0 S T s h)).1 (hG n S T s hU h)⟩
  · rintro ⟨h0, hP⟩
    exact ⟨fun n S T s hU h ↦
      (isLimitDiagram_faceCospan_iff_isProductDiagram _ (hσ h0 S T s h)).2 (hP n S T s hU h), h0⟩

/-! ### Corollary 7.2.2.5 -/

-- `faceSquareDiagram` is not exposed; this `rfl` unfolds it through `import all`.
private theorem faceSquareDiagram_comp {C D : SSet.{u}} (U : SimplicialObjectIn C) (f : C ⟶ D)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceSquareDiagram (U ≫ f) S T s h = faceSquareDiagram U S T s h ≫ f :=
  rfl

/-- The product cones of `U ≫ f` are the images of those of `U`. -/
theorem faceProductDiagram_comp {C D : SSet.{u}} (U : SimplicialObjectIn C) (f : C ⟶ D)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceProductDiagram (U ≫ f) S T s h = faceProductDiagram U S T s h ≫ f := by
  rw [faceProductDiagram, faceProductDiagram, faceSquareDiagram_comp, Category.assoc]

/-- **HTT Corollary 7.2.2.5.** A functor between ∞-categories that preserves finite products
carries group objects to group objects. -/
theorem IsGroupObject.comp_of_preservesFiniteProductDiagrams {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : PreservesFiniteProductDiagrams f)
    {U : SimplicialObjectIn C} (hU : IsGroupObject U) : IsGroupObject (U ≫ f) := by
  obtain ⟨h0, hP⟩ := (isGroupObject_iff_isProductDiagram U).1 hU
  refine (isGroupObject_iff_isProductDiagram (U ≫ f)).2 ⟨?_, fun n S T s hU h ↦ ?_⟩
  · rw [SimplicialObjectIn.degree_comp, SSet.yonedaEquiv_comp]
    exact hf.isFinal_image h0
  · rw [faceProductDiagram_comp]
    exact hf FacePairIndex _ (hP n S T s hU h)

/-- The functor `C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}` induced by `f` acts on simplicial objects by
postcomposition with `f`. -/
theorem simplicialObjectVertexEquiv_ihom_map {C D : SSet.{u}} (f : C ⟶ D)
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    simplicialObjectVertexEquiv D (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x) =
      simplicialObjectVertexEquiv C x ≫ f := by
  have h : SSet.yonedaEquiv.symm (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm x ≫ (ihom (simplexCategoryNerve.{u}).op).map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change _ ≫ MonoidalClosed.uncurry _ = (_ ≫ MonoidalClosed.uncurry _) ≫ f
  rw [h, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- **HTT Corollary 7.2.2.5**, for the induced functor: a map of ∞-categories preserving finite
products carries `Grp(C)` into `Grp(D)` under `C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}`. -/
theorem range_groupObjects_ihom_map_le {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : PreservesFiniteProductDiagrams f) :
    SSet.Subcomplex.range ((groupObjects C).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map f) ≤
      groupObjects D := by
  refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
  change IsGroupObject (simplicialObjectVertexEquiv D
    (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) x.val))
  rw [simplicialObjectVertexEquiv_ihom_map]
  exact ((mem_groupObjects_obj_zero_iff x.val).1 x.property).comp_of_preservesFiniteProductDiagrams
    hf

/-! ### Full subcategories (Corollary 7.2.2.6) -/

/-- **HTT Corollary 7.2.2.6.** Let `D ⊆ C` be a full subcategory of an ∞-category stable under
finite products. A simplicial object of `D` is a group object of `D` exactly when it is a group
object of `C`. The implication from `C` to `D` holds for every full subcategory. -/
theorem isGroupObject_fullSubcategory_iff {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderFiniteProductDiagrams P)
    (U : SimplicialObjectIn (fullSubcategory C P)) :
    IsGroupObject U ↔ IsGroupObject (U ≫ (fullSubcategory C P).ι) := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory P
  refine ⟨IsGroupObject.comp_of_preservesFiniteProductDiagrams
    (preservesFiniteProductDiagrams_fullSubcategory_ι hP), fun hU ↦ ?_⟩
  obtain ⟨h0, hProd⟩ := (isGroupObject_iff_isProductDiagram _).1 hU
  refine (isGroupObject_iff_isProductDiagram U).2 ⟨?_, fun n S T s hST h ↦ ?_⟩
  · rw [SimplicialObjectIn.degree_comp, SSet.yonedaEquiv_comp,
      isFinal_iff_isProductDiagram_emptyProductCone, ← emptyProductCone_comp] at h0
    rw [isFinal_iff_isProductDiagram_emptyProductCone]
    exact isLimitDiagram_of_fullSubcategory P _ h0
  · have h' := hProd n S T s hST h
    rw [faceProductDiagram_comp] at h'
    exact isLimitDiagram_of_fullSubcategory P _ h'

/-- **HTT Corollary 7.2.2.6**, with the printed hypotheses: `C` admits finite products and every
product in `C` of a finite family of objects of `D` lies in `D`. -/
theorem isGroupObject_fullSubcategory_iff_of_admitsFiniteProducts {C : SSet.{u}}
    [C.Quasicategory] (hC : AdmitsFiniteProducts C) {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ (A : Type u) [Finite A]
      (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C), IsProductDiagram g →
        SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ g) ≤ fullSubcategory C P →
          P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ g))))
    (U : SimplicialObjectIn (fullSubcategory C P)) :
    IsGroupObject U ↔ IsGroupObject (U ≫ (fullSubcategory C P).ι) :=
  isGroupObject_fullSubcategory_iff
    (isStableUnderFiniteProductDiagrams_of_admitsFiniteProducts hC hP) U

end

end HigherToposTheory
