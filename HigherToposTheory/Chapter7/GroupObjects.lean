module

public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter6.FaceWedgePullbackComparison
public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter1.FullSubcategory
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.SimplexFaceDiagrams
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.KappaSmallColimits
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter2.InfinityColimits
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.NerveJoin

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
  (`isLimitDiagram_iff_isProductDiagram_of_isFinal`). The proof compares the two restrictions of
  cones through `trivialKanFibrations_restrict_inl_of_isFinal`: for a cone `Q : M ⋆ Δ⁰ ⟶ C`
  whose cone point is final, restricting cones on `Q` to cones on `Q|M` is a trivial Kan
  fibration.
* **Corollary 7.2.2.5.** `IsGroupObject.comp_of_preservesFiniteProductDiagrams`, for maps
  preserving finite product diagrams (`PreservesFiniteProductDiagrams`), and
  `range_groupObjects_ihom_map_le` for the induced functor `C^{Δᵒᵖ} ⟶ D^{Δᵒᵖ}`. Final objects
  are the products of the empty family (`isLimitDiagram_iff_isFinal_of_isInitial`), so such maps
  preserve them (`PreservesFiniteProductDiagrams.isFinal_image`).
* **Corollary 7.2.2.6.** `isGroupObject_fullSubcategory_iff`, for a full subcategory stable
  under finite products (`IsStableUnderFiniteProductDiagrams`: every finite family of its objects
  has a product in the ambient ∞-category with cone point in the subcategory), and
  `isGroupObject_fullSubcategory_iff_of_admitsFiniteProducts` with the printed hypotheses
  (`AdmitsFiniteProducts`, and every such product lies in the subcategory). The inclusion
  preserves finite products (`preservesFiniteProductDiagrams_fullSubcategory_ι`), and a cone in
  the full subcategory that is a limit in the ambient ∞-category is a limit in the full
  subcategory (`isLimitDiagram_of_fullSubcategory`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (IsFinal nerveJoinIso)
open HigherToposTheory.SimplicialObjectRestriction (FaceCospan faceSquareDiagram)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Restriction of cones whose cone point is final -/

/-- Let `Q : M ⋆ Δ⁰ ⟶ C` be a diagram whose cone point goes to a strongly final vertex of `C`.
Restricting cones on `Q` to cones on its base `M` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrict_inl_of_isFinal {M C : SSet.{u}}
    (Q : simplicialJoin M (Δ[0] : SSet.{u}) ⟶ C)
    (hQ : IsFinal C (SSet.yonedaEquiv (simplicialJoinInr M Δ[0] ≫ Q))) :
    trivialKanFibrations
      (simplicialOvercategoryRestrict (simplicialJoinInl M Δ[0]) (p := Q) rfl) := by
  let c := simplicialJoinInr M (Δ[0] : SSet.{u}) ≫ Q
  have hc : SSet.const (SSet.yonedaEquiv c) = c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hπ : (monomorphisms SSet.{u}).rlp (simplicialOvercategoryProjection c) := by
    rw [SSet.rlp_monomorphisms]
    have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hQ
    rwa [hc] at h
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  intro A B j hj
  have : Mono j := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let α := mixedAssoc.{u}
  let a' := simplicialOvercategoryHomEquiv Q A a
  let b' := simplicialOvercategoryHomEquiv (simplicialJoinInl M Δ[0] ≫ Q) B b
  let F := (α A M Δ[0]).hom ≫ a'.val
  have hF : simplicialJoinInr (simplicialJoin A M) Δ[0] ≫ F = c := by
    dsimp only [F, α, c]
    rw [reassoc_of% inr_mixedAssoc, a'.property]
  let f := (simplicialOvercategoryHomEquiv c (simplicialJoin A M)).symm ⟨F, hF⟩
  have hf : (simplicialOvercategoryHomEquiv c (simplicialJoin A M) f).val = F := by
    simp only [f, Equiv.apply_symm_apply]
  let jM := simplicialJoinBifunctor.map (j ×ₘ 𝟙 M)
  have : Mono jM := LeanFormalizations.Quasicategories.simplicialJoin_map_mono j (𝟙 M)
  have hw : f ≫ simplicialOvercategoryProjection c = jM ≫ b'.val := by
    rw [simplicialOvercategoryProjection_homEquiv, hf]
    have hs := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv
      (simplicialJoinInl M Δ[0] ≫ Q) A z).val) sq.w
    rw [simplicialOvercategoryHomEquiv_restrict] at hs
    rw [simplicialOvercategoryHomEquiv_naturality] at hs
    dsimp only [F, α]
    rw [reassoc_of% inl_mixedAssoc]
    exact hs
  obtain ⟨ℓ⟩ := ((hπ jM (monomorphisms.infer_property jM)).sq_hasLift ⟨hw⟩).exists_lift
  let L' := (simplicialOvercategoryHomEquiv c (simplicialJoin B M) ℓ.l).val
  let L := (α B M Δ[0]).inv ≫ L'
  have hL : simplicialJoinInr B (simplicialJoin M Δ[0]) ≫ L = Q := by
    have h1 : simplicialJoinInr B (simplicialJoin M Δ[0]) ≫ (α B M Δ[0]).inv =
        simplicialJoinBifunctor.map (simplicialJoinInr B M ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq]
      exact (mapInr_mixedAssoc B M Δ[0]).symm
    have h2 : simplicialJoinInr B M = simplicialJoinInr A M ≫ jM :=
      ((simplicialJoinInr_naturality j (𝟙 M)).trans (Category.id_comp _)).symm
    have h3 : simplicialJoinInr A (simplicialJoin M Δ[0]) =
        simplicialJoinBifunctor.map (simplicialJoinInr A M ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (α A M Δ[0]).hom :=
      (mapInr_mixedAssoc A M Δ[0]).symm
    have h4 : simplicialJoinInr B M ≫ ℓ.l = simplicialJoinInr A M ≫ f :=
      (congrArg (· ≫ ℓ.l) h2).trans (by rw [Category.assoc, ℓ.fac_left])
    dsimp only [L, L']
    rw [reassoc_of% h1, ← simplicialOvercategoryHomEquiv_naturality, h4,
      simplicialOvercategoryHomEquiv_naturality, hf]
    dsimp only [F]
    rw [← Category.assoc, ← h3]
    exact a'.property
  let l := (simplicialOvercategoryHomEquiv Q B).symm ⟨L, hL⟩
  have hl : (simplicialOvercategoryHomEquiv Q B l).val = L := by
    simp only [l, Equiv.apply_symm_apply]
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply (simplicialOvercategoryHomEquiv Q A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hl]
    have hn : simplicialJoinBifunctor.map (j ×ₘ 𝟙 (simplicialJoin M Δ[0])) ≫ (α B M Δ[0]).inv =
        (α A M Δ[0]).inv ≫ simplicialJoinBifunctor.map (jM ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc, mixedAssoc_naturality, Iso.inv_hom_id_assoc]
      congr 2
      exact (CategoryTheory.Functor.map_id _ _).symm
    dsimp only [L, L']
    rw [reassoc_of% hn, ← simplicialOvercategoryHomEquiv_naturality, ℓ.fac_left, hf]
    dsimp only [F]
    rw [Iso.inv_hom_id_assoc]
  · apply (simplicialOvercategoryHomEquiv (simplicialJoinInl M Δ[0] ≫ Q) B).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, hl]
    have hi : simplicialJoinBifunctor.map (𝟙 B ×ₘ simplicialJoinInl M Δ[0]) ≫ (α B M Δ[0]).inv =
        simplicialJoinInl (simplicialJoin B M) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (inl_mixedAssoc B M Δ[0]).symm
    dsimp only [L, L']
    rw [reassoc_of% hi, ← simplicialOvercategoryProjection_homEquiv]
    exact ℓ.fac_right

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
    PointwiseKanExtension.isIso_overcategoryRestrict e.hom Q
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
def faceCospanApex : (Δ[0] : SSet.{u}) ⟶ nerve FaceCospan.{u} :=
  (stdSimplex.isoNerve.{u} 0).hom ≫
    nerveMap ((Functor.const Point.{u}).obj (AsSmall.up.obj (none : WalkingCospan)))

private theorem inr_faceCospanJoinIso :
    simplicialJoinInr _ _ ≫ faceCospanJoinIso.{u}.hom = faceCospanApex.{u} := by
  change simplicialJoinInr _ _ ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso.{u} _ _).inv ≫ nerveMap pairJoinToCospan.{u} = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, ← Category.assoc
    (simplicialJoinInr _ _), nerveJoinIso_inr, ← SimplicialObjectRestriction.nerveMap_comp]
  rfl

/-- `(Δ⁰ ⋆ N(Discrete {S, S′})) ⋆ Δ⁰ ≅ Δ⁰ ⋆ N(S → {s} ← S′)`. -/
private def faceSquareJoinIso :
    simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete FacePairIndex.{u})))
        (Δ[0] : SSet.{u}) ≅
      simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) :=
  mixedAssoc _ _ _ ≪≫ simplicialJoinBifunctor.mapIso ((Iso.refl _).prod faceCospanJoinIso)

private theorem inl_faceSquareJoinIso :
    simplicialJoinInl _ _ ≫ faceSquareJoinIso.{u}.hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap facePairInclusion.{u}) := by
  change simplicialJoinInl _ _ ≫ (mixedAssoc.{u} _ _ _).hom ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ faceCospanJoinIso.{u}.hom) = _
  rw [reassoc_of% inl_mixedAssoc, ← Functor.map_comp, prod_comp,
    Category.id_comp, inl_faceCospanJoinIso]

private theorem inr_faceSquareJoinIso :
    simplicialJoinInr _ _ ≫ faceSquareJoinIso.{u}.hom =
      faceCospanApex.{u} ≫ simplicialJoinInr _ _ := by
  change simplicialJoinInr _ _ ≫ (mixedAssoc.{u} _ _ _).hom ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ faceCospanJoinIso.{u}.hom) = _
  rw [reassoc_of% inr_mixedAssoc, simplicialJoinInr_naturality, reassoc_of% inr_faceCospanJoinIso]

/-- Restriction of a cone over the face cospan `S → {s} ← S′` to its two legs. -/
@[expose] def faceProductRestriction :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete FacePairIndex.{u})) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap facePairInclusion.{u})

/-- A square over the face cospan whose cospan vertex is strongly final is a limit diagram exactly
when its two legs exhibit its cone point as a product. -/
theorem isLimitDiagram_iff_isProductDiagram_of_isFinal {C : SSet.{u}} [C.Quasicategory]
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
      (isLimitDiagram_iff_isProductDiagram_of_isFinal _ (hσ h0 S T s h)).1 (hG n S T s hU h)⟩
  · rintro ⟨h0, hP⟩
    exact ⟨fun n S T s hU h ↦
      (isLimitDiagram_iff_isProductDiagram_of_isFinal _ (hσ h0 S T s h)).2 (hP n S T s hU h), h0⟩

/-! ### Final objects as empty products -/

/-- The overcategory projection of a diagram on an initial shape is an isomorphism. This follows
the proof of the private lemma of the same name in
`HigherToposTheory.Chapter5.TruncatedMorphisms`. -/
private theorem isIso_simplicialOvercategoryProjection_of_isInitial {E C : SSet.{u}}
    (hE : Limits.IsInitial E) (p : E ⟶ C) :
    IsIso (simplicialOvercategoryProjection p) := by
  have hInlIso (T : SSet.{u}) : IsIso (simplicialJoinInl T E) :=
    (simplicialJoinRightUnitIso hE T).isIso_hom
  let invMap : C ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p C).symm
      ⟨inv (simplicialJoinInl C E), hE.hom_ext _ _⟩
  have hRI : invMap ≫ simplicialOvercategoryProjection p = 𝟙 C := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply, IsIso.hom_inv_id]
  have hLI : simplicialOvercategoryProjection p ≫ invMap = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv p (simplicialOvercategory p)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    apply (cancel_epi (simplicialJoinInl (simplicialOvercategory p) E)).1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
    exact (Category.id_comp _).symm.trans (simplicialOvercategoryProjection_homEquiv p (𝟙 _))
  exact ⟨⟨invMap, hLI, hRI⟩⟩

/-- A cone over an empty diagram is a limit diagram exactly when its cone point is final. -/
theorem isLimitDiagram_iff_isFinal_of_isInitial {K C : SSet.{u}} (hK : Limits.IsInitial K)
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram g ↔
      IsFinal C (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ g)) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ g
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨g, rfl⟩
  have : IsIso (simplicialOvercategoryProjection p) :=
    isIso_simplicialOvercategoryProjection_of_isInitial hK p
  have hproj : (simplicialOvercategoryProjection p).app (op ⦋0⦌) c =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ g) := by
    have h1 := simplicialOvercategoryProjection_homEquiv p
      ((simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : SSet.yonedaEquiv.symm c = (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨g, rfl⟩
    rw [← h1, ← h2, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change IsFinal (simplicialOvercategory p) c ↔ _
  rw [← hproj]
  constructor
  · intro h
    exact h.map_iso (asIso (simplicialOvercategoryProjection p))
  · intro h
    have h' := h.map_iso (asIso (simplicialOvercategoryProjection p)).symm
    change IsFinal _ ((asIso (simplicialOvercategoryProjection p)).inv.app (op ⦋0⦌)
      ((asIso (simplicialOvercategoryProjection p)).hom.app (op ⦋0⦌) c)) at h'
    rwa [Iso.hom_inv_id_app_apply] at h'

/-- The cone over the empty family with cone point `x`. -/
private def emptyProductCone {C : SSet.{u}} (x : C _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete PEmpty.{u + 1})) ⟶ C :=
  (simplicialJoinRightUnitIso isInitialNerveDiscretePEmpty Δ[0]).inv ≫ SSet.yonedaEquiv.symm x

private theorem inl_emptyProductCone {C : SSet.{u}} (x : C _⦋0⦌) :
    simplicialJoinInl _ _ ≫ emptyProductCone x = SSet.yonedaEquiv.symm x := by
  rw [emptyProductCone, ← simplicialJoinRightUnitIso_hom isInitialNerveDiscretePEmpty,
    Iso.hom_inv_id_assoc]

private theorem emptyProductCone_comp {C D : SSet.{u}} (x : C _⦋0⦌) (f : C ⟶ D) :
    emptyProductCone x ≫ f = emptyProductCone (f.app (op ⦋0⦌) x) := by
  rw [emptyProductCone, emptyProductCone, Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A vertex is final exactly when it is a product of the empty family. -/
private theorem isFinal_iff_isProductDiagram_emptyProductCone {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsProductDiagram (emptyProductCone x) := by
  rw [IsProductDiagram, isLimitDiagram_iff_isFinal_of_isInitial isInitialNerveDiscretePEmpty,
    inl_emptyProductCone, Equiv.apply_symm_apply]

/-! ### Corollary 7.2.2.5 -/

/-- A map `f : C ⟶ D` preserves finite products if it carries every product diagram of a
finite family of objects of `C` to a product diagram in `D`. -/
@[expose] def PreservesFiniteProductDiagrams {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ (A : Type u) [Finite A] (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C),
    IsProductDiagram g → IsProductDiagram (g ≫ f)

/-- A map preserving finite products preserves final objects, the products of the empty
family. -/
theorem PreservesFiniteProductDiagrams.isFinal_image {C D : SSet.{u}} {f : C ⟶ D}
    (hf : PreservesFiniteProductDiagrams f) {x : C _⦋0⦌} (hx : IsFinal C x) :
    IsFinal D (f.app (op ⦋0⦌) x) := by
  rw [isFinal_iff_isProductDiagram_emptyProductCone] at hx ⊢
  rw [← emptyProductCone_comp]
  exact hf PEmpty _ hx

/-- The degree-`n` term of `U ≫ f` is the image of that of `U`. -/
theorem SimplicialObjectIn.degree_comp {C D : SSet.{u}} (U : SimplicialObjectIn C) (f : C ⟶ D)
    (n : ℕ) : SimplicialObjectIn.degree (U ≫ f) n = U.degree n ≫ f := by
  simp only [SimplicialObjectIn.degree, Category.assoc]

/-- Every term of a constant simplicial object is its value. -/
theorem SimplicialObjectIn.degree_const {C : SSet.{u}} (x : C _⦋0⦌) (n : ℕ) :
    SimplicialObjectIn.degree (SSet.const x : SimplicialObjectIn C) n = SSet.const x := by
  simp only [SimplicialObjectIn.degree, SSet.comp_const]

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

/-- Postcomposition sends the vertex of `Y_{/p}` classified by a cone to the vertex classified by
the composite cone. -/
private theorem simplicialOvercategoryVertexEquiv_postcomp {K Y C : SSet.{u}} (p : K ⟶ Y)
    (F : Y ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (p ≫ F)
      ((simplicialOvercategoryPostcomp p F).app (op ⦋0⦌) c)).val =
        (simplicialOvercategoryVertexEquiv p c).val ≫ F := by
  rw [simplicialOvercategoryVertexEquiv_apply, simplicialOvercategoryVertexEquiv_apply]
  have h : SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p F).app (op ⦋0⦌) c) =
      SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryPostcomp p F := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h, simplicialOvercategoryHomEquiv_postcomp]

/-- A cone on `p` is a limit diagram exactly when the vertex of `C_{/p}` it classifies is
final. -/
private theorem isLimitDiagram_iff_isFinal_vertex {K C : SSet.{u}} (p : K ⟶ C)
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (hg : simplicialJoinInr _ _ ≫ g = p) :
    IsLimitDiagram g ↔
      IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨g, hg⟩) := by
  have h :=
    isInfinityLimit_iff_isLimitDiagram p ((simplicialOvercategoryVertexEquiv p).symm ⟨g, hg⟩)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **Dual of HTT Remark 1.2.13.7 for cones.** A cone in a full subcategory which is a limit
diagram in the ambient simplicial set is a limit diagram in the full subcategory. -/
theorem isLimitDiagram_of_fullSubcategory {K C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ fullSubcategory C P)
    (hg : IsLimitDiagram (g ≫ (fullSubcategory C P).ι)) : IsLimitDiagram g := by
  let D := fullSubcategory C P
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ g
  let Φ := simplicialOvercategoryPostcomp p D.ι
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨g, rfl⟩
  have hc : IsFinal (simplicialOvercategory (p ≫ D.ι)) (Φ.app (op ⦋0⦌) c) := by
    have h := isInfinityLimit_iff_isLimitDiagram (p ≫ D.ι) (Φ.app (op ⦋0⦌) c)
    rw [simplicialOvercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply] at h
    exact h.2 hg
  have w : Φ ≫ simplicialOvercategoryProjection (p ≫ D.ι) =
      simplicialOvercategoryProjection p ≫ D.ι :=
    simplicialOvercategoryChange_projection p (𝟙 K) D.ι (Category.id_comp _)
  refine (isLimitDiagram_iff_isFinal_vertex p g rfl).2 ?_
  intro n f hf
  obtain ⟨G, hG⟩ := hc n (f ≫ Φ) (by
    change Φ.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
    rw [hf])
  let E := (simplicialOvercategoryHomEquiv (p ≫ D.ι) Δ[n + 1] G).val
  have hE : SSet.Subcomplex.range E ≤ D := by
    refine simplicialJoin_range_le_fullSubcategory P E ?_ ?_
    · dsimp only [E]
      rw [← simplicialOvercategoryProjection_homEquiv]
      refine range_le_fullSubcategory_of_boundary P _ fun t ↦ ?_
      have ht := ConcreteCategory.congr_hom (congr_app (congrArg
        (· ≫ simplicialOvercategoryProjection (p ≫ D.ι)) hG) (op ⦋0⦌)) t
      simp only [Category.assoc] at ht
      rw [w] at ht
      change (G ≫ simplicialOvercategoryProjection (p ≫ D.ι)).app (op ⦋0⦌) t.val = _ at ht
      rw [ht]
      exact (mem_fullSubcategory_obj_zero P _).1
        ((f ≫ simplicialOvercategoryProjection p).app (op ⦋0⦌) t).property
    · dsimp only [E]
      rw [(simplicialOvercategoryHomEquiv (p ≫ D.ι) Δ[n + 1] G).property]
      rintro k _ ⟨x, rfl⟩
      exact (p.app k x).property
  let E' := SSet.Subcomplex.lift E hE
  have hE' : E' ≫ D.ι = E := SSet.Subcomplex.lift_ι _ _
  have hE'r : simplicialJoinInr _ _ ≫ E' = p := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, hE']
    exact (simplicialOvercategoryHomEquiv (p ≫ D.ι) Δ[n + 1] G).property
  refine ⟨(simplicialOvercategoryHomEquiv p Δ[n + 1]).symm ⟨E', hE'r⟩, ?_⟩
  apply (simplicialOvercategoryHomEquiv p _).injective
  apply Subtype.ext
  apply (cancel_mono D.ι).1
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc, hE',
    ← simplicialOvercategoryHomEquiv_postcomp, ← hG, simplicialOvercategoryHomEquiv_naturality]

/-- Let `g` and `d` be limit cones in `Y` over the same diagram. If a map `F : Y ⟶ C` to an
∞-category carries `d` to a limit cone, it carries `g` to a limit cone. -/
private theorem isLimitDiagram_comp_of_isLimitDiagram_comp {K Y C : SSet.{u}} [C.Quasicategory]
    (F : Y ⟶ C) {g d : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y}
    (hgd : simplicialJoinInr _ _ ≫ g = simplicialJoinInr _ _ ≫ d)
    (hg : IsLimitDiagram g) (hd : IsLimitDiagram d) (hdF : IsLimitDiagram (d ≫ F)) :
    IsLimitDiagram (g ≫ F) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ d
  let Φ := simplicialOvercategoryPostcomp p F
  let cg := (simplicialOvercategoryVertexEquiv p).symm ⟨g, hgd⟩
  let cd := (simplicialOvercategoryVertexEquiv p).symm ⟨d, rfl⟩
  have key (c : (simplicialOvercategory p) _⦋0⦌) :
      IsFinal (simplicialOvercategory (p ≫ F)) (Φ.app (op ⦋0⦌) c) ↔
        IsLimitDiagram ((simplicialOvercategoryVertexEquiv p c).val ≫ F) := by
    rw [← simplicialOvercategoryVertexEquiv_postcomp]
    exact isInfinityLimit_iff_isLimitDiagram _ _
  have hcg : IsFinal (simplicialOvercategory p) cg :=
    (isLimitDiagram_iff_isFinal_vertex p g hgd).1 hg
  have hcd : IsFinal (simplicialOvercategory p) cd :=
    (isLimitDiagram_iff_isFinal_vertex p d rfl).1 hd
  obtain ⟨tg⟩ := (SimplicialMap.isHFinal_of_isFinal hcg).isTerminal_homotopyCategory
  obtain ⟨td⟩ := (SimplicialMap.isHFinal_of_isFinal hcd).isTerminal_homotopyCategory
  let e : SSet.HomotopyCategory.mk (Φ.app (op ⦋0⦌) cg) ≅
      SSet.HomotopyCategory.mk (Φ.app (op ⦋0⦌) cd) :=
    eqToIso (SSet.mapHomotopyCategory_obj_mk Φ cg).symm ≪≫
      (SSet.mapHomotopyCategory Φ).mapIso (tg.uniqueUpToIso td) ≪≫
        eqToIso (SSet.mapHomotopyCategory_obj_mk Φ cd)
  have : (simplicialOvercategory (p ≫ F)).Quasicategory := quasicategory_simplicialOvercategory _
  have hFd : IsFinal _ (Φ.app (op ⦋0⦌) cd) :=
    (key cd).2 (by rw [Equiv.apply_symm_apply]; exact hdF)
  have hFg := (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hFd)
  have h := (key cg).1 ((SimplicialMap.isHFinal_iff_isFinal _).1 hFg)
  rwa [Equiv.apply_symm_apply] at h

/-- A simplicial set `C` admits finite products if every diagram indexed by a finite set has a
product. -/
@[expose] def AdmitsFiniteProducts (C : SSet.{u}) : Prop :=
  ∀ (A : Type u) [Finite A] (p : nerve (Discrete A) ⟶ C),
    ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
      simplicialJoinInr _ _ ≫ g = p ∧ IsProductDiagram g

/-- The full subcategory of `C` spanned by `P` is stable under finite products: every finite family
of its objects has a product in `C` whose cone point lies in the full subcategory. -/
@[expose] def IsStableUnderFiniteProductDiagrams {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ (A : Type u) [Finite A] (p : nerve (Discrete A) ⟶ C),
    SSet.Subcomplex.range p ≤ fullSubcategory C P →
      ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
        simplicialJoinInr _ _ ≫ g = p ∧ IsProductDiagram g ∧
          P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ g)))

/-- If `C` admits finite products and every product diagram in `C` of a finite family of objects
of the full subcategory has its cone point there, then the full subcategory is stable under finite
products. -/
theorem isStableUnderFiniteProductDiagrams_of_admitsFiniteProducts {C : SSet.{u}}
    (hC : AdmitsFiniteProducts C) {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ (A : Type u) [Finite A]
      (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C), IsProductDiagram g →
        SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ g) ≤ fullSubcategory C P →
          P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ g)))) :
    IsStableUnderFiniteProductDiagrams P := by
  intro A _ p hp
  obtain ⟨g, hg, hgl⟩ := hC A p
  exact ⟨g, hg, hgl, hP A g hgl (by rw [hg]; exact hp)⟩

/-- The inclusion of a full subcategory stable under finite products into an ∞-category preserves
finite products. -/
theorem preservesFiniteProductDiagrams_fullSubcategory_ι {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderFiniteProductDiagrams P) :
    PreservesFiniteProductDiagrams (fullSubcategory C P).ι := by
  intro A _ g hg
  let D := fullSubcategory C P
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ g
  have hpD : SSet.Subcomplex.range (p ≫ D.ι) ≤ D := by
    rintro k _ ⟨x, rfl⟩
    exact (p.app k x).property
  obtain ⟨d, hd, hdl, hapex⟩ := hP A (p ≫ D.ι) hpD
  have hr : SSet.Subcomplex.range d ≤ D := by
    refine simplicialJoin_range_le_fullSubcategory P d ?_ (by rw [hd]; exact hpD)
    refine range_le_fullSubcategory_of_vertices P _ fun x ↦ ?_
    have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply stdSimplex.ext
      intro t
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hx, ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact hapex
  let d' := SSet.Subcomplex.lift d hr
  have hd' : d' ≫ D.ι = d := SSet.Subcomplex.lift_ι _ _
  have hd'l : IsLimitDiagram d' := isLimitDiagram_of_fullSubcategory P d' (by rw [hd']; exact hdl)
  have hgd : simplicialJoinInr _ _ ≫ g = simplicialJoinInr _ _ ≫ d' := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, Category.assoc, hd', hd]
    rfl
  exact isLimitDiagram_comp_of_isLimitDiagram_comp D.ι hgd hg hd'l (by rw [hd']; exact hdl)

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
