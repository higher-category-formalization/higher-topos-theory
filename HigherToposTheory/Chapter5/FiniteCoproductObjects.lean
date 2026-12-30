module

public import HigherToposTheory.Chapter4.KappaSmallColimits
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.HomotopicCones
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.HomotopyReflection
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# The finite coproducts of a collection of objects

Let `S` be a collection of objects of an ∞-category `C`. The objects of `C` which are coproducts of
finitely many objects of `S` form a class `finiteCoproductsOf S`. It contains `S`, it is stable
under isomorphism in the homotopy category, and it is stable under finite coproducts
(`finiteCoproductsOf_coproduct`, from HTT Proposition 4.4.1.1).

Suppose that `C` is locally small and has finite coproducts, and that the full subcategory on `S` is
essentially small. Then there is a small ∞-category `D` with a fully faithful functor to `C` whose
essential image is `finiteCoproductsOf S` (`exists_smallModel_finiteCoproductsOf`). HTT uses this in
[HTT Proposition 5.5.8.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=532), April 2017,
printed p. 514, where `D` is a minimal model of the full subcategory on `finiteCoproductsOf S`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ProductPreservingLocalization IndAmbient

/-- The vertex of the nerve of a set given by an element. -/
private abbrev pt {T : Type v} (t : T) : (nerve (Discrete T)) _⦋0⦌ :=
  (Functor.const _).obj ⟨t⟩

variable {C : SSet.{v}} [C.Quasicategory] {S : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
/-- The objects of `C` which are coproducts of finitely many objects of `S`. -/
@[expose] def finiteCoproductsOf (S : ObjectProperty C.HomotopyCategory) :
    ObjectProperty C.HomotopyCategory := fun x ↦
  ∃ (A : Type v) (_ : Finite A) (q : simplicialRightCone (nerve (Discrete A)) ⟶ C),
    IsCoproductDiagram q ∧ colimitConeApex q = HomotopyCategory.objEquiv x ∧
      ∀ a, S (HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) a))

/-- Finite coproducts are closed under isomorphism in the homotopy category. -/
theorem finiteCoproductsOf_of_iso {x y : C.HomotopyCategory} (e : x ≅ y)
    (hx : finiteCoproductsOf S x) : finiteCoproductsOf S y := by
  obtain ⟨A, hA, q, hq, hqx, hS⟩ := hx
  obtain ⟨q', hb, hq', hy⟩ := IsColimitDiagram.exists_apex_eq hq (y := HomotopyCategory.objEquiv y)
    (eqToIso (congrArg HomotopyCategory.mk hqx) ≪≫ e)
  exact ⟨A, hA, q', hq', hy, hb ▸ hS⟩

/-- The restriction of a colimit cone along an isomorphism of its shape. -/
private theorem isColimitDiagram_reindex {K L : SSet.{v}} (e : L ≅ K)
    {q : simplicialRightCone K ⟶ C}
    (hq : IsColimitDiagram q) : IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ q) :=
  (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) q).1 hq

omit [C.Quasicategory] in
private theorem reindex_base {K L : SSet.{v}} (e : L ⟶ K) (q : simplicialRightCone K ⟶ C) :
    simplicialRightConeDiagram.app L ≫ simplicialRightConeFunctor.map e ≫ q =
      e ≫ simplicialRightConeDiagram.app K ≫ q := by
  have := (simplicialRightConeDiagram.naturality e).symm
  exact (reassoc_of% this) q

omit [C.Quasicategory] in
private theorem reindex_apex {K L : SSet.{v}} (e : L ⟶ K) (q : simplicialRightCone K ⟶ C) :
    colimitConeApex (simplicialRightConeFunctor.map e ≫ q) = colimitConeApex q := by
  have hp : simplicialRightConePoint.app L ≫ simplicialRightConeFunctor.map e =
      simplicialRightConePoint.app K :=
    (simplicialRightConePoint.naturality e).symm.trans (Category.id_comp _)
  exact congrArg SSet.yonedaEquiv ((reassoc_of% hp) q)

/-- The colimit of a diagram on a finite constant simplicial set is a finite coproduct of the values
of the diagram. -/
private theorem finiteCoproductsOf_of_isConstant {Y : SSet.{v}} (hY : IsConstant Y)
    [Finite (Y _⦋0⦌)] {q : simplicialRightCone Y ⟶ C} (hq : IsColimitDiagram q)
    (h : ∀ y, S (HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) y))) :
    finiteCoproductsOf S (HomotopyCategory.mk (colimitConeApex q)) := by
  let e := discreteIso hY (Equiv.refl _)
  refine ⟨Y _⦋0⦌, inferInstance, simplicialRightConeFunctor.map e.hom ≫ q,
    isColimitDiagram_reindex e hq, reindex_apex _ _, fun a ↦ ?_⟩
  rw [reindex_base]
  exact h _

/-- Every object of `S` is a finite coproduct of objects of `S`. -/
theorem le_finiteCoproductsOf : S ≤ finiteCoproductsOf S := by
  intro x hx
  let y := HomotopyCategory.objEquiv x
  let q : simplicialRightCone (Δ[0] : SSet.{v}) ⟶ C := SSet.const y
  have hq : IsColimitDiagram q := isColimitDiagram_constPoint y
  have hc : IsConstant (Δ[0] : SSet.{v}) := fun n s ↦ stdSimplex.isTerminalObj₀.hom_ext
    (SSet.yonedaEquiv.symm _) (SSet.yonedaEquiv.symm s) |> SSet.yonedaEquiv.symm.injective
  have : Finite ((Δ[0] : SSet.{v}) _⦋0⦌) := Finite.of_equiv _ stdSimplex.obj₀Equiv.symm
  have h := finiteCoproductsOf_of_isConstant (S := S) hc hq fun k ↦ by
    have hk : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) = k :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hv : (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k = y :=
      (congrArg _ hk.symm).trans ((SSet.yonedaEquiv_comp (𝟙 _) _).symm.trans
        ((congrArg SSet.yonedaEquiv ((Category.id_comp _).trans
          (SSet.comp_const (simplicialJoinInl Δ[0] Δ[0]) y))).trans (SSet.yonedaEquiv_const y)))
    exact (congrArg (fun z ↦ S (HomotopyCategory.mk z)) hv).mpr hx
  have ha : colimitConeApex q = y := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ SSet.const y) = y
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  rw [ha] at h
  exact h

omit [C.Quasicategory] in
private theorem exists_sigma_vertex {A : Type v} (K : A → SSet.{v}) {n : SimplexCategoryᵒᵖ}
    (s : (∐ K).obj n) : ∃ (a : A) (t : (K a).obj n), (Sigma.ι K a).app n t = s := by
  have hc := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type v)).obj n)
    (coproductIsCoproduct K)
  obtain ⟨⟨a⟩, t, ht⟩ := Types.jointly_surjective_of_isColimit hc s
  exact ⟨a, t, ht⟩

omit [C.Quasicategory] in
private theorem isConstant_sigma {A : Type v} {K : A → SSet.{v}} (hK : ∀ a, IsConstant (K a)) :
    IsConstant (∐ K) := by
  intro n s
  obtain ⟨a, t, rfl⟩ := exists_sigma_vertex K s
  have hn {m k : SimplexCategoryᵒᵖ} (f : m ⟶ k) (t : (K a).obj m) :
      (∐ K).map f ((Sigma.ι K a).app m t) = (Sigma.ι K a).app k ((K a).map f t) :=
    (ConcreteCategory.congr_hom ((Sigma.ι K a).naturality f) t).symm
  rw [hn, hn, hK]

/-- **Coproducts of coproducts.** The class of finite coproducts of objects of `S` is stable under
finite coproducts. -/
theorem finiteCoproductsOf_coproduct {A : Type v} [Finite A]
    {q : simplicialRightCone (nerve (Discrete A)) ⟶ C} (hq : IsCoproductDiagram q)
    (h : ∀ a, finiteCoproductsOf S
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) a))) :
    finiteCoproductsOf S (HomotopyCategory.mk (colimitConeApex q)) := by
  choose B hB r hr hrx hS using fun a : A ↦ h (pt a)
  let K (a : A) : SSet.{v} := nerve (Discrete (B a))
  let p (a : A) : K a ⟶ C := simplicialRightConeDiagram.app _ ≫ r a
  let c (a : A) := (simplicialUndercategoryVertexEquiv (p a)).symm ⟨r a, rfl⟩
  have hcr (a : A) : (simplicialUndercategoryVertexEquiv (p a) (c a)).val = r a :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hc (a : A) : IsInfinityColimit (p a) (c a) :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rw [hcr]; exact hr a)
  have hx (a : A) : (simplicialUndercategoryProjection (p a)).app (op ⦋0⦌) (c a) =
      (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) (pt a) :=
    ((vertex_apex (p a) (c a)).symm.trans (congrArg _ (hcr a))).trans (hrx a)
  have hb : simplicialRightConeDiagram.app _ ≫ q = discreteDiagram
      fun a ↦ (simplicialUndercategoryProjection (p a)).app (op ⦋0⦌) (c a) := by
    refine (isConstant_nerve_discrete A).hom_ext fun y ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ a, pt a = y := ⟨_, point_eq y⟩
    rw [discreteDiagram_app_zero]
    exact (hx a).symm
  obtain ⟨d, hd, hdx⟩ := (exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff p c hc
    (colimitConeApex q)).2 (by
      let e := (simplicialUndercategoryVertexEquiv _).symm ⟨q, hb⟩
      have he : (simplicialUndercategoryVertexEquiv _ e).val = q :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      exact ⟨e, (isInfinityColimit_iff_isColimitDiagram _ _).2
        ((congrArg (IsColimitDiagram (K := nerve (Discrete A))) he).mpr hq),
        (vertex_apex _ e).symm.trans (congrArg _ he)⟩)
  let t := simplicialUndercategoryVertexEquiv _ d
  have ht : IsColimitDiagram t.val := (isInfinityColimit_iff_isColimitDiagram _ d).1 hd
  have hfin (a : A) : Finite ((K a) _⦋0⦌) :=
    have := hB a
    Finite.of_surjective (pt : B a → _) fun y ↦ ⟨_, point_eq y⟩
  have : Finite ((∐ K : SSet.{v}) _⦋0⦌) :=
    Finite.of_surjective (fun x : Σ a, (K a) _⦋0⦌ ↦ (Sigma.ι K x.1).app (op ⦋0⦌) x.2) fun s ↦ by
      obtain ⟨a, t, ht⟩ := exists_sigma_vertex K s
      exact ⟨⟨a, t⟩, ht⟩
  have := finiteCoproductsOf_of_isConstant (S := S)
    (isConstant_sigma fun a ↦ isConstant_nerve_discrete (B a)) ht fun y ↦ by
      obtain ⟨a, s, rfl⟩ := exists_sigma_vertex K y
      have hts : simplicialRightConeDiagram.app _ ≫ t.val = Sigma.desc p := t.property
      have hs : (Sigma.desc p).app (op ⦋0⦌) ((Sigma.ι K a).app (op ⦋0⦌) s) = (p a).app (op ⦋0⦌) s :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (Sigma.ι_comp_desc p a) (op ⦋0⦌)) s
      exact (congrArg (fun z ↦ S (HomotopyCategory.mk z))
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hts (op ⦋0⦌)) _).trans hs)).mpr (hS a s)
  have hta : colimitConeApex t.val = colimitConeApex q := (vertex_apex _ d).trans hdx
  exact (congrArg (fun z ↦ finiteCoproductsOf S (HomotopyCategory.mk z)) hta).mp this

/-! ## Fully faithful functors -/

/-- A functor homotopic to a fully faithful functor is fully faithful. -/
theorem SimplicialMap.IsFullyFaithful.of_areHomotopic {A X : SSet.{v}} [A.Quasicategory]
    [X.Quasicategory] {f g : A ⟶ X} (hf : SimplicialMap.IsFullyFaithful f) (h : AreHomotopic f g) :
    SimplicialMap.IsFullyFaithful g := by
  let E := essentialImageSubcategory f
  let : (E : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let g' : A ⟶ (E : SSet.{v}) := Subcomplex.lift g
    (range_le_fullSubcategory_of_vertices _ g fun a ↦
      ⟨HomotopyCategory.mk a, h.nonempty_vertex_iso a⟩)
  have hg' : g' ≫ E.ι = g := Subcomplex.lift_ι _ _
  have hi : SimplicialMap.IsFullyFaithful E.ι := isFullyFaithful_fullSubcategory_ι _
  have hh : AreHomotopic (toEssentialImage f) g' :=
    AreHomotopic.of_comp_isFullyFaithful hi (by rwa [hg', toEssentialImage_ι])
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    (toEssentialImage_isCategoricalEquivalence f hf).categoricalEquivalences
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at hr₁ hr₂
  have he : categoricalEquivalences g' := (categoricalEquivalences_iff_exists_inverse _).2 ⟨r,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hh.symm.comp_right r).trans hr₁),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hh.symm.comp_left r).trans hr₂)⟩
  rw [← hg']
  exact isFullyFaithful_comp ((SimplicialMap.isGeometricEquivalence_iff g').1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g' he)).1 hi

/-- If `f ≫ g` and `g` are fully faithful, then so is `f`. -/
theorem SimplicialMap.IsFullyFaithful.of_comp {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at h hg ⊢
  intro x y
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  have h₁ : IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl) := h x y
  have : IsIso (homotopyHomMap g (x := a) (y := b) rfl rfl) := hg a b
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl] at h₁
  exact (isIso_comp_right_iff _ (homotopyHomMap g (x := a) (y := b) rfl rfl)).1 h₁

/-! ## Small models -/

/-- A functor `i` from the lift of a small ∞-category `D` is a small model of a class `T` of objects
of `C` if it is fully faithful and its essential image is `T`. -/
structure IsSmallModel {C : SSet.{u + 1}} (T : ObjectProperty C.HomotopyCategory) {D : SSet.{u}}
    (i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C) : Prop where
  /-- The functor is fully faithful. -/
  isFullyFaithful : SimplicialMap.IsFullyFaithful i
  /-- The objects of `T` are those isomorphic to an object in the image. -/
  mem_iff (x : C.HomotopyCategory) :
    T x ↔ ∃ d, Nonempty (HomotopyCategory.mk (i.app (op ⦋0⦌) d) ≅ x)

/-- A functor homotopic to a small model of `T` is a small model of `T`. -/
theorem IsSmallModel.of_areHomotopic {C : SSet.{u + 1}} [C.Quasicategory]
    {T : ObjectProperty C.HomotopyCategory} {D : SSet.{u}} [D.Quasicategory]
    {i i' : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C} (hi : IsSmallModel T i)
    (h : AreHomotopic i i') : IsSmallModel T i' := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  refine ⟨hi.isFullyFaithful.of_areHomotopic h, fun x ↦ (hi.mem_iff x).trans
    (exists_congr fun d ↦ ?_)⟩
  obtain ⟨e⟩ := h.nonempty_vertex_iso d
  exact ⟨fun ⟨g⟩ ↦ ⟨e.symm ≪≫ g⟩, fun ⟨g⟩ ↦ ⟨e ≪≫ g⟩⟩

/-- Let `C` be a locally small ∞-category with finite coproducts, and let `S` be a collection of
objects of `C` such that the full subcategory on `S` is essentially small. Then the class of finite
coproducts of objects of `S` has a small model. -/
theorem exists_smallModel_finiteCoproductsOf {C : SSet.{u + 1}} [C.Quasicategory]
    (hloc : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    {S : ObjectProperty C.HomotopyCategory}
    (hS : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C S)) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C),
      IsSmallModel (finiteCoproductsOf S) i := by
  let : (fullSubcategory C S : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨D₀, hs, _, φ, hφ⟩ := hS
  let v (d : D₀ _⦋0⦌) : C _⦋0⦌ := (φ.app (op ⦋0⦌) d).val
  have hv (d) : S (HomotopyCategory.mk (v d)) := (mem_fullSubcategory_obj_zero S _).1
    (φ.app (op ⦋0⦌) d).property
  let Fam (n : ℕ) : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1} (Fin n)))
  have hFam (n : ℕ) : FunctorToTypes.Small.{u} (Fam n) :=
    @small_nerve_of_thin (Discrete (ULift.{u + 1} (Fin n))) _ _ (Countable.toSmall _)
  choose q hqb hq using fun m : Σ n : ℕ, (Fin n → D₀ _⦋0⦌) ↦
    hC (hFam m.1) (discreteDiagram fun k : ULift.{u + 1} (Fin m.1) ↦ v (m.2 k.down))
  let R : Set (C _⦋0⦌) := Set.range fun m ↦ colimitConeApex (q m)
  have : Small.{u} (D₀ _⦋0⦌) := hs _
  let Q : ObjectProperty C.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ R
  let : (fullSubcategory C Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨D₁, hs₁, _, ψ, hψ⟩ := (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1
    hloc R inferInstance
  let D : SSet.{u} := FunctorToTypes.shrink.{u} D₁
  let s := shrinkLiftIso.{u, u + 1} D₁
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    SplitUniverseQuillen.quasicategory_of_iso s inferInstance
  let : D.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).1 inferInstance
  let e := s.hom ≫ ψ
  have he : categoricalEquivalences e :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hψ
  have hef := (SimplicialMap.isGeometricEquivalence_iff e).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)
  have hφe : (mapHomotopyCategory φ).EssSurj := ((SimplicialMap.isGeometricEquivalence_iff φ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences φ hφ)).2
  have hee : (mapHomotopyCategory e).EssSurj := hef.2
  refine ⟨D, inferInstance, e ≫ (fullSubcategory C Q).ι,
    ⟨isFullyFaithful_comp hef.1 (isFullyFaithful_fullSubcategory_ι _), fun x ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨A, _, r, hr, hrx, hrS⟩
    obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin A
    -- The values of the diagram are isomorphic to chosen objects.
    have hd (k : Fin n) : ∃ d : D₀ _⦋0⦌, Nonempty (HomotopyCategory.mk (v d) ≅ HomotopyCategory.mk
        ((simplicialRightConeDiagram.app _ ≫ r).app (op ⦋0⦌) (pt (a.symm k)))) := by
      let y : (fullSubcategory C S : SSet.{u + 1}) _⦋0⦌ :=
        ⟨_, (mem_fullSubcategory_obj_zero S _).2 (hrS (pt (a.symm k)))⟩
      let i := (mapHomotopyCategory φ).objObjPreimageIso (HomotopyCategory.mk y)
      exact ⟨HomotopyCategory.objEquiv
        ((mapHomotopyCategory φ).objPreimage (HomotopyCategory.mk y)),
        ⟨(mapHomotopyCategory (fullSubcategory C S).ι).mapIso i⟩⟩
    choose d hd using hd
    let w : ULift.{u + 1} (Fin n) ≃ (nerve (Discrete A)) _⦋0⦌ :=
      { toFun := fun k ↦ pt (a.symm k.down)
        invFun := fun y ↦ ULift.up (a (y.obj 0).as)
        left_inv := fun k ↦ ULift.down_injective (a.apply_symm_apply _)
        right_inv := fun y ↦ by
          change pt (a.symm (a (y.obj 0).as)) = y
          rw [Equiv.symm_apply_apply]
          exact point_eq y }
    let ε := discreteIso (isConstant_nerve_discrete A) w
    have hr' := isColimitDiagram_reindex ε hr
    obtain ⟨g⟩ := (hq ⟨n, d⟩).nonempty_apex_iso hr' (by
      rw [hqb, reindex_base]
      refine areHomotopic_of_discrete fun y ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k, pt k = y := ⟨_, point_eq y⟩
      have h₁ : (ε.hom ≫ simplicialRightConeDiagram.app _ ≫ r).app (op ⦋0⦌) (pt k) =
          (simplicialRightConeDiagram.app _ ≫ r).app (op ⦋0⦌) (pt (a.symm k.down)) :=
        congrArg ((simplicialRightConeDiagram.app _ ≫ r).app (op ⦋0⦌))
          (discreteDiagram_app_zero w k)
      exact (congrArg₂ (fun z w ↦ Nonempty (HomotopyCategory.mk z ≅ HomotopyCategory.mk w))
        (discreteDiagram_app_zero _ k) h₁).mpr (hd k.down))
    rw [reindex_apex, hrx] at g
    let y : (fullSubcategory C Q : SSet.{u + 1}) _⦋0⦌ :=
      ⟨colimitConeApex (q ⟨n, d⟩), (mem_fullSubcategory_obj_zero Q _).2 ⟨_, rfl⟩⟩
    let i := (mapHomotopyCategory e).objObjPreimageIso (HomotopyCategory.mk y)
    exact ⟨HomotopyCategory.objEquiv ((mapHomotopyCategory e).objPreimage (HomotopyCategory.mk y)),
      ⟨(mapHomotopyCategory (fullSubcategory C Q).ι).mapIso i ≪≫ g⟩⟩
  · rintro ⟨d, ⟨g⟩⟩
    obtain ⟨m, hm⟩ := (mem_fullSubcategory_obj_zero Q _).1 (e.app (op ⦋0⦌) d).property
    refine finiteCoproductsOf_of_iso g ⟨_, inferInstance, q m, hq m, hm, fun y ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, pt k = y := ⟨_, point_eq y⟩
    rw [hqb]
    exact (congrArg (fun z ↦ S (HomotopyCategory.mk z)) (discreteDiagram_app_zero _ k)).mpr (hv _)

end

end HigherToposTheory
