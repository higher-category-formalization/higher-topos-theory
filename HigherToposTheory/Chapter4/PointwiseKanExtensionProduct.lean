module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
public import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# Pointwise relative left Kan extensions in a product

[HTT Proposition 4.3.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=295),
printed p. 277. At a vertex `(x,t)`, the comma shape of the product inclusion
is the product of the original comma shape at `x` and the overcategory of `t`.
Restricting to the identity of `t` recovers the actual cone of the fiber functor.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {A C T S X : SSet.{u}}

private def linkLift (i : A ⟶ C) (σ : S ⟶ C) (a : X ⟶ A)
    (f : simplicialJoin X S ⟶ C) (h₀ : simplicialJoinInl X S ≫ f = a ≫ i)
    (h₁ : simplicialJoinInr X S ≫ f = σ) : X ⟶ relativeLink i σ :=
  pullback.lift ((simplicialOvercategoryHomEquiv σ X).symm ⟨f, h₁⟩) a (by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact h₀)

@[reassoc (attr := simp)]
private theorem linkLift_projection (i : A ⟶ C) (σ : S ⟶ C) (a : X ⟶ A)
    (f : simplicialJoin X S ⟶ C) (h₀ : simplicialJoinInl X S ≫ f = a ≫ i)
    (h₁ : simplicialJoinInr X S ≫ f = σ) :
    linkLift i σ a f h₀ h₁ ≫ linkProjection i σ = a :=
  pullback.lift_snd _ _ _

private theorem linkLift_evaluation (i : A ⟶ C) (σ : S ⟶ C) (a : X ⟶ A)
    (f : simplicialJoin X S ⟶ C) (h₀ : simplicialJoinInl X S ≫ f = a ≫ i)
    (h₁ : simplicialJoinInr X S ≫ f = σ) :
    simplicialJoinBifunctor.map (linkLift i σ a f h₀ h₁ ×ₘ 𝟙 S) ≫ linkEvaluation i σ = f := by
  rw [linkEvaluation_on_probe, linkLift, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem link_hom_ext (i : A ⟶ C) (σ : S ⟶ C) {a b : X ⟶ relativeLink i σ}
    (h₀ : a ≫ linkProjection i σ = b ≫ linkProjection i σ)
    (h₁ : simplicialJoinBifunctor.map (a ×ₘ 𝟙 S) ≫ linkEvaluation i σ =
      simplicialJoinBifunctor.map (b ×ₘ 𝟙 S) ≫ linkEvaluation i σ) : a = b := by
  apply pullback.hom_ext
  · apply (simplicialOvercategoryHomEquiv σ X).injective
    apply Subtype.ext
    simpa only [linkEvaluation_on_probe] using h₁
  · exact h₀

private theorem join_map_comp {Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    simplicialJoinBifunctor.map ((a ≫ b) ×ₘ 𝟙 S) =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 S) ≫ simplicialJoinBifunctor.map (b ×ₘ 𝟙 S) := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

variable (i : A ⟶ C) (σ : S ⟶ C) (τ : S ⟶ T)

/-- The actual comma shape of the product inclusion at the pair of diagrams. -/
abbrev productLink : SSet.{u} := relativeLink (i ⊗ₘ 𝟙 T) (lift σ τ)

/-- The first projection of the product comma shape restricts the actual evaluation. -/
def productLinkFst : productLink i σ τ ⟶ relativeLink i σ :=
  linkLift i σ (linkProjection _ _ ≫ fst A T) (linkEvaluation _ _ ≫ fst C T)
    (by simp only [Category.assoc, linkEvaluation_inl_assoc, tensorHom_fst])
    (by rw [← Category.assoc, linkEvaluation_inr, lift_fst])

/-- The second projection of the product comma shape classifies its parameter evaluation. -/
def productLinkSnd : productLink i σ τ ⟶ simplicialOvercategory τ :=
  (simplicialOvercategoryHomEquiv τ _).symm ⟨linkEvaluation _ _ ≫ snd C T,
    by simp [← Category.assoc]⟩

@[reassoc (attr := simp)]
theorem productLinkFst_projection :
    productLinkFst i σ τ ≫ linkProjection i σ = linkProjection _ _ ≫ fst A T :=
  linkLift_projection ..

theorem productLinkFst_evaluation :
    simplicialJoinBifunctor.map (productLinkFst i σ τ ×ₘ 𝟙 S) ≫ linkEvaluation i σ =
      linkEvaluation _ _ ≫ fst C T :=
  linkLift_evaluation ..

theorem productLinkSnd_evaluation :
    (simplicialOvercategoryHomEquiv τ _ (productLinkSnd i σ τ)).val =
      linkEvaluation _ _ ≫ snd C T := by
  rw [productLinkSnd, Equiv.apply_symm_apply]

@[reassoc (attr := simp)]
theorem productLinkSnd_projection :
    productLinkSnd i σ τ ≫ simplicialOvercategoryProjection τ =
      linkProjection _ _ ≫ snd A T := by
  rw [simplicialOvercategoryProjection_homEquiv, productLinkSnd_evaluation,
    ← Category.assoc, linkEvaluation_inl]
  simp

private def productLinkFromPair : relativeLink i σ ⊗ simplicialOvercategory τ ⟶ productLink i σ τ :=
  linkLift (i ⊗ₘ 𝟙 T) (lift σ τ)
    (lift (fst _ _ ≫ linkProjection i σ) (snd _ _ ≫ simplicialOvercategoryProjection τ))
    (lift
      (simplicialJoinBifunctor.map (fst _ _ ×ₘ 𝟙 S) ≫ linkEvaluation i σ)
      (simplicialOvercategoryHomEquiv τ _ (snd _ _)).val)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, simplicialJoinInl_naturality,
          Category.assoc, linkEvaluation_inl, Category.assoc, tensorHom_fst,
          lift_fst_assoc, Category.assoc]
      · rw [Category.assoc, lift_snd, ← simplicialOvercategoryProjection_homEquiv]
        simp)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [← Category.assoc, simplicialJoinInr_naturality]
      · rw [Category.assoc, lift_snd, lift_snd]
        exact (simplicialOvercategoryHomEquiv τ _ (snd _ _)).property)

private theorem productLinkFromPair_evaluation :
    simplicialJoinBifunctor.map (productLinkFromPair i σ τ ×ₘ 𝟙 S) ≫
      linkEvaluation (i ⊗ₘ 𝟙 T) (lift σ τ) =
    lift (simplicialJoinBifunctor.map (fst _ _ ×ₘ 𝟙 S) ≫ linkEvaluation i σ)
      (simplicialOvercategoryHomEquiv τ _ (snd _ _)).val :=
  linkLift_evaluation ..

@[reassoc (attr := simp)]
private theorem productLinkFromPair_projection :
    productLinkFromPair i σ τ ≫ linkProjection (i ⊗ₘ 𝟙 T) (lift σ τ) =
    lift (fst _ _ ≫ linkProjection i σ) (snd _ _ ≫ simplicialOvercategoryProjection τ) :=
  linkLift_projection ..

/-- The literal product comma simplicial set is the product of the first comma
simplicial set with the overcategory of the chosen parameter diagram. -/
def productLinkIso : productLink i σ τ ≅ relativeLink i σ ⊗ simplicialOvercategory τ where
  hom := lift (productLinkFst i σ τ) (productLinkSnd i σ τ)
  inv := productLinkFromPair i σ τ
  hom_inv_id := by
    apply link_hom_ext
    · rw [Category.assoc, productLinkFromPair_projection, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [join_map_comp, Category.assoc,
        productLinkFromPair_evaluation, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst]
        rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, lift_fst,
          productLinkFst_evaluation]
      · simp only [Category.assoc, lift_snd]
        rw [← simplicialOvercategoryHomEquiv_naturality, lift_snd, productLinkSnd_evaluation]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      apply link_hom_ext
      · rw [Category.assoc, productLinkFst_projection, productLinkFromPair_projection_assoc,
          lift_fst]
      · rw [join_map_comp, Category.assoc,
          productLinkFst_evaluation, ← Category.assoc, productLinkFromPair_evaluation, lift_fst]
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      apply (simplicialOvercategoryHomEquiv τ _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality, productLinkSnd_evaluation, ← Category.assoc,
        productLinkFromPair_evaluation, lift_snd]

open LeanFormalizations.Quasicategories
  (leftJoinExtensions pointOvercategoryIdentity isFinal_pointOvercategoryIdentity
   pointOvercategoryIdentity_right simplicialJoinUnderRightAdjunction
   simplicialJoinUnderRight_homEquiv_app_right)

variable (t : T _⦋0⦌)

/-- The identity point in the Book overcategory of the actual parameter vertex. -/
def parameterOvercategoryIdentity :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const t : Δ[0] ⟶ T) :=
  SSet.const (pointOvercategoryIdentity t) ≫ (simplicialOvercategoryIsoShared (SSet.const t)).inv

theorem parameterOvercategoryIdentity_evaluation :
    (simplicialOvercategoryHomEquiv (SSet.const t) Δ[0]
      (parameterOvercategoryIdentity t)).val = SSet.const t := by
  let P := (Δ[0] : SSet.{u})
  let σ : P ⟶ T := SSet.const t
  let k : P ⟶ leftJoinExtensions σ := SSet.const (pointOvercategoryIdentity t)
  let e := (simplicialJoinUnderRightAdjunction P).homEquiv P (Under.mk σ)
  let a := e.symm k
  have ha : e a = k := e.apply_symm_apply k
  have h := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 P))
  have ht : (e a).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P)) = pointOvercategoryIdentity t := by
    have hk := SSet.yonedaEquiv_comp (𝟙 P) k
    rw [Category.id_comp] at hk
    rw [ha]
    exact hk.symm.trans (SSet.yonedaEquiv_const _)
  rw [ht, Equiv.symm_apply_apply, ← prod_id,
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
  rw [← simplicialOvercategoryIsoShared_homEquiv]
  change (e.symm ((k ≫ (simplicialOvercategoryIsoShared σ).inv) ≫
    (simplicialOvercategoryIsoShared σ).hom)).right = SSet.const t
  have hk : (k ≫ (simplicialOvercategoryIsoShared σ).inv) ≫
      (simplicialOvercategoryIsoShared σ).hom = k := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (fun z : P ⟶ leftJoinExtensions σ ↦ (e.symm z).right) hk).trans
    ((Category.id_comp a.right).symm.trans (h.symm.trans (pointOvercategoryIdentity_right t)))

theorem isCofinal_parameterOvercategoryIdentity [T.Quasicategory] :
    IsCofinal (parameterOvercategoryIdentity t) :=
  (isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
    (isFinal_pointOvercategoryIdentity t).rightAnodyneExtensions_point)).comp
    (isCofinal_of_isIso (simplicialOvercategoryIsoShared (SSet.const t)).inv)

/-- Inclusion of the fiber through the fixed parameter vertex. -/
abbrev parameterFiber (C : SSet.{u}) : C ⟶ C ⊗ T :=
  lift (𝟙 C) (SSet.const t)

private def rightPointIso (Y : SSet.{u}) : Y ≅ Y ⊗ (Δ[0] : SSet.{u}) where
  hom := lift (𝟙 Y) (SSet.stdSimplex.isTerminalObj₀.from Y)
  inv := fst _ _
  hom_inv_id := lift_fst _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext

private theorem isCofinal_tensor_identity {Y Z Z' : SSet.{u}} {f : Z ⟶ Z'}
    (hf : IsCofinal f) : IsCofinal (𝟙 Y ⊗ₘ f) := by
  simpa only [id_tensorHom] using hf.whiskerLeft Y

/-- Include the first comma shape into the product comma at the identity of
the parameter. Its product coordinates are the identity and the chosen identity point. -/
def productLinkAtIdentity (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    relativeLink i σ ⟶ productLink i σ (SSet.const t) :=
  (rightPointIso _).hom ≫ (𝟙 _ ⊗ₘ parameterOvercategoryIdentity t) ≫
    (productLinkIso i σ (SSet.const t)).inv

theorem isCofinal_productLinkAtIdentity [T.Quasicategory] (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    IsCofinal (productLinkAtIdentity i t σ) :=
  (isCofinal_of_isIso (rightPointIso _).hom).comp
    ((isCofinal_tensor_identity (isCofinal_parameterOvercategoryIdentity t)).comp
      (isCofinal_of_isIso (productLinkIso i σ (SSet.const t)).inv))

/-- The cone induced by the fiber through `t` is exactly the restriction
of product comma evaluation along the identity of `t`. -/
@[reassoc]
theorem productLinkAtIdentity_evaluation (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoinBifunctor.map (productLinkAtIdentity i t σ ×ₘ 𝟙 Δ[0]) ≫
      linkEvaluation (i ⊗ₘ 𝟙 T) (lift σ (SSet.const t)) =
    linkEvaluation i σ ≫ parameterFiber t C := by
  let a := (rightPointIso (relativeLink i σ)).hom ≫ (𝟙 _ ⊗ₘ parameterOvercategoryIdentity t)
  have h₀ : a ≫ fst _ _ = 𝟙 _ := by
    simp only [a, Category.assoc, tensorHom_fst, Category.comp_id, rightPointIso, lift_fst]
  have h₁ : a ≫ snd _ _ = SSet.stdSimplex.isTerminalObj₀.from _ ≫ parameterOvercategoryIdentity t := by
    simp only [a, Category.assoc, tensorHom_snd, rightPointIso, lift_snd_assoc]
  change simplicialJoinBifunctor.map ((a ≫ productLinkFromPair i σ (SSet.const t)) ×ₘ 𝟙 Δ[0]) ≫
    linkEvaluation (i ⊗ₘ 𝟙 T) (lift σ (SSet.const t)) = _
  rw [join_map_comp, Category.assoc, productLinkFromPair_evaluation]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, Category.comp_id]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, h₀, Category.id_comp,
      ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]
  · simp only [Category.assoc, lift_snd]
    rw [← simplicialOvercategoryHomEquiv_naturality, h₁,
      simplicialOvercategoryHomEquiv_naturality, parameterOvercategoryIdentity_evaluation,
      SSet.comp_const, SSet.comp_const]

variable (P : ObjectProperty C.HomotopyCategory)

/-- The full subcategory of the product that selects the vertices whose first
component belongs to `P`. -/
def productFullProperty (T : SSet.{u}) : ObjectProperty (C ⊗ T).HomotopyCategory :=
  fun x ↦ P ((SSet.mapHomotopyCategory (fst C T)).obj x)

theorem mem_fullSubcategory_product_iff {d : SimplexCategoryᵒᵖ} (x : (C ⊗ T).obj d) :
    x ∈ (fullSubcategory (C ⊗ T) (productFullProperty P T)).obj d ↔
      (fst C T).app d x ∈ (fullSubcategory C P).obj d := by
  rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  apply forall_congr'
  intro v
  unfold productFullProperty
  rw [SSet.mapHomotopyCategory_obj_mk]
  exact iff_of_eq (congrArg (fun y ↦ P (SSet.HomotopyCategory.mk y))
    (ConcreteCategory.congr_hom ((fst C T).naturality v.op) x))

private def productFullSubcategoryToFull (T : SSet.{u}) :
    (fullSubcategory C P : SSet.{u}) ⊗ T ⟶
      (fullSubcategory (C ⊗ T) (productFullProperty P T) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fullSubcategory C P).ι ⊗ₘ 𝟙 T) (by
    rintro d _ ⟨x, rfl⟩
    exact (mem_fullSubcategory_product_iff P _).2 x.1.property)

@[reassoc (attr := simp)]
private theorem productFullSubcategoryToFull_ι (T : SSet.{u}) :
    productFullSubcategoryToFull P T ≫ (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι =
      (fullSubcategory C P).ι ⊗ₘ 𝟙 T :=
  SSet.Subcomplex.lift_ι _ _

private def productFullSubcategoryFst (T : SSet.{u}) :
    (fullSubcategory (C ⊗ T) (productFullProperty P T) : SSet.{u}) ⟶
      (fullSubcategory C P : SSet.{u}) :=
  SSet.Subcomplex.lift ((fullSubcategory _ (productFullProperty P T)).ι ≫ fst C T) (by
    rintro d _ ⟨x, rfl⟩
    exact (mem_fullSubcategory_product_iff P x.val).1 x.property)

@[reassoc (attr := simp)]
private theorem productFullSubcategoryFst_ι (T : SSet.{u}) :
    productFullSubcategoryFst P T ≫ (fullSubcategory C P).ι =
      (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι ≫ fst C T :=
  SSet.Subcomplex.lift_ι _ _

/-- The product of the full subcategory with the parameter is the actual full
subcategory on the corresponding product vertices. -/
def productFullSubcategoryIso (T : SSet.{u}) :
    ((fullSubcategory C P : SSet.{u}) ⊗ T) ≅
      (fullSubcategory (C ⊗ T) (productFullProperty P T) : SSet.{u}) where
  hom := productFullSubcategoryToFull P T
  inv := lift (productFullSubcategoryFst P T)
    ((fullSubcategory _ (productFullProperty P T)).ι ≫ snd C T)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      apply (cancel_mono (fullSubcategory C P).ι).1
      rw [Category.assoc, productFullSubcategoryFst_ι,
        productFullSubcategoryToFull_ι_assoc, tensorHom_fst]
    · simp only [Category.assoc, lift_snd, productFullSubcategoryToFull_ι_assoc,
        tensorHom_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι).1
    rw [Category.assoc, productFullSubcategoryToFull_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, productFullSubcategoryFst_ι]
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd]

@[reassoc (attr := simp)]
theorem productFullSubcategoryIso_hom_ι (T : SSet.{u}) :
    (productFullSubcategoryIso P T).hom ≫ (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι =
      (fullSubcategory C P).ι ⊗ₘ 𝟙 T :=
  productFullSubcategoryToFull_ι P T

private def reindexLink {A' : SSet.{u}} {i : A ⟶ C} {j : A' ⟶ C}
    (e : A ⟶ A') (h : e ≫ j = i) (σ : S ⟶ C) : relativeLink i σ ⟶ relativeLink j σ :=
  linkLift j σ (linkProjection i σ ≫ e) (linkEvaluation i σ)
    (by rw [linkEvaluation_inl, Category.assoc, h]) (linkEvaluation_inr i σ)

@[reassoc (attr := simp)]
private theorem reindexLink_projection {A' : SSet.{u}} {i : A ⟶ C} {j : A' ⟶ C}
    (e : A ⟶ A') (h : e ≫ j = i) (σ : S ⟶ C) :
    reindexLink e h σ ≫ linkProjection j σ = linkProjection i σ ≫ e :=
  linkLift_projection ..

@[reassoc]
private theorem reindexLink_evaluation {A' : SSet.{u}} {i : A ⟶ C} {j : A' ⟶ C}
    (e : A ⟶ A') (h : e ≫ j = i) (σ : S ⟶ C) :
    simplicialJoinBifunctor.map (reindexLink e h σ ×ₘ 𝟙 S) ≫ linkEvaluation j σ =
      linkEvaluation i σ :=
  linkLift_evaluation ..

private def reindexLinkIso {A' : SSet.{u}} {i : A ⟶ C} {j : A' ⟶ C}
    (e : A ≅ A') (h : e.hom ≫ j = i) (σ : S ⟶ C) : relativeLink i σ ≅ relativeLink j σ where
  hom := reindexLink e.hom h σ
  inv := reindexLink e.inv (by rw [← h, Iso.inv_hom_id_assoc]) σ
  hom_inv_id := by
    apply link_hom_ext
    · simp
    · rw [join_map_comp, Category.assoc, reindexLink_evaluation, reindexLink_evaluation, ← prod_id,
        simplicialJoinBifunctor.map_id, Category.id_comp]
  inv_hom_id := by
    apply link_hom_ext
    · simp
    · rw [join_map_comp, Category.assoc, reindexLink_evaluation, reindexLink_evaluation, ← prod_id,
        simplicialJoinBifunctor.map_id, Category.id_comp]

/-- Over a pair of diagrams, the comma of the actual full product subcategory
is the first comma shape times the parameter overcategory. -/
def fullProductLinkIso (σ : S ⟶ C) (τ : S ⟶ T) :
    relativeLink (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι (lift σ τ) ≅
      relativeLink (fullSubcategory C P).ι σ ⊗ simplicialOvercategory τ :=
  (reindexLinkIso (productFullSubcategoryIso P T) (productFullSubcategoryIso_hom_ι P T)
    (lift σ τ)).symm ≪≫ productLinkIso (fullSubcategory C P).ι σ τ

/-- Include the comma shape in the full product comma at the identity of `t`. -/
def fullProductLinkAtIdentity (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    relativeLink (fullSubcategory C P).ι σ ⟶
      relativeLink (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι (lift σ (SSet.const t)) :=
  productLinkAtIdentity (fullSubcategory C P).ι t σ ≫
    (reindexLinkIso (productFullSubcategoryIso P T) (productFullSubcategoryIso_hom_ι P T)
      (lift σ (SSet.const t))).hom

/-- Under the comma product isomorphism the fiber inclusion has first component
the identity and second component the literal identity point of the parameter. -/
@[reassoc]
theorem fullProductLinkAtIdentity_comp_iso (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    fullProductLinkAtIdentity t P σ ≫ (fullProductLinkIso P σ (SSet.const t)).hom =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ parameterOvercategoryIdentity t) := by
  simp only [fullProductLinkAtIdentity, fullProductLinkIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc, productLinkAtIdentity,
    Iso.inv_hom_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, Category.comp_id, rightPointIso, lift_fst]
  · simp only [Category.assoc, tensorHom_snd, rightPointIso, lift_snd_assoc, lift_snd]

theorem isCofinal_fullProductLinkAtIdentity [T.Quasicategory] (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    IsCofinal (fullProductLinkAtIdentity t P σ) :=
  (isCofinal_productLinkAtIdentity (fullSubcategory C P).ι t σ).comp
    (isCofinal_of_isIso (reindexLinkIso (productFullSubcategoryIso P T) (productFullSubcategoryIso_hom_ι P T)
      (lift σ (SSet.const t))).hom)

/-- Restricting the actual full product comma cone gives the actual fiber
comma cone. The equality applies also after postcomposition to the base. -/
theorem restrictRelativeCone_fullProductLinkAtIdentity {D : SSet.{u}}
    (F : C ⊗ T ⟶ D) (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoinBifunctor.map (fullProductLinkAtIdentity t P σ ×ₘ 𝟙 Δ[0]) ≫
      (linkEvaluation (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι (lift σ (SSet.const t)) ≫ F) =
    linkEvaluation (fullSubcategory C P).ι σ ≫ parameterFiber t C ≫ F := by
  rw [fullProductLinkAtIdentity, join_map_comp]
  simp only [Category.assoc, reindexLinkIso, reindexLink_evaluation_assoc,
    productLinkAtIdentity_evaluation_assoc]

/-- The full product inclusion and the full-subcategory fiber inclusion commute strictly. -/
@[reassoc]
theorem parameterFiber_fullSubcategory :
    parameterFiber t (fullSubcategory C P : SSet.{u}) ≫ (productFullSubcategoryIso P T).hom ≫
      (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι =
    (fullSubcategory C P).ι ≫ parameterFiber t C := by
  rw [productFullSubcategoryIso_hom_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, parameterFiber, lift_fst_assoc, Category.id_comp,
      lift_fst, Category.comp_id]
  · simp only [Category.assoc, tensorHom_snd, Category.comp_id, parameterFiber, lift_snd, SSet.comp_const]

private theorem isRelativeColimitDiagram_iff_book {K D E : SSet.{u}} (p : D ⟶ E)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) :
    IsRelativeColimitDiagram p q ↔ HigherToposTheory.IsRelativeColimitDiagram p q :=
  (isRelativeColimitDiagram_iff_rlp p q).trans (HigherToposTheory.isRelativeColimitDiagram_iff_shared p q).symm

private theorem productVertexMap_eq (x : C _⦋0⦌) :
    (SSet.yonedaEquiv.symm (⟨x, t⟩ : (C ⊗ T) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C ⊗ T) =
      lift (SSet.yonedaEquiv.symm x) (SSet.const t) := by
  calc
    _ = (SSet.const (⟨x, t⟩ : (C ⊗ T) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C ⊗ T) :=
      SSet.yonedaEquiv_symm_zero _
    _ = _ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, SSet.yonedaEquiv_symm_zero]
        exact SSet.const_comp (⟨x, t⟩ : (C ⊗ T) _⦋0⦌) (fst C T)
      · rw [lift_snd]
        exact SSet.const_comp (⟨x, t⟩ : (C ⊗ T) _⦋0⦌) (snd C T)

/-- Pointwise relative colimits on the full product comma and on the
corresponding fiber comma are equivalent at each vertex. -/
theorem isRelativeColimitDiagram_inducedCommaCone_product_iff {D E : SSet.{u}}
    [T.Quasicategory] [D.Quasicategory] [E.Quasicategory] (p : D ⟶ E) [SSet.InnerFibration p]
    (F : C ⊗ T ⟶ D) (x : C _⦋0⦌) :
    IsRelativeColimitDiagram p (inducedCommaCone (productFullProperty P T) F ⟨x, t⟩) ↔
      IsRelativeColimitDiagram p (inducedCommaCone P (parameterFiber t C ≫ F) x) := by
  rw [isRelativeColimitDiagram_iff_book, isRelativeColimitDiagram_iff_book]
  let σ := (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u}) ⟶ C)
  have hv := congrArg
    (fun τ ↦ HigherToposTheory.IsRelativeColimitDiagram p (linkEvaluation
      (fullSubcategory (C ⊗ T) (productFullProperty P T)).ι τ ≫ F))
    (productVertexMap_eq t x)
  have hreindex := congrArg (HigherToposTheory.IsRelativeColimitDiagram p)
    (restrictRelativeCone_fullProductLinkAtIdentity t P F σ)
  exact hv.to_iff.trans
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p
      (isCofinal_fullProductLinkAtIdentity t P σ) _).trans hreindex.to_iff)

/-- **HTT Proposition 4.3.2.9.** The functor on a product is a pointwise relative
left Kan extension of its restriction to the full product subcategory if and
only if each of its parameter fibers is a pointwise relative left Kan extension
of its restriction to the original full subcategory. -/
theorem isPointwiseRelativeLeftKanExtension_product_iff {D E : SSet.{u}}
    [T.Quasicategory] [D.Quasicategory] [E.Quasicategory] (p : D ⟶ E) [SSet.InnerFibration p]
    (F : C ⊗ T ⟶ D) :
    IsPointwiseRelativeLeftKanExtension (productFullProperty P T)
      ((fullSubcategory (C ⊗ T) (productFullProperty P T)).ι ≫ F) p (F ≫ p) F ↔
    ∀ t : T _⦋0⦌, IsPointwiseRelativeLeftKanExtension P
      ((fullSubcategory C P).ι ≫ (parameterFiber t C ≫ F)) p ((parameterFiber t C ≫ F) ≫ p)
      (parameterFiber t C ≫ F) := by
  constructor
  · intro h t
    exact ⟨rfl, rfl, fun x ↦
      (isRelativeColimitDiagram_inducedCommaCone_product_iff t P p F x).1 (h.pointwise ⟨x, t⟩)⟩
  · intro h
    refine ⟨rfl, rfl, ?_⟩
    rintro ⟨x, t⟩
    exact (isRelativeColimitDiagram_inducedCommaCone_product_iff t P p F x).2 ((h t).pointwise x)

end

end HigherToposTheory.PointwiseKanExtension
