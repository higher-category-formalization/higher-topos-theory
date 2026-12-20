module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.RightConeAnodyne

/-!
# Transitivity of pointwise relative left Kan extensions

[HTT Proposition 4.3.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=295),
April 2017, printed p. 277. The projection from the iterated comma object is
a trivial Kan fibration. It is the base change of point-overcategory
postcomposition along the right fibration projecting the first comma object.
Its joined evaluation retains the original diagram and point.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

private abbrev pullProperty {X Y : SSet.{u}} (f : X ⟶ Y)
    (P : ObjectProperty Y.HomotopyCategory) : ObjectProperty X.HomotopyCategory :=
  P.inverseImage (SSet.mapHomotopyCategory f)

private theorem pullProperty_range {T X Y : SSet.{u}} (f : X ⟶ Y)
    (P : ObjectProperty Y.HomotopyCategory) (k : T ⟶ X)
    (h : SSet.Subcomplex.range (k ≫ f) ≤ fullSubcategory Y P) :
    SSet.Subcomplex.range k ≤ fullSubcategory X (pullProperty f P) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  rw [pullProperty, ObjectProperty.prop_inverseImage_iff, SSet.mapHomotopyCategory_obj_mk]
  exact (mem_fullSubcategory_obj_zero P _).1 (h _ ⟨x, rfl⟩)

private def pullPropertyMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (P : ObjectProperty Y.HomotopyCategory) :
    (fullSubcategory X (pullProperty f P) : SSet.{u}) ⟶ (fullSubcategory Y P : SSet.{u}) :=
  SSet.Subcomplex.lift ((fullSubcategory X (pullProperty f P)).ι ≫ f) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (mem_fullSubcategory_obj_zero (pullProperty f P) x.val).1 x.property)

@[reassoc]
private theorem pullPropertyMap_ι {X Y : SSet.{u}} (f : X ⟶ Y)
    (P : ObjectProperty Y.HomotopyCategory) :
    pullPropertyMap f P ≫ (fullSubcategory Y P).ι = (fullSubcategory X (pullProperty f P)).ι ≫ f :=
  SSet.Subcomplex.lift_ι _ _

private theorem isPullback_pullProperty {X Y : SSet.{u}} (f : X ⟶ Y)
    (P : ObjectProperty Y.HomotopyCategory) :
    IsPullback (fullSubcategory X (pullProperty f P)).ι (pullPropertyMap f P)
      f (fullSubcategory Y P).ι := by
  let lift (s : PullbackCone f (fullSubcategory Y P).ι) :
      s.pt ⟶ (fullSubcategory X (pullProperty f P) : SSet.{u}) :=
    SSet.Subcomplex.lift s.fst (pullProperty_range f P s.fst (by
      rw [s.condition]
      rintro d _ ⟨x, rfl⟩
      exact (s.snd.app d x).property))
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (pullPropertyMap_ι f P).symm
    lift (fun _ ↦ rfl) ?_ ?_)
  · intro s
    apply (cancel_mono (fullSubcategory Y P).ι).1
    rw [Category.assoc, pullPropertyMap_ι, ← Category.assoc, SSet.Subcomplex.lift_ι, s.condition]
  · intro s m hm _
    exact (cancel_mono (fullSubcategory X (pullProperty f P)).ι).1 hm

private def nestedSubcategoryIso {B : SSet.{u}} {P₀ P₁ : ObjectProperty B.HomotopyCategory}
    (h : P₀ ≤ P₁) :
    (fullSubcategory (fullSubcategory B P₁ : SSet.{u})
      (pullProperty (fullSubcategory B P₁).ι P₀) : SSet.{u}) ≅
      (fullSubcategory B P₀ : SSet.{u}) := by
  let i₀ := (fullSubcategory B P₀).ι
  let i₁ := (fullSubcategory B P₁).ι
  let j := SSet.Subcomplex.homOfLE
    (show fullSubcategory B P₀ ≤ fullSubcategory B P₁ from fun d s hs v ↦ h _ (hs v))
  let hb := isPullback_pullProperty i₁ P₀
  let inv := hb.lift j (𝟙 _) (by rw [Category.id_comp]; exact SSet.Subcomplex.homOfLE_ι _)
  refine ⟨pullPropertyMap i₁ P₀, inv, ?_, hb.lift_snd _ _ _⟩
  apply hb.hom_ext
  · apply (cancel_mono i₁).1
    simp only [Category.assoc, Category.id_comp, inv, reassoc_of% (hb.lift_fst _ _ _)]
    rw [show j ≫ i₁ = i₀ from rfl, pullPropertyMap_ι]
  · simp only [Category.assoc, Category.id_comp, inv, hb.lift_snd, Category.comp_id]

private abbrev overcategoryMap {S X Y : SSet.{u}} (f : X ⟶ Y) {σ : S ⟶ X} {τ : S ⟶ Y}
    (h : σ ≫ f = τ) : simplicialOvercategory σ ⟶ simplicialOvercategory τ :=
  simplicialOvercategoryChange σ (𝟙 S) f ((Category.id_comp _).trans h)

private theorem trivialKanFibrations_overcategoryMap_point {X Y : SSet.{u}}
    (f : X ⟶ Y) (hf : IsRightFibration f) {σ : (Δ[0] : SSet.{u}) ⟶ X}
    {τ : (Δ[0] : SSet.{u}) ⟶ Y} (h : σ ≫ f = τ) :
    trivialKanFibrations (overcategoryMap f h) := by
  subst τ
  change trivialKanFibrations (simplicialOvercategoryPostcomp σ f)
  apply (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared σ) (simplicialOvercategoryIsoShared (σ ≫ f))
      (simplicialOvercategoryPostcomp_isoShared σ f).symm)).2
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
    ((isRightFibration_iff_rightFibrations f).1 hf) σ

private def mapLink {A A' B B' S : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (f : B ⟶ B') (g : A ⟶ A') (w : i ≫ f = g ≫ i') {σ : S ⟶ B} {τ : S ⟶ B'}
    (h : σ ≫ f = τ) : relativeLink i σ ⟶ relativeLink i' τ :=
  pullback.lift (pullback.fst _ _ ≫ overcategoryMap f h) (linkProjection i σ ≫ g) (by
    rw [Category.assoc, simplicialOvercategoryChange_projection,
      ← Category.assoc, pullback.condition, Category.assoc, w, Category.assoc])

@[reassoc]
private theorem mapLink_fst {A A' B B' S : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (f : B ⟶ B') (g : A ⟶ A') (w : i ≫ f = g ≫ i') {σ : S ⟶ B} {τ : S ⟶ B'}
    (h : σ ≫ f = τ) : mapLink f g w h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ overcategoryMap f h :=
  pullback.lift_fst _ _ _

private theorem isPullback_mapLink {A A' B B' S : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    {f : B ⟶ B'} {g : A ⟶ A'} (hP : IsPullback i g f i') {σ : S ⟶ B} {τ : S ⟶ B'}
    (h : σ ≫ f = τ) : IsPullback (pullback.fst _ _) (mapLink f g hP.w h)
      (overcategoryMap f h) (pullback.fst _ _) := by
  apply IsPullback.of_bot ?_ (mapLink_fst f g hP.w h).symm
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection τ) i')
  rw [show mapLink f g hP.w h ≫ linkProjection i' τ = linkProjection i σ ≫ g from
    pullback.lift_snd _ _ _, simplicialOvercategoryChange_projection]
  exact (IsPullback.of_hasPullback (simplicialOvercategoryProjection σ) i).paste_vert hP

private theorem linkEvaluation_mapLink {A A' B B' S : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (f : B ⟶ B') (g : A ⟶ A') (w : i ≫ f = g ≫ i') {σ : S ⟶ B} {τ : S ⟶ B'}
    (h : σ ≫ f = τ) :
    simplicialJoinBifunctor.map (mapLink f g w h ×ₘ 𝟙 S) ≫ linkEvaluation i' τ =
      linkEvaluation i σ ≫ f := by
  rw [linkEvaluation_on_probe, mapLink_fst, simplicialOvercategoryHomEquiv_change,
    ← prod_id]
  rw [show simplicialJoinBifunctor.map (𝟙 (relativeLink i σ, S)) = 𝟙 _ from
    simplicialJoinBifunctor.map_id _, Category.id_comp]
  have he := linkEvaluation_on_probe i σ (𝟙 (relativeLink i σ))
  rw [← prod_id, show simplicialJoinBifunctor.map (𝟙 (relativeLink i σ, S)) = 𝟙 _ from
    simplicialJoinBifunctor.map_id _, Category.id_comp, Category.id_comp] at he
  rw [← he]

private theorem point_postcomp {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u}) ⟶ A) ≫ f =
      SSet.yonedaEquiv.symm (f.app _ x) := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.const_comp]

/-- The point-comma projection induced by a map on the ambient category,
with the domain full subcategory selected by pullback of the object property. -/
def commaProjection {A B : SSet.{u}} (f : A ⟶ B) (P : ObjectProperty B.HomotopyCategory)
    (x : A _⦋0⦌) : commaLink (P.inverseImage (SSet.mapHomotopyCategory f)) x ⟶
      commaLink P (f.app _ x) :=
  mapLink f (pullPropertyMap f P) (pullPropertyMap_ι f P).symm (point_postcomp f x)

/-- The projection from the iterated comma over a right fibration is a
trivial Kan fibration on the original point slices. -/
theorem trivialKanFibrations_commaProjection {A B : SSet.{u}} (f : A ⟶ B)
    (hf : IsRightFibration f) (P : ObjectProperty B.HomotopyCategory) (x : A _⦋0⦌) :
    trivialKanFibrations (commaProjection f P x) := by
  apply trivialKanFibrations.of_isPullback (isPullback_mapLink (isPullback_pullProperty f P)
    (point_postcomp f x))
  exact trivialKanFibrations_overcategoryMap_point f hf (point_postcomp f x)

/-- The comma projection retains the whole evaluation after postcomposition,
with the original cone point fixed by the join map. -/
theorem commaProjection_inducedCone {A B D : SSet.{u}} (f : A ⟶ B)
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) (x : A _⦋0⦌) :
    simplicialJoinBifunctor.map (commaProjection f P x ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone P F (f.app _ x) =
    inducedCommaCone (P.inverseImage (SSet.mapHomotopyCategory f)) (f ≫ F) x := by
  unfold inducedCommaCone
  rw [← Category.assoc, commaProjection, linkEvaluation_mapLink, Category.assoc]

private theorem relativeColimit_iff_actual {K D E : SSet.{u}} (p : D ⟶ E)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) :
    IsRelativeColimitDiagram p c ↔ IsRelativeColimit p c :=
  (isRelativeColimitDiagram_iff_rlp p c).trans
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ c p).symm

private theorem isRelativeColimitDiagram_commaProjection
    {A B D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    (f : A ⟶ B) (hf : IsRightFibration f) (P : ObjectProperty B.HomotopyCategory)
    (F : B ⟶ D) (p : D ⟶ E) [InnerFibration p] (x : A _⦋0⦌)
    (hc : IsRelativeColimitDiagram p (inducedCommaCone P F (f.app _ x))) :
    IsRelativeColimitDiagram p
      (inducedCommaCone (P.inverseImage (SSet.mapHomotopyCategory f)) (f ≫ F) x) := by
  rw [← commaProjection_inducedCone f P F x]
  apply (relativeColimit_iff_actual _ _).2
  exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p
    (isCofinal_of_trivialKanFibrations (trivialKanFibrations_commaProjection f hf P x)) _).1
    ((relativeColimit_iff_actual _ _).1 hc)

private abbrev commaProjectionToSubcategory {B : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) :=
  linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x)

private theorem isRightFibration_commaProjectionToSubcategory {B : SSet.{u}} [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) :
    IsRightFibration (commaProjectionToSubcategory P x) := by
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  apply (isRightFibration_iff_rightFibrations _).2
  exact LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection σ) (fullSubcategory B P).ι)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection σ))

/-- Arrows of the larger comma object whose sources lie in the smaller subcategory. -/
abbrev commaSubcategoryProperty {B : SSet.{u}}
    (P₀ P₁ : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) :
    ObjectProperty (commaLink P₁ x).HomotopyCategory :=
  (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι)).inverseImage
    (SSet.mapHomotopyCategory (linkProjection (fullSubcategory B P₁).ι (SSet.yonedaEquiv.symm x)))

private theorem isPullback_commaSubcategory {B : SSet.{u}} {P₀ P₁ : ObjectProperty B.HomotopyCategory}
    (h : P₀ ≤ P₁) (x : B _⦋0⦌) :
    IsPullback ((fullSubcategory (commaLink P₁ x) (commaSubcategoryProperty P₀ P₁ x)).ι ≫ pullback.fst _ _)
      (pullPropertyMap (commaProjectionToSubcategory P₁ x) (pullProperty (fullSubcategory B P₁).ι P₀) ≫
        (nestedSubcategoryIso h).hom)
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x)) (fullSubcategory B P₀).ι := by
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let i₁ := (fullSubcategory B P₁).ι
  let π := commaProjectionToSubcategory P₁ x
  let Q := pullProperty i₁ P₀
  let e := nestedSubcategoryIso h
  have hP := (isPullback_pullProperty π Q).paste_horiz
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection σ) i₁)
  refine hP.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  · simp only [Iso.refl_hom, Category.id_comp]; rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  · change (fullSubcategory _ Q).ι ≫ i₁ ≫ 𝟙 B =
      pullPropertyMap i₁ P₀ ≫ (fullSubcategory B P₀).ι
    rw [Category.comp_id, pullPropertyMap_ι]

/-- At any vertex, the comma object of the smaller full subcategory is the
full subcategory of the larger comma object on arrows whose sources lie
in the smaller full subcategory. The comparison is over the original
ambient overcategory. -/
def commaSubcategoryIso {B : SSet.{u}} {P₀ P₁ : ObjectProperty B.HomotopyCategory}
    (h : P₀ ≤ P₁) (x : B _⦋0⦌) :
    (fullSubcategory (commaLink P₁ x) (commaSubcategoryProperty P₀ P₁ x) : SSet.{u}) ≅
      commaLink P₀ x :=
  (isPullback_commaSubcategory h x).isoPullback

/-- Restriction to the full subcategory of the larger comma object and
evaluation of the smaller comma object give the same literal cone. -/
theorem commaSubcategoryIso_inducedCone {B D : SSet.{u}} {P₀ P₁ : ObjectProperty B.HomotopyCategory}
    (h : P₀ ≤ P₁) (F : B ⟶ D) (x : B _⦋0⦌) :
    simplicialJoinBifunctor.map
      ((fullSubcategory (commaLink P₁ x) (commaSubcategoryProperty P₀ P₁ x)).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone P₁ F x =
    simplicialJoinBifunctor.map ((commaSubcategoryIso h x).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone P₀ F x := by
  simp only [inducedCommaCone, ← Category.assoc, linkEvaluation_on_probe,
    commaSubcategoryIso, IsPullback.isoPullback_hom_fst]

/-- Transitivity at a specified vertex requires the middle extension only at
objects in its incoming comma. The outer tests use the original colimit cone. -/
theorem isRelativeColimitDiagram_inducedCommaCone_iff_of_middleExtensionAt
    {B D E : SSet.{u}} [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P₀ P₁ : ObjectProperty B.HomotopyCategory} (h : P₀ ≤ P₁) (F : B ⟶ D)
    (p : D ⟶ E) [InnerFibration p]
    (x : B _⦋0⦌)
    (h₁ : ∀ f : (commaLink P₁ x) _⦋0⦌,
      IsRelativeColimitDiagram p (inducedCommaCone
        (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
        ((fullSubcategory B P₁).ι ≫ F)
        ((linkProjection (fullSubcategory B P₁).ι (SSet.yonedaEquiv.symm x)).app _ f))) :
    IsRelativeColimitDiagram p (inducedCommaCone P₁ F x) ↔
      IsRelativeColimitDiagram p (inducedCommaCone P₀ F x) := by
  let i₁ := (fullSubcategory B P₁).ι
  let Q := pullProperty i₁ P₀
  let R := commaSubcategoryProperty P₀ P₁ x
  let π := commaProjectionToSubcategory P₁ x
  let c := inducedCommaCone P₁ F x
  have hπ := isRightFibration_commaProjectionToSubcategory P₁ x
  let : (fullSubcategory B P₁ : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P₁
  let : InnerFibration π := (SSet.innerFibration_iff π).2
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _
      ((isRightFibration_iff_rightFibrations _).1 hπ))
  let : (commaLink P₁ x).Quasicategory := SSet.quasicategory_of_innerFibration π
  let G := π ≫ (i₁ ≫ F)
  have hG : IsPointwiseRelativeLeftKanExtension R ((fullSubcategory (commaLink P₁ x) R).ι ≫ G)
      p (G ≫ p) G := by
    refine ⟨rfl, rfl, fun f ↦ ?_⟩
    exact isRelativeColimitDiagram_commaProjection π hπ Q (i₁ ≫ F) p f (h₁ f)
  have hc : simplicialJoinInl (commaLink P₁ x) Δ[0] ≫ c = G := by
    simp only [c, inducedCommaCone, linkEvaluation_inl_assoc, G, π, i₁]
  apply (relativeColimit_iff_actual _ _).trans
  apply (isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hG c hc).trans
  rw [show simplicialJoinBifunctor.map ((fullSubcategory (commaLink P₁ x) R).ι ×ₘ 𝟙 Δ[0]) ≫ c = _ from
    commaSubcategoryIso_inducedCone h F x]
  exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p
    (isCofinal_of_isIso (commaSubcategoryIso h x).hom) (inducedCommaCone P₀ F x)).symm.trans
      (relativeColimit_iff_actual _ _).symm

/-- **HTT Proposition 4.3.2.8.** If the restriction to `C₁` is a pointwise
relative left Kan extension of its restriction to the smaller full
subcategory, then the given functor is a pointwise relative left Kan
extension from `C₁` exactly when it is one from `C₀`. The same statement
applies to the printed categorical fibration by its inner fibration
property. -/
theorem isPointwiseRelativeLeftKanExtension_iff_of_middleExtension
    {B D E : SSet.{u}} [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P₀ P₁ : ObjectProperty B.HomotopyCategory} (h : P₀ ≤ P₁) (F : B ⟶ D)
    (p : D ⟶ E) [InnerFibration p] (G : B ⟶ E)
    {F₀ : (fullSubcategory (fullSubcategory B P₁ : SSet.{u})
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι)) : SSet.{u}) ⟶ D}
    (h₁ : IsPointwiseRelativeLeftKanExtension
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι)) F₀ p
      ((fullSubcategory B P₁).ι ≫ G) ((fullSubcategory B P₁).ι ≫ F)) :
    IsPointwiseRelativeLeftKanExtension P₁ ((fullSubcategory B P₁).ι ≫ F) p G F ↔
      IsPointwiseRelativeLeftKanExtension P₀ ((fullSubcategory B P₀).ι ≫ F) p G F := by
  have hh := fun x ↦ isRelativeColimitDiagram_inducedCommaCone_iff_of_middleExtensionAt
    h F p x (fun f ↦ h₁.pointwise _)
  exact ⟨fun t ↦ ⟨rfl, t.base_eq, fun x ↦ (hh x).1 (t.pointwise x)⟩,
    fun t ↦ ⟨rfl, t.base_eq, fun x ↦ (hh x).2 (t.pointwise x)⟩⟩

end

end HigherToposTheory.PointwiseKanExtension
