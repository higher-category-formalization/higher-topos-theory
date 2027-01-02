module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CartesianOvercategories
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# The comma simplicial set at an included vertex

[HTT Remark 4.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=290),
printed p. 272 (April 9, 2017). At a vertex of the original full subcategory, the
relative link is its overcategory in that subcategory. The identity gives a
right-anodyne point of this link, and the restriction of the canonical cone
along that point is the constant edge at the chosen vertex.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B S T : SSet.{u}} (P : ObjectProperty B.HomotopyCategory)

private theorem range_linkEvaluation_le (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    SSet.Subcomplex.range (linkEvaluation (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι)) ≤
      fullSubcategory B P := by
  apply HigherToposTheory.simplicialJoin_range_le_fullSubcategory P
  · rw [linkEvaluation_inl]
    rintro d _ ⟨y, rfl⟩
    exact ((linkProjection (fullSubcategory B P).ι
      (σ ≫ (fullSubcategory B P).ι)).app d y).property
  · rw [linkEvaluation_inr]
    rintro d _ ⟨y, rfl⟩
    exact (σ.app d y).property

/-- The actual link evaluation lifts to the full subcategory whenever its fixed diagram does. -/
def fullSubcategoryLinkEvaluation (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    simplicialJoin (relativeLink (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι)) S ⟶
      (fullSubcategory B P : SSet.{u}) :=
  SSet.Subcomplex.lift (linkEvaluation (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι))
    (range_linkEvaluation_le P σ)

@[reassoc (attr := simp)]
theorem fullSubcategoryLinkEvaluation_ι (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    fullSubcategoryLinkEvaluation P σ ≫ (fullSubcategory B P).ι =
      linkEvaluation (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι) :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem fullSubcategoryLinkEvaluation_inl (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    simplicialJoinInl _ _ ≫ fullSubcategoryLinkEvaluation P σ =
      linkProjection (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι) := by
  apply (cancel_mono (fullSubcategory B P).ι).1
  rw [Category.assoc, fullSubcategoryLinkEvaluation_ι, linkEvaluation_inl]

@[reassoc (attr := simp)]
theorem fullSubcategoryLinkEvaluation_inr (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    simplicialJoinInr _ _ ≫ fullSubcategoryLinkEvaluation P σ = σ := by
  apply (cancel_mono (fullSubcategory B P).ι).1
  rw [Category.assoc, fullSubcategoryLinkEvaluation_ι, linkEvaluation_inr]

private def toFullSubcategoryLink (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    simplicialOvercategory σ ⟶ relativeLink (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι) :=
  pullback.lift (simplicialOvercategoryPostcomp σ (fullSubcategory B P).ι)
    (simplicialOvercategoryProjection σ)
    (simplicialOvercategoryPostcomp_projection σ (fullSubcategory B P).ι)

private def fromFullSubcategoryLink (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    relativeLink (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι) ⟶ simplicialOvercategory σ :=
  (simplicialOvercategoryHomEquiv σ _).symm
    ⟨fullSubcategoryLinkEvaluation P σ, fullSubcategoryLinkEvaluation_inr P σ⟩

private theorem fromFullSubcategoryLink_evaluation (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    (simplicialOvercategoryHomEquiv σ _ (fromFullSubcategoryLink P σ)).val =
      fullSubcategoryLinkEvaluation P σ := by
  rw [fromFullSubcategoryLink, Equiv.apply_symm_apply]

private theorem fromFullSubcategoryLink_projection (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    fromFullSubcategoryLink P σ ≫ simplicialOvercategoryProjection σ =
      linkProjection (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι) := by
  rw [simplicialOvercategoryProjection_homEquiv, fromFullSubcategoryLink_evaluation,
    fullSubcategoryLinkEvaluation_inl]

private theorem fromFullSubcategoryLink_postcomp (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    fromFullSubcategoryLink P σ ≫ simplicialOvercategoryPostcomp σ (fullSubcategory B P).ι =
      pullback.fst _ _ := by
  apply (simplicialOvercategoryHomEquiv (σ ≫ (fullSubcategory B P).ι) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_postcomp, fromFullSubcategoryLink_evaluation,
    fullSubcategoryLinkEvaluation_ι]
  have h := linkEvaluation_on_probe (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι)
    (𝟙 _)
  rw [Category.id_comp, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp] at h
  exact h

/-- The actual link of a diagram in a full subcategory is its overcategory in
the full subcategory. The comparison uses postcomposition to the ambient
overcategory and the original overcategory projection. -/
def fullSubcategoryLinkIso (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    simplicialOvercategory σ ≅ relativeLink (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι) where
  hom := toFullSubcategoryLink P σ
  inv := fromFullSubcategoryLink P σ
  hom_inv_id := by
    apply (simplicialOvercategoryHomEquiv σ _).injective
    apply Subtype.ext
    apply (cancel_mono (fullSubcategory B P).ι).1
    rw [← simplicialOvercategoryHomEquiv_postcomp, Category.assoc, fromFullSubcategoryLink_postcomp,
      toFullSubcategoryLink, pullback.lift_fst]
    simpa only [Category.id_comp] using
      simplicialOvercategoryHomEquiv_postcomp σ (fullSubcategory B P).ι (𝟙 _)
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, toFullSubcategoryLink, pullback.lift_fst,
        fromFullSubcategoryLink_postcomp, Category.id_comp]
    · rw [Category.assoc, toFullSubcategoryLink, pullback.lift_snd,
        fromFullSubcategoryLink_projection, Category.id_comp]

@[reassoc (attr := simp)]
theorem fullSubcategoryLinkIso_hom_fst (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    (fullSubcategoryLinkIso P σ).hom ≫ pullback.fst _ _ =
      simplicialOvercategoryPostcomp σ (fullSubcategory B P).ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fullSubcategoryLinkIso_hom_projection (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    (fullSubcategoryLinkIso P σ).hom ≫ linkProjection (fullSubcategory B P).ι (σ ≫ (fullSubcategory B P).ι) =
      simplicialOvercategoryProjection σ :=
  pullback.lift_snd _ _ _

/-- The actual lifted evaluation is classified by the inverse of the link comparison. -/
theorem fullSubcategoryLinkIso_inv_evaluation (σ : S ⟶ (fullSubcategory B P : SSet.{u})) :
    (simplicialOvercategoryHomEquiv σ _ (fullSubcategoryLinkIso P σ).inv).val =
      fullSubcategoryLinkEvaluation P σ :=
  fromFullSubcategoryLink_evaluation P σ

/-- The full subcategory on any set of vertices of a quasicategory is a quasicategory. -/
theorem quasicategory_fullSubcategory [B.Quasicategory] : (fullSubcategory B P : SSet.{u}).Quasicategory := by
  constructor
  intro n j a hj hj'
  obtain ⟨b, hb⟩ := SSet.Quasicategory.hornFilling hj hj' (a ≫ (fullSubcategory B P).ι)
  have hB : SSet.Subcomplex.range b ≤ fullSubcategory B P := by
    apply HigherToposTheory.range_le_fullSubcategory_of_vertices P
    intro x
    let y : (Λ[n + 2, j] : SSet.{u}) _⦋0⦌ := ⟨x, by
      rw [SSet.horn_obj_eq_univ j 0 (by omega)]
      trivial⟩
    have hy : (a.app (op ⦋0⦌) y).val = b.app (op ⦋0⦌) x :=
      congrArg (fun (f : (Λ[n + 2, j] : SSet.{u}) ⟶ B) ↦ f.app (op ⦋0⦌) y) hb
    exact (mem_fullSubcategory_obj_zero P _).1 (hy ▸ (a.app (op ⦋0⦌) y).property)
  refine ⟨SSet.Subcomplex.lift b hB, (cancel_mono (fullSubcategory B P).ι).1 ?_⟩
  rw [Category.assoc, SSet.Subcomplex.lift_ι]
  exact hb

open LeanFormalizations.Quasicategories (IsFinal leftJoinExtensions pointOvercategoryIdentity
  isFinal_pointOvercategoryIdentity pointOvercategoryIdentity_right
  simplicialJoinUnderRightAdjunction simplicialJoinUnderRight_homEquiv_app_right)

/-- The point in the ambient simplicial set given by a vertex of the full subcategory. -/
abbrev includedVertexMap (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ B :=
  (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory B P : SSet.{u})) ≫ (fullSubcategory B P).ι

theorem includedVertexMap_eq_const (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    includedVertexMap P x = SSet.const ((fullSubcategory B P).ι.app (op ⦋0⦌) x) :=
  SSet.const_comp _ _

/-- Identify the shared point overcategory in the full subcategory with the actual
comma simplicial set of the image of the selected vertex. -/
abbrev includedVertexCommaIso (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    leftJoinExtensions (SSet.const x : Δ[0] ⟶ (fullSubcategory B P : SSet.{u})) ≅
      relativeLink (fullSubcategory B P).ι (includedVertexMap P x) :=
  (simplicialOvercategoryIsoShared (SSet.const x)).symm ≪≫
    fullSubcategoryLinkIso P (SSet.const x)

/-- The actual vertex in the comma simplicial set represented by the identity. -/
def includedVertexCommaIdentity (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    (relativeLink (fullSubcategory B P).ι (includedVertexMap P x)) _⦋0⦌ :=
  (includedVertexCommaIso P x).hom.app (op ⦋0⦌) (pointOvercategoryIdentity x)

/-- The inclusion of the identity point in the comma simplicial set. -/
abbrev includedVertexCommaIdentityInclusion (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι (includedVertexMap P x) :=
  SSet.const (includedVertexCommaIdentity P x)

theorem isFinal_includedVertexCommaIdentity [B.Quasicategory] (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    IsFinal _ (includedVertexCommaIdentity P x) := by
  let : (fullSubcategory B P : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P
  exact (isFinal_pointOvercategoryIdentity x).map_iso (includedVertexCommaIso P x)

/-- The inclusion of the identity in the actual comma simplicial set is right anodyne. -/
theorem isRightAnodyne_includedVertexCommaIdentityInclusion [B.Quasicategory]
    (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    IsRightAnodyne (includedVertexCommaIdentityInclusion P x) :=
  (isRightAnodyne_iff_rightAnodyneExtensions _).2
    (isFinal_includedVertexCommaIdentity P x).rightAnodyneExtensions_point

private def pointIdentityInBookOvercategory {C : SSet.{u}} (x : C _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const x : Δ[0] ⟶ C) :=
  SSet.const (pointOvercategoryIdentity x) ≫ (simplicialOvercategoryIsoShared (SSet.const x)).inv

private theorem pointIdentityInBookOvercategory_evaluation {C : SSet.{u}} (x : C _⦋0⦌) :
    (simplicialOvercategoryHomEquiv (SSet.const x) Δ[0]
      (pointIdentityInBookOvercategory x)).val = SSet.const x := by
  let σ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let t : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions σ := SSet.const (pointOvercategoryIdentity x)
  let e := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk σ)
  let a := e.symm t
  have ha : e a = t := e.apply_symm_apply t
  have h := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  have ht := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) t
  rw [Category.id_comp] at ht
  have hpoint : (e a).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
      pointOvercategoryIdentity x := by
    rw [ha]
    exact ht.symm.trans (SSet.yonedaEquiv_const _)
  rw [hpoint, Equiv.symm_apply_apply, ← prod_id,
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at h
  rw [← simplicialOvercategoryIsoShared_homEquiv]
  change (e.symm ((t ≫ (simplicialOvercategoryIsoShared σ).inv) ≫
    (simplicialOvercategoryIsoShared σ).hom)).right = SSet.const x
  have ht' : (t ≫ (simplicialOvercategoryIsoShared σ).inv) ≫
      (simplicialOvercategoryIsoShared σ).hom = t := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions σ ↦ (e.symm k).right) ht').trans
    ((Category.id_comp a.right).symm.trans (h.symm.trans (pointOvercategoryIdentity_right x)))

private theorem includedVertexCommaIdentityInclusion_eq (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    includedVertexCommaIdentityInclusion P x =
      pointIdentityInBookOvercategory x ≫ (fullSubcategoryLinkIso P (SSet.const x)).hom := by
  unfold pointIdentityInBookOvercategory
  rw [Category.assoc]
  exact (SSet.const_comp (pointOvercategoryIdentity x) (includedVertexCommaIso P x).hom).symm

/-- The joined cone over the identity point in the full subcategory is constant. -/
theorem includedVertexCommaIdentityInclusion_evaluationLift (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    simplicialJoinBifunctor.map (includedVertexCommaIdentityInclusion P x ×ₘ 𝟙 Δ[0]) ≫
      fullSubcategoryLinkEvaluation P (SSet.const x) = SSet.const x := by
  rw [← fullSubcategoryLinkIso_inv_evaluation, ← simplicialOvercategoryHomEquiv_naturality,
    includedVertexCommaIdentityInclusion_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact pointIdentityInBookOvercategory_evaluation x

/-- In the ambient simplicial set the actual joined cone over the identity point is the
constant edge at the image of the chosen vertex. -/
theorem includedVertexCommaIdentityInclusion_evaluation (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    simplicialJoinBifunctor.map (includedVertexCommaIdentityInclusion P x ×ₘ 𝟙 Δ[0]) ≫
      linkEvaluation (fullSubcategory B P).ι (includedVertexMap P x) =
        SSet.const ((fullSubcategory B P).ι.app (op ⦋0⦌) x) := by
  rw [← fullSubcategoryLinkEvaluation_ι, ← Category.assoc,
    includedVertexCommaIdentityInclusion_evaluationLift, SSet.const_comp]

/-- Projecting the identity point of the link gives the chosen vertex in the full subcategory. -/
theorem includedVertexCommaIdentityInclusion_projection (x : (fullSubcategory B P : SSet.{u}) _⦋0⦌) :
    includedVertexCommaIdentityInclusion P x ≫ linkProjection (fullSubcategory B P).ι (includedVertexMap P x) =
      SSet.const x := by
  have h := congrArg (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ ·)
    (includedVertexCommaIdentityInclusion_evaluationLift P x)
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    fullSubcategoryLinkEvaluation_inl, SSet.comp_const] at h
  exact h

end

end HigherToposTheory.PointwiseKanExtension
