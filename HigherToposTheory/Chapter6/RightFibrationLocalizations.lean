module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction

import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter7.AdjunctionRestriction
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness

/-!
# Base change of localizations along right fibrations

Let `L : P ⟶ X` be a localization, that is, a functor with a fully faithful right adjoint `R`, and
let `q : E ⟶ X` be a right fibration. We show that the projection `P ×_X E ⟶ E` is again a
localization, and that its right adjoint covers `R`
(`IsQuasicategoryLeftAdjoint.exists_rightAdjoint_pullback_fst`).

In the case of the slice `E = X_{/U}`, this is the localization of slices which is used in the proof
of [HTT Proposition 6.3.5.1(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=634).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace HigherToposTheory

noncomputable section

/-! ### Ordinary categories -/

private theorem isIso_unit_app_of_isIso_unit_app {Q : Type u₁} {P : Type u₂} {E : Type u₃}
    {X : Type u₄}
    [Category.{v₁} Q] [Category.{v₂} P] [Category.{v₃} E] [Category.{v₄} X]
    {l : P ⥤ X} {r : X ⥤ P} (adj : l ⊣ r) {l' : Q ⥤ E} {r' : E ⥤ Q} (adj' : l' ⊣ r')
    {p : Q ⥤ P} {q : E ⥤ X} (α : p ⋙ l ≅ l' ⋙ q) [p.ReflectsIsomorphisms]
    (lift : ∀ {a b : Q} (f : p.obj a ⟶ p.obj b) (s : l'.obj a ⟶ l'.obj b),
      l.map f ≫ α.hom.app b = α.hom.app a ≫ q.map s → ∃ t : a ⟶ b, p.map t = f ∧ l'.map t = s)
    (w : Q) [IsIso (adj.unit.app (p.obj w))] : IsIso (adj'.unit.app w) := by
  let θ := adj'.unit.app w
  have inj {a : P} (f g : a ⟶ p.obj w) (h : l.map f = l.map g) : f = g := by
    rw [← cancel_mono (adj.unit.app (p.obj w))]
    have hf := adj.unit.naturality f
    have hg := adj.unit.naturality g
    simp only [Functor.id_map, Functor.comp_map] at hf hg
    rw [hf, hg, h]
  let b := r'.obj (l'.obj w)
  let s : l'.obj b ⟶ l'.obj w := adj'.counit.app (l'.obj w)
  let k : l.obj (p.obj b) ⟶ l.obj (p.obj w) := α.hom.app b ≫ q.map s ≫ α.inv.app w
  have : IsIso (l.map (adj.unit.app (p.obj w))) := inferInstance
  have : IsIso (adj.counit.app (l.obj (p.obj w))) :=
    IsIso.of_isIso_fac_left (adj.left_triangle_components (p.obj w))
  let f : p.obj b ⟶ p.obj w := adj.homEquiv _ _ k ≫ inv (adj.unit.app (p.obj w))
  have hf : l.map f = k := by
    rw [Functor.map_comp, Functor.map_inv, IsIso.comp_inv_eq, ← cancel_mono
      (adj.counit.app (l.obj (p.obj w))), Category.assoc, adj.left_triangle_components,
      Category.comp_id, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc,
      show l.map (r.map k) ≫ adj.counit.app (l.obj (p.obj w)) = _ from adj.counit.naturality k,
      ← Category.assoc, adj.left_triangle_components]
    exact Category.id_comp k
  obtain ⟨t, ht, ht'⟩ := lift f s (by rw [hf]; simp [k])
  have h₁ : p.map (θ ≫ t) = 𝟙 _ := by
    apply inj
    have hn := α.hom.naturality (θ ≫ t)
    simp only [Functor.comp_map] at hn
    rw [← cancel_mono (α.hom.app w), hn, Functor.map_comp, ht']
    simp [θ, s]
  have h₂ : t ≫ θ = 𝟙 _ := by
    apply (adj'.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    rw [adj'.left_triangle_components, ht']
    simp [s, b]
  have : IsIso (p.map (θ ≫ t)) := by rw [h₁]; infer_instance
  have : IsIso (θ ≫ t) := isIso_of_reflects_iso _ p
  exact ⟨t ≫ inv (θ ≫ t), by rw [← Category.assoc, IsIso.hom_inv_id], by
    have e : t ≫ (θ ≫ t) = t := by rw [← Category.assoc, h₂, Category.id_comp]
    rw [show t ≫ inv (θ ≫ t) = t by rw [IsIso.comp_inv_eq, e]]
    exact h₂⟩

/-! ### Homotopies -/

/-- If `R` is a fully faithful right adjoint of `L`, then `R ≫ L` is homotopic to the identity. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_counit {P X : SSet.{u}} [P.Quasicategory]
    [X.Quasicategory] {L : P ⟶ X} {R : X ⟶ P} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) : AreHomotopic (R ≫ L) (𝟙 X) := by
  let : X.op.Quasicategory := quasicategory_op
  let : P.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj.op
  have h := η.isEquivalenceCylinder_whisker_opCounit hη hR (𝟙 X)
  have h' := functionSpaceIsoClass_eq_of_cylinder _ fun t ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 h t)
  rw [SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc, η.opCounit.h₀, η.opCounit.h₁, Category.id_comp,
    Category.id_comp] at h'
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h'

/-- A functor homotopic to a categorical equivalence is a categorical equivalence. -/
theorem categoricalEquivalences_of_areHomotopic {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {f g : A ⟶ B} (h : AreHomotopic f g) (hf : categoricalEquivalences f) :
    categoricalEquivalences g := by
  obtain ⟨s, h₁, h₂⟩ := exists_homotopyInverse hf
  exact (categoricalEquivalences_iff_exists_inverse g).2 ⟨s,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((h.symm.comp_right s).trans h₁),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((h.symm.comp_left s).trans h₂)⟩

/-- The right adjoint of a categorical equivalence is a categorical equivalence. -/
theorem IsQuasicategoryLeftAdjoint.categoricalEquivalences_right {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} {g : B ⟶ A}
    (adj : IsQuasicategoryLeftAdjoint f g) (hf : categoricalEquivalences f) :
    categoricalEquivalences g := by
  obtain ⟨s, h₁, h₂⟩ := exists_homotopyInverse hf
  refine categoricalEquivalences_of_areHomotopic
    ((isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂).areHomotopic_rightAdjoint adj) ?_
  exact (categoricalEquivalences_iff_exists_inverse s).2 ⟨f,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩

/-! ### Lifting edges -/

private theorem exists_edge_homMk_eq {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, HomotopyCategory.homMk e = g := by
  suffices h : ∀ {a b : X.HomotopyCategory} (m : a ⟶ b),
      ∃ e : X.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e = m from h g
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨e₁, rfl⟩ := hm₁
    obtain ⟨e₂, rfl⟩ := hm₂
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    exact ⟨Edge.ofTruncated p,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

/-- An equivalence with prescribed target lifts along a right fibration of quasicategories. -/
theorem exists_vertex_iso_of_isRightFibration {E X : SSet.{u}} [E.Quasicategory] [X.Quasicategory]
    {q : E ⟶ X} (hq : IsRightFibration q) {x : X _⦋0⦌} {z : E _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk (q.app (op ⦋0⦌) z))) :
    ∃ z' : E _⦋0⦌, q.app (op ⦋0⦌) z' = x ∧
      Nonempty (HomotopyCategory.mk z' ≅ HomotopyCategory.mk z) := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_edge_homMk_eq i.inv
  have hi : IsIso (HomotopyCategory.homMk e) := he ▸ inferInstance
  obtain ⟨z', f, hf⟩ := LeanFormalizations.Quasicategories.rightFibrations_lift_invEdge
    ((isRightFibration_iff_rightFibrations _).1 hq) e ((isIso_homMk_iff_nonempty_invStruct e).1 hi)
  have hz' : q.app (op ⦋0⦌) z' = x := by
    rw [← (f.map q).tgt_eq, hf, e.tgt_eq]
  subst hz'
  have hfe : f.map q = e := Edge.ext hf
  have := isIso_homMk_of_isRightFibration q hq f (hfe ▸ hi)
  exact ⟨z', rfl, ⟨(asIso (HomotopyCategory.homMk f)).symm⟩⟩

private theorem exists_pullback_simplex {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) {n : ℕ}
    (x : X _⦋n⦌) (y : Y _⦋n⦌) (h : f.app (op ⦋n⦌) x = g.app (op ⦋n⦌) y) :
    ∃ z : (pullback f g) _⦋n⦌, (pullback.fst f g).app (op ⦋n⦌) z = x ∧
      (pullback.snd f g).app (op ⦋n⦌) z = y := by
  let t : (Δ[n] : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])
  refine ⟨yonedaEquiv t, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

private theorem pullback_simplex_ext {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) {n : ℕ}
    {x y : (pullback f g) _⦋n⦌}
    (h₁ : (pullback.fst f g).app (op ⦋n⦌) x = (pullback.fst f g).app (op ⦋n⦌) y)
    (h₂ : (pullback.snd f g).app (op ⦋n⦌) x = (pullback.snd f g).app (op ⦋n⦌) y) : x = y := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

private theorem homMk_comp_eqToHom_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : Edge x y)
    (hx : HomotopyCategory.mk x = HomotopyCategory.mk x')
    (hy : HomotopyCategory.mk y = HomotopyCategory.mk y') (d : Edge x' y')
    (h : d.edge = e.edge) :
    HomotopyCategory.homMk e ≫ eqToHom hy = eqToHom hx ≫ HomotopyCategory.homMk d := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← d.src_eq, h]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← d.tgt_eq, h]
  obtain rfl : d = e := Edge.ext h
  simp

private theorem pullbackSquare_eq {P X E : SSet.{u}} (L : P ⟶ X) (q : E ⟶ X) :
    mapHomotopyCategory (pullback.snd q L) ⋙ mapHomotopyCategory L =
      mapHomotopyCategory (pullback.fst q L) ⋙ mapHomotopyCategory q :=
  ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
    (congrArg mapHomotopyCategory (pullback.condition (f := q) (g := L)).symm)).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))

private def pullbackSquareIso {P X E : SSet.{u}} (L : P ⟶ X) (q : E ⟶ X) :
    mapHomotopyCategory (pullback.snd q L) ⋙ mapHomotopyCategory L ≅
      mapHomotopyCategory (pullback.fst q L) ⋙ mapHomotopyCategory q :=
  eqToIso (pullbackSquare_eq L q)

private theorem pullbackSquareIso_hom_app {P X E : SSet.{u}} (L : P ⟶ X) (q : E ⟶ X)
    (x : (pullback q L).HomotopyCategory) :
    ∃ h, (pullbackSquareIso L q).hom.app x = eqToHom h :=
  ⟨congrArg (fun F ↦ F.obj x) (pullbackSquare_eq L q), eqToHom_app (pullbackSquare_eq L q) x⟩

/-- An edge of a pullback along a right fibration may be prescribed by an edge in each factor whose
images are homotopic. -/
private theorem exists_edge_pullback {P X E : SSet.{u}} [P.Quasicategory] [X.Quasicategory]
    [E.Quasicategory] {L : P ⟶ X} {q : E ⟶ X} [InnerFibration q]
    {a b : (pullback q L) _⦋0⦌}
    (f : (mapHomotopyCategory (pullback.snd q L)).obj (HomotopyCategory.mk a) ⟶
      (mapHomotopyCategory (pullback.snd q L)).obj (HomotopyCategory.mk b))
    (s : (mapHomotopyCategory (pullback.fst q L)).obj (HomotopyCategory.mk a) ⟶
      (mapHomotopyCategory (pullback.fst q L)).obj (HomotopyCategory.mk b))
    (h : (mapHomotopyCategory L).map f ≫
        (pullbackSquareIso L q).hom.app _ =
      (pullbackSquareIso L q).hom.app _ ≫
        (mapHomotopyCategory q).map s) :
    ∃ t : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b,
      (mapHomotopyCategory (pullback.snd q L)).map t = f ∧
        (mapHomotopyCategory (pullback.fst q L)).map t = s := by
  obtain ⟨e, rfl⟩ := exists_edge_homMk_eq f
  obtain ⟨d, rfl⟩ := exists_edge_homMk_eq s
  have hc {n : ℕ} (x : (pullback q L) _⦋n⦌) :
      q.app (op ⦋n⦌) ((pullback.fst q L).app (op ⦋n⦌) x) =
        L.app (op ⦋n⦌) ((pullback.snd q L).app (op ⦋n⦌) x) :=
    ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q) (g := L)) (op ⦋n⦌)) x
  let e' : Edge (q.app (op ⦋0⦌) ((pullback.fst q L).app (op ⦋0⦌) a))
      (q.app (op ⦋0⦌) ((pullback.fst q L).app (op ⦋0⦌) b)) :=
    Edge.mk (e.map L).edge ((e.map L).src_eq.trans (hc a).symm)
      ((e.map L).tgt_eq.trans (hc b).symm)
  have h' : HomotopyCategory.homMk (d.map q) = HomotopyCategory.homMk e' := by
    obtain ⟨k₁, hk₁⟩ := pullbackSquareIso_hom_app L q (HomotopyCategory.mk a)
    obtain ⟨k₂, hk₂⟩ := pullbackSquareIso_hom_app L q (HomotopyCategory.mk b)
    rw [hk₁, hk₂] at h
    have h₁ := homMk_comp_eqToHom_eq (e.map L) (congrArg _ (hc a).symm) (congrArg _ (hc b).symm)
      e' rfl
    exact (cancel_epi (eqToHom (congrArg HomotopyCategory.mk (hc a).symm))).1 (h.symm.trans h₁)
  obtain ⟨d', hd', hdd'⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration q d e' h'
  obtain ⟨t, ht₁, ht₂⟩ := exists_pullback_simplex q L d'.edge e.edge (congrArg Edge.edge hd')
  let t' : Edge a b := Edge.mk t
    (pullback_simplex_ext q L
      ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ ht₁).trans d'.src_eq))
      ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ ht₂).trans e.src_eq)))
    (pullback_simplex_ext q L
      ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ ht₁).trans d'.tgt_eq))
      ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ ht₂).trans e.tgt_eq)))
  refine ⟨HomotopyCategory.homMk t', ?_, ?_⟩
  · exact congrArg HomotopyCategory.homMk (Edge.ext ht₂ : t'.map (pullback.snd q L) = e)
  · exact (congrArg HomotopyCategory.homMk (Edge.ext ht₁ : t'.map (pullback.fst q L) = d')).trans
      hdd'

/-! ### Base change -/

section

variable {P X E : SSet.{u}} [P.Quasicategory] [X.Quasicategory] {L : P ⟶ X} {R : X ⟶ P}
  {q : E ⟶ X}

omit [X.Quasicategory] in
/-- The base change of a right fibration along a functor of quasicategories has a quasicategory as
total space. -/
theorem IsRightFibration.quasicategory_pullback (hq : IsRightFibration q) (L : P ⟶ X) :
    (pullback q L).Quasicategory := by
  have := hq.innerFibration
  have : InnerFibration (pullback.snd q L) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  exact quasicategory_of_innerFibration (pullback.snd q L)

private theorem fullSubcategory_preimage {X C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : X ⟶ C) : (fullSubcategory C P).preimage f =
      fullSubcategory X (P.inverseImage (mapHomotopyCategory f)) := by
  ext d x
  change f.app d x ∈ (fullSubcategory C P).obj d ↔ _
  simp only [mem_fullSubcategory_obj, ObjectProperty.prop_inverseImage_iff,
    mapHomotopyCategory_obj_mk, NatTrans.naturality_apply]

/-- **Base change of a localization along a right fibration.** Let `L : P ⟶ X` be left adjoint to a
fully faithful functor `R`, and let `q : E ⟶ X` be a right fibration. Then the projection
`P ×_X E ⟶ E` has a fully faithful right adjoint `R'`, and the composite of `R'` with the projection
to `P` is homotopic to `q ≫ R`. -/
theorem IsQuasicategoryLeftAdjoint.exists_rightAdjoint_pullback_fst [E.Quasicategory]
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hq : IsRightFibration q) :
    ∃ R' : E ⟶ pullback q L, IsQuasicategoryLeftAdjoint (pullback.fst q L) R' ∧
      SimplicialMap.IsFullyFaithful R' ∧ AreHomotopic (R' ≫ pullback.snd q L) (q ≫ R) := by
  have := hq.innerFibration
  have := hq.quasicategory_pullback L
  have hq' : IsRightFibration (pullback.snd q L) := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q L) ((isRightFibration_iff_rightFibrations _).1 hq))
  -- The projection has a right adjoint, because `L` has one.
  obtain ⟨R', adj'⟩ : ∃ R', IsQuasicategoryLeftAdjoint (pullback.fst q L) R' := by
    rw [exists_rightAdjoint_iff_pullback_preservesRepresentability]
    intro E' E'' t p' p sq hp
    have hL := (exists_rightAdjoint_iff_pullback_preservesRepresentability L).1 ⟨R, adj⟩
      (sq.paste_vert (IsPullback.of_hasPullback q L))
      ⟨(isRightFibration_iff_rightFibrations _).2 (MorphismProperty.comp_mem _ _ _
        ((isRightFibration_iff_rightFibrations _).1 hp.1)
        ((isRightFibration_iff_rightFibrations _).1 hq)), hp.2⟩
    exact ⟨(isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback sq
        ((isRightFibration_iff_rightFibrations _).1 hp.1)), hL.2⟩
  have hRL := adj.areHomotopic_counit hR
  let W := essentialImageProperty R
  let ι := (essentialImageSubcategory R).ι
  let ρ := toEssentialImage R
  have : (essentialImageSubcategory R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hρ : ρ ≫ ι = R := toEssentialImage_ι R
  have hρe : categoricalEquivalences ρ := categoricalEquivalences_toEssentialImage hR
  -- The restriction of `L` to the essential image of `R` is an equivalence.
  have hL : categoricalEquivalences (ι ≫ L) := by
    refine categoricalEquivalences.of_precomp ρ _ hρe ?_
    rw [← Category.assoc, hρ]
    exact categoricalEquivalences_of_areHomotopic hRL.symm (categoricalEquivalences.id_mem _)
  -- The values of `R'` lie over the essential image of `R`.
  have hval (z : E _⦋0⦌) : W.inverseImage (mapHomotopyCategory (pullback.snd q L))
      (HomotopyCategory.mk (R'.app (Opposite.op ⦋0⦌) z)) := by
    obtain ⟨ff⟩ := hR.ordinary
    have := ff.full
    have := ff.faithful
    obtain ⟨A⟩ := adj.nonempty_adjunction
    obtain ⟨A'⟩ := adj'.nonempty_adjunction
    obtain ⟨z', hz', ⟨i⟩⟩ := exists_vertex_iso_of_isRightFibration hq (z := z)
      (hRL.nonempty_iso_app (q.app (Opposite.op ⦋0⦌) z))
    obtain ⟨w, hw₁, hw₂⟩ := exists_pullback_vertex q L z'
      (R.app (Opposite.op ⦋0⦌) (q.app (Opposite.op ⦋0⦌) z)) hz'
    have hW : (mapHomotopyCategory R).essImage
        ((mapHomotopyCategory (pullback.snd q L)).obj (HomotopyCategory.mk w)) := by
      rw [mapHomotopyCategory_obj_mk, hw₂]
      exact Functor.obj_mem_essImage _ (HomotopyCategory.mk (q.app (Opposite.op ⦋0⦌) z))
    have : IsIso (A.unit.app
        ((mapHomotopyCategory (pullback.snd q L)).obj (HomotopyCategory.mk w))) :=
      (Adjunction.isIso_unit_app_iff_mem_essImage A).2 hW
    have : (mapHomotopyCategory (pullback.snd q L)).ReflectsIsomorphisms := by
      refine ⟨fun {a b} f hf ↦ ?_⟩
      obtain ⟨e, rfl⟩ := exists_edge_homMk_eq (x := HomotopyCategory.objEquiv a)
        (y := HomotopyCategory.objEquiv b) f
      exact isIso_homMk_of_isRightFibration _ hq' e hf
    have h := isIso_unit_app_of_isIso_unit_app A A'
      (pullbackSquareIso L q)
      (fun {a b} f s h ↦ exists_edge_pullback (a := HomotopyCategory.objEquiv a)
        (b := HomotopyCategory.objEquiv b) f s h) (HomotopyCategory.mk w)
    let j : HomotopyCategory.mk w ≅ HomotopyCategory.mk (R'.app (Opposite.op ⦋0⦌) z) :=
      @asIso _ _ _ _ (A'.unit.app (HomotopyCategory.mk w)) h ≪≫
        (mapHomotopyCategory R').mapIso (eqToIso (congrArg HomotopyCategory.mk hw₁) ≪≫ i)
    exact (Functor.essImage.ofIso ((mapHomotopyCategory (pullback.snd q L)).mapIso j) hW)
  let W' := W.inverseImage (mapHomotopyCategory (pullback.snd q L))
  have : (fullSubcategory (pullback q L) W' : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let ι' := (fullSubcategory (pullback q L) W').ι
  let g : E ⟶ (fullSubcategory (pullback q L) W' : SSet.{u}) :=
    Subcomplex.lift R' (range_le_fullSubcategory_of_vertices _ R' hval)
  have hg : g ≫ ι' = R' := Subcomplex.lift_ι _ _
  have adjg : IsQuasicategoryLeftAdjoint (ι' ≫ pullback.fst q L) g :=
    IsQuasicategoryLeftAdjoint.restrict (by change IsQuasicategoryLeftAdjoint _ (g ≫ ι'); rwa [hg])
  -- The restriction of the projection to these objects is a base change of `ι ≫ L`.
  have he : categoricalEquivalences (ι' ≫ pullback.fst q L) := by
    let k := SSet.Subcomplex.eqToIso (fullSubcategory_preimage W (pullback.snd q L)).symm ≪≫
      (fullSubcategory P W).preimageIsoPullback (pullback.snd q L) ≪≫
        pullbackLeftPullbackSndIso q L ι
    have hk : k.hom ≫ pullback.fst q (ι ≫ L) = ι' ≫ pullback.fst q L := by
      have h : (pullbackLeftPullbackSndIso q L ι).hom ≫ pullback.fst q (ι ≫ L) =
          pullback.fst _ _ ≫ pullback.fst _ _ := pullbackLeftPullbackSndIso_hom_fst q L ι
      simp only [k, Iso.trans_hom, Category.assoc, h]
      rw [(fullSubcategory P W).preimageIsoPullback_hom_fst_assoc]
      rfl
    rw [← hk]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq).1
        |>.isCategoricalEquivalence_pullback_fst
        (.of_categoricalEquivalences _ hL)).categoricalEquivalences
  have hR' : SimplicialMap.IsFullyFaithful R' := by
    rw [← hg]
    exact ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (adjg.categoricalEquivalences_right he))).1.comp (isFullyFaithful_fullSubcategory_ι _)
  refine ⟨R', adj', hR', ?_⟩
  -- Both functors factor through the essential image of `R`, where `ι ≫ L` is invertible.
  let m : E ⟶ (essentialImageSubcategory R : SSet.{u}) :=
    Subcomplex.lift (R' ≫ pullback.snd q L) (range_le_fullSubcategory_of_vertices _ _ hval)
  have hm : m ≫ ι = R' ≫ pullback.snd q L := Subcomplex.lift_ι _ _
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse hL
  have hsρ : AreHomotopic s ρ := by
    have h := (hs₁.comp_left ρ).symm
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, hρ] at h
    refine (h.trans ?_).symm
    simpa only [Category.id_comp] using hRL.comp_right s
  have h₁ : AreHomotopic m (q ≫ ρ) := by
    have h := hs₁.comp_left m
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, hm, Category.assoc R',
      ← pullback.condition, ← Category.assoc, Category.assoc _ q s] at h
    refine h.symm.trans ((((adj'.areHomotopic_counit hR').comp_right (q ≫ s)).trans ?_))
    rw [Category.id_comp]
    exact hsρ.comp_left q
  have h₂ := h₁.comp_right ι
  rwa [hm, Category.assoc, hρ] at h₂

end

end

end HigherToposTheory
