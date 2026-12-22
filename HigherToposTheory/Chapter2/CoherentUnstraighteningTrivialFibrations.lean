module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.CovariantModelStructure
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import Mathlib.CategoryTheory.LiftingProperties.Over

/-!
# Unstraightening projective trivial fibrations

An objectwise trivial Kan fibration gives a trivial fibration on the nerves
of the associated correspondences. Joining the original lifting square
with the apex tests the prescribed base and apex simultaneously.
-/

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

open SimplicialPresheaf.Correspondence

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem correspondence_rlp {F G : SimplicialPresheafDiagram B} (a : F ⟶ G)
    (ha : ∀ x, (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component a x)) :
    (monomorphisms SSet.{u}).rlp (simplicialNerveFunctor.map (map a)) := by
  apply JoyalBergner.nerve_rlp_monomorphisms
  apply (JoyalBergner.bergnerGenerators_rlp_iff _).2
  refine ⟨fun x ↦ ⟨x, rfl⟩, ?_⟩
  intro x y
  cases x <;> cases y
  case some.none x => exact ha x
  all_goals exact MorphismProperty.of_isIso _ (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
private theorem join_exists_lift {U V C D : SSet.{u}} (i : U ⟶ V) [Mono i]
    (q : C ⟶ D) (hq : (monomorphisms SSet.{u}).rlp q)
    (a : simplicialJoin U (Δ[0] : SSet.{u}) ⟶ C)
    (b : simplicialJoin V (Δ[0] : SSet.{u}) ⟶ D) (c : V ⟶ C)
    (h₁ : simplicialJoinInl U Δ[0] ≫ a = i ≫ c)
    (h₂ : c ≫ q = simplicialJoinInl V Δ[0] ≫ b)
    (h₃ : a ≫ q = simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ b) :
    ∃ l : simplicialJoin V (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl V Δ[0] ≫ l = c ∧
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ l = a ∧ l ≫ q = b := by
  let E : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  let k : E ⟶ (Δ[0] : SSet.{u}) := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let L := fun X ↦ simplicialJoinRightUnitIso
    (show IsInitial E from Subcomplex.isInitialBot) X
  have hL (X : SSet.{u}) : (L X).hom = simplicialJoinInl X E :=
    simplicialJoinRightUnitIso_hom Subcomplex.isInitialBot X
  let P := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) i k
  let c' := (L V).inv ≫ c
  have hj (W : SSet.{u}) : (L W).hom ≫ simplicialJoinBifunctor.map (𝟙 W ×ₘ k) =
      simplicialJoinInl W Δ[0] := by
    rw [hL, simplicialJoinInl_naturality, Category.id_comp]
  have hw : simplicialJoinBifunctor.map (i ×ₘ 𝟙 E) ≫ c' =
      simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ a := by
    apply (cancel_epi (L U).hom).1
    have hn : (L U).hom ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 E) = i ≫ (L V).hom := by
      rw [hL, hL, simplicialJoinInl_naturality]
    rw [← Category.assoc, hn, Category.assoc, ← Category.assoc (L U).hom, hj, h₁]
    simp only [c', Iso.hom_inv_id_assoc]
  have hc : c' ≫ q = simplicialJoinBifunctor.map (𝟙 V ×ₘ k) ≫ b := by
    apply (cancel_epi (L V).hom).1
    rw [← Category.assoc (L V).hom _ b, hj]
    simpa only [c', Category.assoc, Iso.hom_inv_id_assoc] using h₂
  let f := P.isPushout.desc c' a hw
  let sq : CommSq f P.ι q b := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, hc, ← Category.assoc, P.inl_ι]
      rfl
    · rw [← Category.assoc, P.isPushout.inr_desc, h₃, ← Category.assoc, P.inr_ι]
      rfl⟩
  let := (hq P.ι (mono_of_isPushout_join i k P.isPushout.flip P.inr_ι P.inl_ι)).sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · have he : simplicialJoinInl V Δ[0] = (L V).hom ≫ P.inl ≫ P.ι :=
      (hj V).symm.trans (congrArg ((L V).hom ≫ ·) P.inl_ι.symm)
    rw [he, Category.assoc, Category.assoc, sq.fac_left, P.isPushout.inl_desc]
    simp only [c', Iso.hom_inv_id_assoc]
  · change (((Functor.curry.obj simplicialJoinBifunctor).map i).app Δ[0]) ≫ sq.lift = a
    rw [← P.inr_ι, Category.assoc, sq.fac_left, P.isPushout.inr_desc]

private abbrev unstraighteningCone (φ : coherentRealization.obj S ⟶ B)
    {X : SSet.{u}} (p : X ⟶ S) (F : SimplicialPresheafDiagram B) :=
  coherentUnstraighteningJoinEquiv p (φ ≫ inclusion F.presheaf) (apex F.presheaf)

set_option backward.isDefEq.respectTransparency false in
private theorem unstraighteningCone_pre (φ : coherentRealization.obj S ⟶ B)
    {X Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (i : X ⟶ Y) (hi : i ≫ q = p)
    (F : SimplicialPresheafDiagram B) (m : Over.mk q ⟶ (coherentUnstraighteningFunctor φ).obj F) :
    (unstraighteningCone φ p F ((Over.homMk i hi : Over.mk p ⟶ Over.mk q) ≫ m)).val =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ (unstraighteningCone φ q F m).val := by
  let t := coherentUnstraighteningNervePoint (D := asSCat F.presheaf) (apex F.presheaf)
  let b := (coherentRealizationAdjunction.homEquiv S _) (φ ≫ inclusion F.presheaf)
  let π := pullback.fst (simplicialOvercategoryProjection t) b
  exact (congrArg (fun z ↦ (simplicialOvercategoryHomEquiv t X z).val) (Category.assoc i m.left π)).trans
    (simplicialOvercategoryHomEquiv_naturality t i (m.left ≫ π))

set_option backward.isDefEq.respectTransparency false in
private theorem unstraighteningCone_post (φ : coherentRealization.obj S ⟶ B)
    {X : SSet.{u}} (p : X ⟶ S) {F G : SimplicialPresheafDiagram B}
    (a : F ⟶ G) (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F) :
    (unstraighteningCone φ p G (m ≫ (coherentUnstraighteningFunctor φ).map a)).val =
      (unstraighteningCone φ p F m).val ≫ simplicialNerveFunctor.map (map a) := by
  let eF := coherentUnstraighteningHomEquiv p φ (inclusion F.presheaf) (apex F.presheaf)
  let eG := coherentUnstraighteningHomEquiv p φ (inclusion G.presheaf) (apex G.presheaf)
  let g := eF m
  let n := m ≫ (coherentUnstraighteningFunctor φ).map a
  let ga : coherentStraighteningMarkedMaps p φ G.presheaf :=
    ⟨g.val ≫ map a, by
      rw [← Category.assoc, g.property.1, inclusion_map],
      (congrArg (map a).obj g.property.2).trans (map_apex _)⟩
  have hga : eG n = ga := by
    apply (coherentStraighteningMarkedEquiv p φ G.presheaf).injective
    have hn := coherentStraighteningHomEquiv_naturality_diagram φ (Over.mk p) m a
    have hn' : coherentStraighteningHomEquiv φ (Over.mk p) G n =
        coherentStraighteningHomEquiv φ (Over.mk p) F m ≫ a := hn
    apply SimplicialPresheaf.Transformation.ext_mapValue
    intro x
    change SimplicialPresheafDiagram.component (coherentStraighteningHomEquiv φ (Over.mk p) G n) x = _
    rw [hn', SimplicialPresheafDiagram.component_comp, coherentStraighteningHomEquiv_mk_component,
      show (coherentStraighteningMarkedEquiv p φ G.presheaf) ga =
        coherentStraighteningMarkedToTransformation p φ G.presheaf ga from rfl,
      markedToTransformation_value]
    exact homMap_comp (F := g.val) (G := map a) (H := ga.val) rfl
      (congrArg (fun f : B ⟶ asSCat F.presheaf ↦ f.obj x) g.property.1)
      g.property.2 rfl rfl (markedMap_old_obj p φ G.presheaf ga x) ga.property.2
  let leg := pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
    (coherentRealization.map p ≫ φ)
  have key : (coherentRealizationAdjunction.homEquiv _ _).symm (unstraighteningCone φ p G n).val =
      (coherentRealizationAdjunction.homEquiv _ _).symm (unstraighteningCone φ p F m).val ≫ map a := by
    calc
      _ = leg ≫ (eG n).val :=
        (coherentUnstraighteningHomEquiv_coneLeg p φ (inclusion G.presheaf) (apex G.presheaf) n).symm
      _ = (leg ≫ g.val) ≫ map a :=
        (congrArg (fun k : coherentStraighteningMarkedMaps p φ G.presheaf ↦ leg ≫ k.val) hga).trans
          (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ map a)
        (coherentUnstraighteningHomEquiv_coneLeg p φ (inclusion F.presheaf) (apex F.presheaf) m)
  apply (coherentRealizationAdjunction.homEquiv _ _).symm.injective
  rw [coherentRealizationAdjunction.homEquiv_naturality_right_symm]
  exact key

public section

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a monomorphism over the base against the literal unstraightening of
a map whose components are trivial Kan fibrations. -/
theorem coherentUnstraightening_lift_mono (φ : coherentRealization.obj S ⟶ B)
    {F G : SimplicialPresheafDiagram B} (a : F ⟶ G)
    (ha : ∀ x, (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component a x))
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (p : Y ⟶ S) :
    HasLiftingProperty (Over.homMk i rfl : Over.mk (i ≫ p) ⟶ Over.mk p)
      ((coherentUnstraighteningFunctor φ).map a) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let ef := unstraighteningCone φ (i ≫ p) F
  let eg := unstraighteningCone φ p G
  let el := unstraighteningCone φ p F
  let q := simplicialNerveFunctor.map (map a)
  let c := p ≫ (coherentRealizationAdjunction.homEquiv _ _) (φ ≫ inclusion F.presheaf)
  obtain ⟨l, hbase, hleft, hright⟩ := join_exists_lift i q (correspondence_rlp a ha)
    (ef f).val (eg g).val c
    ((ef f).property.1.trans (Category.assoc _ _ _))
    (by
      rw [(eg g).property.1]
      dsimp only [c, q]
      rw [Category.assoc, ← coherentRealizationAdjunction.homEquiv_naturality_right,
        Category.assoc, inclusion_map])
    (by
      rw [← unstraighteningCone_post, ← unstraighteningCone_pre φ i rfl]
      exact congrArg (fun k ↦ (unstraighteningCone φ (i ≫ p) G k).val) sq.w)
  have hapex : simplicialJoinInr Y (Δ[0] : SSet.{u}) ≫ l =
      coherentUnstraighteningNervePoint (D := asSCat F.presheaf) (apex F.presheaf) := by
    rw [← Category.id_comp (simplicialJoinInr Y Δ[0]), ← simplicialJoinInr_naturality i (𝟙 _),
      Category.assoc, hleft]
    exact (ef f).property.2
  let m := el.symm ⟨l, hbase, hapex⟩
  have hm : (el m).val = l := congrArg Subtype.val (el.apply_symm_apply _)
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply ef.injective
    apply Subtype.ext
    rw [unstraighteningCone_pre φ i rfl]
    change simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ (el m).val = _
    rw [hm, hleft]
  · apply eg.injective
    apply Subtype.ext
    rw [unstraighteningCone_post]
    change (el m).val ≫ q = _
    rw [hm, hright]


set_option backward.isDefEq.respectTransparency false in
/-- Unstraightening sends objectwise trivial Kan fibrations to trivial Kan
fibrations on the original total spaces. -/
theorem coherentUnstraightening_rlp_monomorphisms (φ : coherentRealization.obj S ⟶ B)
    {F G : SimplicialPresheafDiagram B} (a : F ⟶ G)
    (ha : ∀ x, (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component a x)) :
    (monomorphisms SSet.{u}).rlp ((coherentUnstraighteningFunctor φ).map a).left := by
  intro X Y i hi
  let : Mono i := hi
  exact hasLiftingProperty_left_of_forall_over _ _ fun p ↦
    coherentUnstraightening_lift_mono φ a ha i p

end

end

end HigherToposTheory
