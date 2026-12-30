module

public import HigherToposTheory.Chapter3.SharpMappingBaseRestriction
public import HigherToposTheory.Chapter3.MarkedMappingPushouts
import all HigherToposTheory.Chapter3.MarkedPullbackColimits
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem sharp_preservesColimitsOfShape {J : Type*} [Category* J]
    [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J sharp.{u} where
  preservesColimit {F} := ⟨fun {c} hc ↦ ⟨by
    apply isColimit_of_markedEdges
    · exact hc
    · intro e _
      obtain ⟨j, s, hs⟩ := exists_simplex_over_colimit hc e
      exact ⟨j, s, trivial, hs⟩⟩⟩

/-- Pull a maximally marked base object back to the total space and keep it
over the original base. This is the source shape for sharp mapping families. -/
def sharpMappingSource {S : SSet.{u}} (X : MarkedSSetOver S) :
    Over S ⥤ MarkedSSetOver S :=
  Over.post sharp ⋙ Over.pullback X.hom ⋙ Over.map X.hom

private theorem sharpMappingSource_preservesColimitsOfShape {J : Type*} [Category* J]
    [HasColimitsOfShape J (Type u)] {S : SSet.{u}} (X : MarkedSSetOver S) :
    PreservesColimitsOfShape J (sharpMappingSource X) := by
  let : PreservesColimitsOfShape J sharp.{u} := sharp_preservesColimitsOfShape
  unfold sharpMappingSource
  have : PreservesColimitsOfShape J (Over.post (X := S) sharp ⋙ Over.forget (sharp.obj S)) := by
    rw [Over.post_forget_eq_forget_comp]
    infer_instance
  let : PreservesColimitsOfShape J (Over.post (X := S) sharp) :=
    preservesColimitsOfShape_of_reflects_of_preserves _ (Over.forget (sharp.obj S))
  infer_instance

/-- Pulling a pushout of bases back to the source of a marked slice object
gives a pushout of the original marked source shapes. -/
theorem isPushout_sharpMappingSource {A B T S : SSet.{u}} (X : MarkedSSetOver S)
    {i : A ⟶ T} {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S} (h : IsPushout i k j b) :
    IsPushout ((sharpMappingSource X).map (Over.homMk i rfl : Over.mk (i ≫ j) ⟶ Over.mk j))
      ((sharpMappingSource X).map (Over.homMk k h.w.symm : Over.mk (i ≫ j) ⟶ Over.mk b))
      ((sharpMappingSource X).map (Over.homMk j (Category.comp_id _) : Over.mk j ⟶ Over.mk (𝟙 S)))
      ((sharpMappingSource X).map (Over.homMk b (Category.comp_id _) : Over.mk b ⟶ Over.mk (𝟙 S))) := by
  let f : Over.mk (i ≫ j) ⟶ Over.mk j := Over.homMk i rfl
  let f' : Over.mk (i ≫ j) ⟶ Over.mk b := Over.homMk k h.w.symm
  let l : Over.mk j ⟶ Over.mk (𝟙 S) := Over.homMk j (Category.comp_id _)
  let r : Over.mk b ⟶ Over.mk (𝟙 S) := Over.homMk b (Category.comp_id _)
  have hOver : IsPushout f f' l r :=
    IsPushout.of_map (Over.forget S) (Over.OverMorphism.ext h.w) h
  let : PreservesColimitsOfShape WalkingSpan (sharpMappingSource X) :=
    sharpMappingSource_preservesColimitsOfShape X
  exact hOver.map (sharpMappingSource X)

/-- The sharp Hom out of the marked source shapes of a pushout of bases is a
pullback, on the original parameterized precomposition maps. -/
theorem isPullback_sharpMapOverSourceGluing {A B T S : SSet.{u}} (X Y : MarkedSSetOver S)
    {i : A ⟶ T} {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S} (h : IsPushout i k j b) :
    IsPullback
      (sharpMapOverPrecomp ((sharpMappingSource X).map
        (Over.homMk j (Category.comp_id _) : Over.mk j ⟶ Over.mk (𝟙 S))) Y)
      (sharpMapOverPrecomp ((sharpMappingSource X).map
        (Over.homMk b (Category.comp_id _) : Over.mk b ⟶ Over.mk (𝟙 S))) Y)
      (sharpMapOverPrecomp ((sharpMappingSource X).map
        (Over.homMk i rfl : Over.mk (i ≫ j) ⟶ Over.mk j)) Y)
      (sharpMapOverPrecomp ((sharpMappingSource X).map
        (Over.homMk k h.w.symm : Over.mk (i ≫ j) ⟶ Over.mk b)) Y) :=
  isPullback_sharpMapOverPrecomp_of_isPushout (isPushout_sharpMappingSource X h) Y

/-- The pullback used for the gluing maps, with the smaller base written first. -/
@[expose] def sharpMappingPullback {S T : SSet.{u}} (X : MarkedSSetOver S) (g : T ⟶ S) :
    MarkedSSetOver T :=
  Over.mk (pullback.fst (sharp.map g) X.hom)

/-- The projection from the gluing pullback to the original marked total space. -/
@[expose] def sharpMappingPullbackToOriginal {S T : SSet.{u}} (X : MarkedSSetOver S) (g : T ⟶ S) :
    (sharpMappingPullback X g).left ⟶ X.left :=
  pullback.snd (sharp.map g) X.hom

private theorem sharpMappingPullback_isPullback {S T : SSet.{u}} (X : MarkedSSetOver S) (g : T ⟶ S) :
    IsPullback (sharpMappingPullbackToOriginal X g) (sharpMappingPullback X g).hom X.hom (sharp.map g) :=
  (IsPullback.of_hasPullback (sharp.map g) X.hom).flip

private def sharpMappingSourceIso {S T : SSet.{u}} (X : MarkedSSetOver S) (g : T ⟶ S) :
    (sharpMappingSource X).obj (Over.mk g) ≅
      (Over.map (sharp.map g)).obj (sharpMappingPullback X g) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ pullback.fst (sharp.map g) X.hom ≫ sharp.map g =
      pullback.snd (sharp.map g) X.hom ≫ X.hom
    exact (Category.id_comp _).trans pullback.condition)

private def sharpMappingPullbackTo {A T S : SSet.{u}} (X : MarkedSSetOver S)
    (g : T ⟶ S) (i : A ⟶ T) {a : A ⟶ S} (h : i ≫ g = a) :
    (sharpMappingPullback X a).left ⟶ (sharpMappingPullback X g).left :=
  pullback.lift ((sharpMappingPullback X a).hom ≫ sharp.map i)
    (sharpMappingPullbackToOriginal X a) (by
      rw [Category.assoc, ← sharp.map_comp, h, (sharpMappingPullback_isPullback X a).w])

private theorem sharpMappingPullbackTo_isPullback {A T S : SSet.{u}} (X : MarkedSSetOver S)
    (g : T ⟶ S) (i : A ⟶ T) {a : A ⟶ S} (h : i ≫ g = a) :
    IsPullback (sharpMappingPullbackTo X g i h) (sharpMappingPullback X a).hom
      (sharpMappingPullback X g).hom (sharp.map i) := by
  let B := sharpMappingPullback_isPullback X a
  let C := sharpMappingPullback_isPullback X g
  apply IsPullback.of_right (h₁₂ := sharpMappingPullbackToOriginal X g)
      (v₁₃ := X.hom) (h₂₂ := sharp.map g) _ _ C
  · rw [← sharp.map_comp, h]
    change IsPullback (pullback.lift _ _ _ ≫ pullback.snd (sharp.map g) X.hom)
      _ _ _
    rw [pullback.lift_snd]
    exact B
  · exact pullback.lift_fst _ _ _

/-- Base restriction on the marked sharp Hom, using the pullbacks of the
source shapes. -/
def sharpMapOverBaseRestriction {S T : SSet.{u}} (X Y : MarkedSSetOver S) (g : T ⟶ S) :
    (sharpMapOver X Y : SSet.{u}) ⟶
      (sharpMapOver (sharpMappingPullback X g) (sharpMappingPullback Y g) : SSet.{u}) :=
  sharpMapOverRestriction (sharpMappingPullback_isPullback X g) (sharpMappingPullback_isPullback Y g)

/-- The iterated restriction uses the actual overlap, with its map to the
original base fixed by the gluing square. -/
def sharpMapOverBaseRestrictionTo {A T S : SSet.{u}} (X Y : MarkedSSetOver S)
    (g : T ⟶ S) (i : A ⟶ T) {a : A ⟶ S} (h : i ≫ g = a) :
    (sharpMapOver (sharpMappingPullback X g) (sharpMappingPullback Y g) : SSet.{u}) ⟶
      (sharpMapOver (sharpMappingPullback X a) (sharpMappingPullback Y a) : SSet.{u}) :=
  sharpMapOverRestriction (sharpMappingPullbackTo_isPullback X g i h)
    (sharpMappingPullbackTo_isPullback Y g i h)


private theorem sharpMapOverPrecomp_id_aux {S : SSet.{u}} (X Y : MarkedSSetOver S) :
    sharpMapOverPrecomp (𝟙 X) Y = 𝟙 _ := by
  let H : SSet.{u} := sharpMapOver X Y
  have h := sharpMapOverEquiv_precomp (𝟙 X) Y (𝟙 H)
  rw [Category.id_comp, Over.id_left, whiskerLeft_id, Category.id_comp] at h
  exact (sharpMapOverEquiv H X Y).injective (Subtype.ext h)

private def sharpMapOverPrecompIso {S : SSet.{u}} {X X' : MarkedSSetOver S}
    (e : X ≅ X') (Y : MarkedSSetOver S) :
    (sharpMapOver X' Y : SSet.{u}) ≅ (sharpMapOver X Y : SSet.{u}) where
  hom := sharpMapOverPrecomp e.hom Y
  inv := sharpMapOverPrecomp e.inv Y
  hom_inv_id := by rw [← sharpMapOverPrecomp_comp_aux, e.inv_hom_id, sharpMapOverPrecomp_id_aux]
  inv_hom_id := by rw [← sharpMapOverPrecomp_comp_aux, e.hom_inv_id, sharpMapOverPrecomp_id_aux]

private def sharpMappingSourceTopIso {S : SSet.{u}} (X : MarkedSSetOver S) :
    (sharpMappingSource X).obj (Over.mk (𝟙 S)) ≅ X := by
  let g := sharp.map (𝟙 S)
  have : IsIso g := by
    change IsIso (sharp.map (𝟙 S))
    have h : sharp.map (𝟙 S) = 𝟙 (sharp.obj S) := sharp.map_id S
    rw [h]
    infer_instance
  let a := pullback.snd g X.hom
  have : IsIso a := (IsPullback.of_hasPullback g X.hom).isIso_snd_of_isIso
  exact Over.isoMk (asIso a) rfl

/-- The sharp Hom out of the source shape is the literal sharp Hom on the
smaller base, by the marked slice adjunction. -/
def sharpMapOverSourceIso {S T : SSet.{u}} (X Y : MarkedSSetOver S) (g : T ⟶ S) :
    (sharpMapOver ((sharpMappingSource X).obj (Over.mk g)) Y : SSet.{u}) ≅
      (sharpMapOver (sharpMappingPullback X g) (sharpMappingPullback Y g) : SSet.{u}) :=
  sharpMapOverPrecompIso (sharpMappingSourceIso X g).symm Y ≪≫
    sharpMapOverPullbackIso (sharpMappingPullback X g) (sharpMappingPullback_isPullback Y g)

private theorem sharpMapOverSourceIso_family {S T : SSet.{u}} (X Y : MarkedSSetOver S)
    (g : T ⟶ S) {K : SSet.{u}}
    (f : K ⟶ (sharpMapOver ((sharpMappingSource X).obj (Over.mk g)) Y : SSet.{u})) :
    (sharpMapOverEquiv K (sharpMappingPullback X g) (sharpMappingPullback Y g)
      (f ≫ (sharpMapOverSourceIso X Y g).hom)).1 ≫ sharpMappingPullbackToOriginal Y g =
      (sharpMapOverEquiv K ((sharpMappingSource X).obj (Over.mk g)) Y f).1 := by
  change (sharpMapOverEquiv K _ _ (f ≫
    sharpMapOverPrecomp (sharpMappingSourceIso X g).inv Y ≫
      (sharpMapOverPullbackIso (sharpMappingPullback X g) (sharpMappingPullback_isPullback Y g)).hom)).1 ≫
        sharpMappingPullbackToOriginal Y g = _
  rw [← Category.assoc, comp_sharpMapOverPullbackIso_hom, sharpMapOverPullbackEquiv_fst,
    sharpMapOverEquiv_precomp]
  change sharp.obj K ◁ (𝟙 _) ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp]


private theorem sharpMappingSource_map_left {A T S : SSet.{u}} (X : MarkedSSetOver S)
    (g : T ⟶ S) (i : A ⟶ T) {a : A ⟶ S} (h : i ≫ g = a) :
    ((sharpMappingSource X).map (Over.homMk i h : Over.mk a ⟶ Over.mk g)).left =
      sharpMappingPullbackTo X g i h := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

private theorem sharpMappingSource_map_top {T S : SSet.{u}} (X : MarkedSSetOver S)
    (g : T ⟶ S) :
    ((sharpMappingSource X).map
      (Over.homMk g (Category.comp_id _) : Over.mk g ⟶ Over.mk (𝟙 S))).left ≫
        (sharpMappingSourceTopIso X).hom.left = sharpMappingPullbackToOriginal X g :=
  pullback.lift_snd _ _ _

private theorem sharpMapOverSourceIso_top {S T : SSet.{u}} (X Y : MarkedSSetOver S) (g : T ⟶ S) :
    sharpMapOverPrecomp ((sharpMappingSource X).map
      (Over.homMk g (Category.comp_id _) : Over.mk g ⟶ Over.mk (𝟙 S))) Y ≫
        (sharpMapOverSourceIso X Y g).hom =
    (sharpMapOverPrecompIso (sharpMappingSourceTopIso X).symm Y).hom ≫
      sharpMapOverBaseRestriction X Y g := by
  let K : SSet.{u} := sharpMapOver ((sharpMappingSource X).obj (Over.mk (𝟙 S))) Y
  apply (sharpMapOverEquiv K (sharpMappingPullback X g) (sharpMappingPullback Y g)).injective
  apply Subtype.ext
  apply (sharpMappingPullback_isPullback Y g).hom_ext
  · rw [sharpMapOverSourceIso_family, sharpMapOverBaseRestriction, sharpMapOverRestriction_fst]
    rw [← Category.id_comp (sharpMapOverPrecomp _ Y), sharpMapOverEquiv_precomp,
      show (sharpMapOverPrecompIso (sharpMappingSourceTopIso X).symm Y).hom =
        sharpMapOverPrecomp (sharpMappingSourceTopIso X).inv Y from rfl,
      ← Category.id_comp (sharpMapOverPrecomp (sharpMappingSourceTopIso X).inv Y),
      sharpMapOverEquiv_precomp, ← Category.assoc, ← whiskerLeft_comp]
    congr 2
    rw [← sharpMappingSource_map_top, Category.assoc, Over.hom_left_inv_left, Category.comp_id]
  · exact (sharpMapOverEquiv K _ _ _).2.trans (sharpMapOverEquiv K _ _ _).2.symm

private theorem sharpMapOverSourceIso_to {A T S : SSet.{u}} (X Y : MarkedSSetOver S)
    (g : T ⟶ S) (i : A ⟶ T) {a : A ⟶ S} (h : i ≫ g = a) :
    sharpMapOverPrecomp ((sharpMappingSource X).map
      (Over.homMk i h : Over.mk a ⟶ Over.mk g)) Y ≫
        (sharpMapOverSourceIso X Y a).hom =
    (sharpMapOverSourceIso X Y g).hom ≫ sharpMapOverBaseRestrictionTo X Y g i h := by
  let K : SSet.{u} := sharpMapOver ((sharpMappingSource X).obj (Over.mk g)) Y
  apply (sharpMapOverEquiv K (sharpMappingPullback X a) (sharpMappingPullback Y a)).injective
  apply Subtype.ext
  apply (sharpMappingPullback_isPullback Y a).hom_ext
  · rw [sharpMapOverSourceIso_family]
    have ht : sharpMappingPullbackTo Y g i h ≫ sharpMappingPullbackToOriginal Y g =
        sharpMappingPullbackToOriginal Y a := pullback.lift_snd _ _ _
    have hfamily := sharpMapOverSourceIso_family X Y g (𝟙 K)
    rw [Category.id_comp] at hfamily
    rw [← ht, ← Category.assoc _
      (sharpMappingPullbackTo Y g i h) (sharpMappingPullbackToOriginal Y g),
      sharpMapOverBaseRestrictionTo, sharpMapOverRestriction_fst, Category.assoc,
      hfamily, ← Category.id_comp (sharpMapOverPrecomp _ Y),
      sharpMapOverEquiv_precomp, sharpMappingSource_map_left]
  · exact (sharpMapOverEquiv K _ _ _).2.trans (sharpMapOverEquiv K _ _ _).2.symm

/-- On the literal sharp restriction arrows the marked slice Hom takes a
pushout of bases to a pullback. -/
theorem isPullback_sharpMapOverBaseRestriction {A B T S : SSet.{u}} (X Y : MarkedSSetOver S)
    {i : A ⟶ T} {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S} (h : IsPushout i k j b) :
    IsPullback (sharpMapOverBaseRestriction X Y j) (sharpMapOverBaseRestriction X Y b)
      (sharpMapOverBaseRestrictionTo X Y j i rfl)
      (sharpMapOverBaseRestrictionTo X Y b k h.w.symm) :=
  (isPullback_sharpMapOverSourceGluing X Y h).of_iso
    (sharpMapOverPrecompIso (sharpMappingSourceTopIso X).symm Y)
    (sharpMapOverSourceIso X Y j) (sharpMapOverSourceIso X Y b)
    (sharpMapOverSourceIso X Y (i ≫ j))
    (sharpMapOverSourceIso_top X Y j) (sharpMapOverSourceIso_top X Y b)
    (sharpMapOverSourceIso_to X Y j i rfl) (sharpMapOverSourceIso_to X Y b k h.w.symm)


end

end HigherToposTheory.MarkedSSet
