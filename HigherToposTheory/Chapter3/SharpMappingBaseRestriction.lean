module

public import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
public import HigherToposTheory.Chapter3.SharpMappingFibration
import HigherToposTheory.Chapter3.MarkedMappingBaseChange
import HigherToposTheory.Chapter3.MarkedMappingFunctoriality

/-!
# Restriction of sharp Cartesian mapping spaces

[HTT Lemma 3.2.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=211)
(April 9, 2017, printed p. 193).

A family on the pulled-back source over the old base corresponds by the slice pullback
adjunction to a family into the pulled-back target over the new base. Under this
identification, restriction is precomposition with the naturally marked source projection.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory
open HomotopicalAlgebra
open scoped MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

variable {S T : SSet.{u}} {g : T ⟶ S}
  {X Y : MarkedSSetOver S} {A B : MarkedSSetOver T}
  {a : A.left ⟶ X.left} {b : B.left ⟶ Y.left}

private noncomputable def slicePullbackIso (h : IsPullback b B.hom Y.hom (sharp.map g)) :
    B ≅ (Over.pullback (sharp.map g)).obj Y :=
  Over.isoMk h.isoPullback h.isoPullback_hom_snd

private def sliceHomEquiv (U V : Over (sharp.obj T)) :
    {f : U.left ⟶ V.left // f ≫ V.hom = U.hom} ≃ (U ⟶ V) where
  toFun f := Over.homMk f.1 f.2
  invFun f := ⟨f.left, Over.w f⟩
  left_inv _ := rfl
  right_inv _ := Over.OverMorphism.ext rfl

private theorem sliceAdjoint_fst {P : MarkedSSetOver T} (f : (Over.map (sharp.map g)).obj P ⟶ Y) :
    (((Over.mapPullbackAdj (sharp.map g)).homEquiv P Y) f).left ≫
      pullback.fst Y.hom (sharp.map g) = f.left := by
  let adj := Over.mapPullbackAdj (sharp.map g)
  have hf := congrArg Over.Hom.left ((adj.homEquiv P Y).symm_apply_apply f)
  rwa [Adjunction.homEquiv_counit, Over.comp_left] at hf

private theorem sharpHomEquivMarkedCore_symm_comp {K L : SSet.{u}} (k : K ⟶ L)
    {M : MarkedSSet.{u}} (f : L ⟶ (markedCore M : SSet.{u})) :
    (sharpHomEquivMarkedCore K M).symm (k ≫ f) =
      sharp.map k ≫ (sharpHomEquivMarkedCore L M).symm f :=
  hom_ext (Category.assoc _ _ _)

private theorem sharpMapOverEquiv_apply_coe {K : SSet.{u}} {U V : MarkedSSetOver S}
    (f : K ⟶ (sharpMapOver U V : SSet.{u})) :
    (sharpMapOverEquiv K U V f).1 = (β_ U.left (sharp.obj K)).inv ≫
      (markedMapOverEquiv U V _ ((sharpHomEquivMarkedCore K _).symm f)).1 := by
  change _ ≫ _ ≫ 𝟙 V.left = _
  rw [Category.comp_id]

private theorem sharpMapOverEquiv_comp {K L : SSet.{u}} (k : K ⟶ L)
    {U V : MarkedSSetOver S} (f : L ⟶ (sharpMapOver U V : SSet.{u})) :
    (sharpMapOverEquiv K U V (k ≫ f)).1 =
      sharp.map k ▷ U.left ≫ (sharpMapOverEquiv L U V f).1 := by
  rw [sharpMapOverEquiv_apply_coe (k ≫ f), sharpMapOverEquiv_apply_coe f,
    sharpHomEquivMarkedCore_symm_comp,
    markedMapOverEquiv_comp, ← BraidedCategory.braiding_inv_naturality_left_assoc]

private theorem sharpHomEquivMarkedCore_symm_comp_map {K : SSet.{u}}
    {M N : MarkedSSet.{u}} (f : K ⟶ (markedCore M : SSet.{u})) (m : M ⟶ N) :
    (sharpHomEquivMarkedCore K N).symm (f ≫ markedCoreMap m) =
      (sharpHomEquivMarkedCore K M).symm f ≫ m := by
  apply hom_ext
  change (f ≫ markedCoreMap m) ≫ (markedCore N).ι = (f ≫ (markedCore M).ι) ≫ m.hom
  rw [Category.assoc, markedCoreMap_ι, ← Category.assoc]

/-- On each simplicial parameter, the comparison is the slice pullback adjunction
applied to the family with structure map given by the source projection. -/
noncomputable def sharpMapOverPullbackEquiv (K : SSet.{u}) (A : MarkedSSetOver T)
    (h : IsPullback b B.hom Y.hom (sharp.map g)) :
    (K ⟶ (sharpMapOver ((Over.map (sharp.map g)).obj A) Y : SSet.{u})) ≃
      (K ⟶ (sharpMapOver A B : SSet.{u})) := by
  let P : MarkedSSetOver T := Over.mk (snd (sharp.obj K) A.left ≫ A.hom)
  let F := Over.map (sharp.map g)
  let shape := (Equiv.refl (sharp.obj K ⊗ A.left ⟶ Y.left)).subtypeEquiv
    (p := fun f ↦ f ≫ Y.hom = snd (sharp.obj K) A.left ≫ (F.obj A).hom)
    (q := fun f ↦ f ≫ Y.hom = (F.obj P).hom)
    (fun _ ↦ by
      rw [Over.map_obj_hom, Over.map_obj_hom]
      change (_ = _ ≫ _ ≫ _) ↔ (_ = (_ ≫ _) ≫ _)
      rw [Category.assoc]
      rfl)
  exact (sharpMapOverEquiv K (F.obj A) Y).trans
    (shape.trans ((sliceHomEquiv (F.obj P) Y).trans
      (((Over.mapPullbackAdj (sharp.map g)).homEquiv P Y).trans
        (((Iso.refl P).homCongr (slicePullbackIso h).symm).trans
          ((sliceHomEquiv P B).symm.trans (sharpMapOverEquiv K A B).symm)))))

/-- The comparison over the smaller base projects to the original family. -/
theorem sharpMapOverPullbackEquiv_fst {K : SSet.{u}} (A : MarkedSSetOver T)
    (h : IsPullback b B.hom Y.hom (sharp.map g))
    (f : K ⟶ (sharpMapOver ((Over.map (sharp.map g)).obj A) Y : SSet.{u})) :
    (sharpMapOverEquiv K A B (sharpMapOverPullbackEquiv K A h f)).1 ≫ b =
      (sharpMapOverEquiv K ((Over.map (sharp.map g)).obj A) Y f).1 := by
  simp only [sharpMapOverPullbackEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (_ ≫ h.isoPullback.inv) ≫ b = _
  rw [Category.assoc, h.isoPullback_inv_fst]
  exact sliceAdjoint_fst _

/-- The comparison over the smaller base retains the projection of the source family. -/
theorem sharpMapOverPullbackEquiv_snd {K : SSet.{u}} (A : MarkedSSetOver T)
    (h : IsPullback b B.hom Y.hom (sharp.map g))
    (f : K ⟶ (sharpMapOver ((Over.map (sharp.map g)).obj A) Y : SSet.{u})) :
    (sharpMapOverEquiv K A B (sharpMapOverPullbackEquiv K A h f)).1 ≫ B.hom =
      snd (sharp.obj K) A.left ≫ A.hom :=
  (sharpMapOverEquiv K A B _).2

/-- The slice comparison commutes with changes of the simplicial parameter. -/
theorem sharpMapOverPullbackEquiv_comp {K L : SSet.{u}} (k : K ⟶ L) (A : MarkedSSetOver T)
    (h : IsPullback b B.hom Y.hom (sharp.map g))
    (f : L ⟶ (sharpMapOver ((Over.map (sharp.map g)).obj A) Y : SSet.{u})) :
    sharpMapOverPullbackEquiv K A h (k ≫ f) = k ≫ sharpMapOverPullbackEquiv L A h f := by
  apply (sharpMapOverEquiv K A B).injective
  apply Subtype.ext
  apply h.hom_ext
  · rw [sharpMapOverPullbackEquiv_fst, sharpMapOverEquiv_comp k
      (sharpMapOverPullbackEquiv L A h f), Category.assoc, sharpMapOverPullbackEquiv_fst,
      sharpMapOverEquiv_comp]
    rfl
  · rw [sharpMapOverPullbackEquiv_snd, sharpMapOverEquiv_comp, Category.assoc,
      sharpMapOverPullbackEquiv_snd, whiskerRight_snd_assoc]

/-- The mapping space into the chosen marked pullback over the smaller base agrees
with the mapping space out of the same source over the original base. -/
noncomputable def sharpMapOverPullbackIso (A : MarkedSSetOver T)
    (h : IsPullback b B.hom Y.hom (sharp.map g)) :
    (sharpMapOver ((Over.map (sharp.map g)).obj A) Y : SSet.{u}) ≅
      (sharpMapOver A B : SSet.{u}) where
  hom := sharpMapOverPullbackEquiv _ A h (𝟙 _)
  inv := (sharpMapOverPullbackEquiv _ A h).symm (𝟙 _)
  hom_inv_id := by
    apply (sharpMapOverPullbackEquiv _ A h).injective
    rw [sharpMapOverPullbackEquiv_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← sharpMapOverPullbackEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- The comparison isomorphism represents the slice adjunction on every probe. -/
theorem comp_sharpMapOverPullbackIso_hom {K : SSet.{u}} (A : MarkedSSetOver T)
    (h : IsPullback b B.hom Y.hom (sharp.map g))
    (f : K ⟶ (sharpMapOver ((Over.map (sharp.map g)).obj A) Y : SSet.{u})) :
    f ≫ (sharpMapOverPullbackIso A h).hom = sharpMapOverPullbackEquiv K A h f := by
  change f ≫ sharpMapOverPullbackEquiv _ A h (𝟙 _) = _
  rw [← sharpMapOverPullbackEquiv_comp, Category.comp_id]

private noncomputable def markedRestriction (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g)) :
    markedMapOver X Y ⟶ markedMapOver A B :=
  markedMapOverBaseChange g X Y ≫
    markedMapOverPrecomp (slicePullbackIso ha).hom ((Over.pullback (sharp.map g)).obj Y) ≫
    markedMapOverPostcomp A (slicePullbackIso hb).inv

private theorem markedRestriction_fst (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    {Z : MarkedSSet.{u}} (f : Z ⟶ markedMapOver X Y) :
    (markedMapOverEquiv A B Z (f ≫ markedRestriction ha hb)).1 ≫ b =
      a ▷ Z ≫ (markedMapOverEquiv X Y Z f).1 := by
  rw [markedRestriction, ← Category.assoc, ← Category.assoc, markedMapOverEquiv_comp_postcomp,
    markedMapOverEquiv_comp_precomp, Category.assoc, Category.assoc]
  change (ha.isoPullback.hom ▷ Z) ≫ (_ ≫ hb.isoPullback.inv ≫ b) = _
  rw [hb.isoPullback_inv_fst, markedMapOverEquiv_comp_baseChange, ← Category.assoc,
    ← comp_whiskerRight, ha.isoPullback_hom_fst]

/-- Restrict a sharp family along the two specified marked pullback squares. -/
noncomputable def sharpMapOverRestriction (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g)) :
    (sharpMapOver X Y : SSet.{u}) ⟶ (sharpMapOver A B : SSet.{u}) :=
  markedCoreMap (markedRestriction ha hb)

/-- After projection to the original total space, restriction precomposes the
family with the source projection tensored with the unchanged parameter. -/
theorem sharpMapOverRestriction_fst (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    {K : SSet.{u}} (f : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sharpMapOverEquiv K A B (f ≫ sharpMapOverRestriction ha hb)).1 ≫ b =
      sharp.obj K ◁ a ≫ (sharpMapOverEquiv K X Y f).1 := by
  rw [sharpMapOverEquiv_apply_coe (f ≫ sharpMapOverRestriction ha hb),
    sharpMapOverEquiv_apply_coe f, sharpMapOverRestriction,
    sharpHomEquivMarkedCore_symm_comp_map, Category.assoc, markedRestriction_fst,
    ← BraidedCategory.braiding_inv_naturality_right_assoc]

/-- After projection to the smaller base, restriction is the source projection
of the family. Together with the total-space projection this characterizes restriction. -/
theorem sharpMapOverRestriction_snd (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    {K : SSet.{u}} (f : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sharpMapOverEquiv K A B (f ≫ sharpMapOverRestriction ha hb)).1 ≫ B.hom =
      snd (sharp.obj K) A.left ≫ A.hom :=
  (sharpMapOverEquiv K A B _).2

private theorem sharpMapOverEquiv_precomp {U V : MarkedSSetOver S} (i : U ⟶ V)
    (Y : MarkedSSetOver S) {K : SSet.{u}} (f : K ⟶ (sharpMapOver V Y : SSet.{u})) :
    (sharpMapOverEquiv K U Y (f ≫ sharpMapOverPrecomp i Y)).1 =
      sharp.obj K ◁ i.left ≫ (sharpMapOverEquiv K V Y f).1 := by
  rw [sharpMapOverEquiv_apply_coe (f ≫ sharpMapOverPrecomp i Y), sharpMapOverEquiv_apply_coe f,
    sharpMapOverPrecomp_eq_markedCoreMap,
    sharpHomEquivMarkedCore_symm_comp_map, markedMapOverEquiv_comp_precomp,
    ← BraidedCategory.braiding_inv_naturality_right_assoc]

/-- On every simplicial parameter, literal restriction agrees with precomposition
followed by the adjunction comparison. -/
theorem sharpMapOverRestriction_comp {K : SSet.{u}}
    (ha : IsPullback a A.hom X.hom (sharp.map g)) (hb : IsPullback b B.hom Y.hom (sharp.map g))
    (f : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    f ≫ sharpMapOverRestriction ha hb =
      sharpMapOverPullbackEquiv K A hb
        (f ≫ sharpMapOverPrecomp (Over.homMk a ha.w) Y) := by
  apply (sharpMapOverEquiv K A B).injective
  apply Subtype.ext
  apply hb.hom_ext
  · rw [sharpMapOverRestriction_fst, sharpMapOverPullbackEquiv_fst, sharpMapOverEquiv_precomp]
    rfl
  · rw [sharpMapOverRestriction_snd, sharpMapOverPullbackEquiv_snd]

/-- The literal restriction factors through the sharp precomposition map. -/
theorem sharpMapOverRestriction_eq (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g)) :
    sharpMapOverRestriction ha hb =
      sharpMapOverPrecomp (Over.homMk a ha.w) Y ≫ (sharpMapOverPullbackIso A hb).hom := by
  rw [comp_sharpMapOverPullbackIso_hom]
  simpa only [Category.id_comp] using sharpMapOverRestriction_comp ha hb (𝟙 _)

variable {E E' D D' : SSet.{u}} {p : E ⟶ S} {q : D ⟶ S}
  {p' : E' ⟶ T} {q' : D' ⟶ T} {i : E' ⟶ E} {j : D' ⟶ D}

local notation "N[" p ", " hp "]" => Over.mk (naturalHom p hp)

/-- Sharp restriction for Cartesian fibrations, with both specified simplicial pullbacks
equipped with their natural markings. -/
@[expose] noncomputable def sharpMapOverNaturalRestriction
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hX : IsPullback i p' p g) (hY : IsPullback j q' q g) :
    (sharpMapOver N[p, hp] N[q, hq] : SSet.{u}) ⟶
      (sharpMapOver N[p', isCartesianFibration_of_isPullback hX hp]
        N[q', isCartesianFibration_of_isPullback hY hq] : SSet.{u}) :=
  sharpMapOverRestriction (X := N[p, hp]) (Y := N[q, hq])
    (A := N[p', isCartesianFibration_of_isPullback hX hp])
    (B := N[q', isCartesianFibration_of_isPullback hY hq])
    (isPullback_naturalHom_of_isPullback hX hp) (isPullback_naturalHom_of_isPullback hY hq)

/-- HTT Lemma 3.2.4.2. For Cartesian fibrations over any simplicial base, restriction
to the naturally marked pullbacks along a monomorphism is a Kan fibration. -/
theorem fibration_sharpMapOverRestriction [Mono g]
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hX : IsPullback i p' p g) (hY : IsPullback j q' q g) :
    Fibration (sharpMapOverNaturalRestriction hp hq hX hY) := by
  rw [sharpMapOverNaturalRestriction, sharpMapOverRestriction_eq]
  have hi : Mono i := hX.mono_fst_of_mono
  let I : (Over.map (sharp.map g)).obj N[p', isCartesianFibration_of_isPullback hX hp] ⟶
      N[p, hp] :=
    Over.homMk (naturalBaseChangeMap hX hp) (isPullback_naturalHom_of_isPullback hX hp).w
  have hf := fibration_sharpMapOverPrecomp_natural
    I ((cofibrations_iff I.left).2 hi) hq
  exact (fibration_iff _).2 ((fibrations SSet.{u}).comp_mem _ _ hf.mem
    ((fibrations SSet.{u}).of_isIso _))

end HigherToposTheory.MarkedSSet
