module

public import HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection
import LeanFormalizations.Quasicategories.CocartesianComposition
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-!
# CoCartesian transport in parametrized overcategories

[HTT Lemma 5.2.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=373),
printed pp. 355–356. The constructions use the fat join in the slice and its
actual free-vertex map. Reversing both inputs and the join interval identifies
its opposite with the relative fat undercategory used in Proposition 4.2.2.4.

Evaluation at the source is a trivial Kan fibration on coCartesian sections.
This lets us compare the family supplied by the parameter with the family
obtained by restricting the original transport cylinder. For the product
correspondence, the two restrictions are evaluations of a single relative
cylinder obtained by restricting along the diagonal of the two intervals.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CocartesianParametrizedOvercategories

noncomputable section

private abbrev I : SSet.{u} := Δ[1]

open AssociatedRelativeOvercategory (projection endpointDiagram endpointDiagram_fst endpointIso)
open LeanFormalizations.Quasicategories (leftAnodyneExtensions
  leftAnodyneExtensions_initialCylinderEndpoint)

abbrev face (Z : SSet.{u}) (i : Fin 2) : Z ⟶ Z ⊗ Δ[1] :=
  lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The restriction of a cone over the supplied homotopy to its indicated diagram. -/
def productRestriction {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) (i : Fin 2) :
    fatOvercategory g ⟶ fatOvercategory (face K i ≫ g) :=
  fatOvercategoryChange g (face K i) (𝟙 D) (by rw [Category.comp_id])

@[simp]
theorem productRestriction_cone {K D T : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) (i : Fin 2)
    (x : T ⟶ fatOvercategory g) :
    (fatOvercategoryHomEquiv _ T (x ≫ productRestriction g i)).val =
      fatJoin.map (𝟙 T) (face K i) ≫ (fatOvercategoryHomEquiv g T x).val := by
  rw [productRestriction, fatOvercategoryHomEquiv_change, Category.comp_id]

/-- The source restriction in the product case is a trivial Kan fibration. -/
theorem productRestriction_zero_rlp {K D : SSet.{u}} [D.Quasicategory]
    (g : K ⊗ Δ[1] ⟶ D) :
    (monomorphisms SSet.{u}).rlp (productRestriction g 0) := by
  intro A B j hj
  let : Mono j := hj
  let k := face K 0
  let : Mono k := mono_of_mono_fac (lift_fst (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
  have hk : leftAnodyneExtensions k := leftAnodyneExtensions_initialCylinderEndpoint K
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' := (fatOvercategoryHomEquiv g A a).val
  let b' := (fatOvercategoryHomEquiv (k ≫ g) B b).val
  have hw : fatJoin.map j (𝟙 K) ≫ b' = fatJoin.map (𝟙 A) k ≫ a' := by
    have h := congrArg (fun f ↦ (fatOvercategoryHomEquiv (k ≫ g) A f).val) sq.w
    rw [productRestriction_cone, fatOvercategoryHomEquiv_naturality] at h
    exact h.symm
  let top := pushout.desc b' a' hw
  let bot := terminal.from (fatJoin B (K ⊗ I))
  have hsq : CommSq top (fatJoinPushoutMap j k) (terminal.from D) bot :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hcat := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
    _ (categoricalAnodyneExtensions_fatJoinPushoutMap j k hk)
  obtain ⟨l⟩ := (hcat.sq_hasLift hsq).exists_lift
  have hl : fatJoin.map (𝟙 B) k ≫ l.l = b' := by
    simpa only [fatJoinPushoutMap, pushout.inl_desc_assoc, top, pushout.inl_desc] using
      congrArg (pushout.inl _ _ ≫ ·) l.fac_left
  have hr : fatJoin.map j (𝟙 (K ⊗ I)) ≫ l.l = a' := by
    simpa only [fatJoinPushoutMap, pushout.inr_desc_assoc, top, pushout.inr_desc] using
      congrArg (pushout.inr _ _ ≫ ·) l.fac_left
  have hfixed : fatJoinInr B (K ⊗ I) ≫ l.l = g := by
    rw [← Category.id_comp (fatJoinInr B (K ⊗ I)), ← fatJoin.inr_map, Category.assoc, hr]
    exact (fatOvercategoryHomEquiv g A a).property
  let f := (fatOvercategoryHomEquiv g B).symm ⟨l.l, hfixed⟩
  have hf : (fatOvercategoryHomEquiv g B f).val = l.l := by
    simp only [f, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨f, ?_, ?_⟩
  · apply (fatOvercategoryHomEquiv g A).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, hf]
    exact hr
  · apply (fatOvercategoryHomEquiv (k ≫ g) B).injective
    apply Subtype.ext
    rw [productRestriction_cone, hf]
    exact hl

/-! ### Opposites of the relative joins and slices -/

open RelativeFatJoin

private abbrev opSlice (S : SSet.{u}) : Over S ≌ Over S.op :=
  Over.postEquiv S SSet.opEquivalence

private abbrev opOver {S : SSet.{u}} (X : Over S) : Over S.op :=
  (opSlice S).functor.obj X

private abbrev opOverMap {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) : opOver X ⟶ opOver Y :=
  (opSlice S).functor.map f

set_option backward.isDefEq.respectTransparency false

private def reversedPairs {S : SSet.{u}} (X Y : Over S) :
    (pairs X Y).op ≅ pairs (opOver Y) (opOver X) :=
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  ((IsPullback.of_hasPullback X.hom Y.hom).map opFunctor).flip.isoPullback

@[reassoc (attr := simp)]
private theorem reversedPairs_first {S : SSet.{u}} (X Y : Over S) :
    (reversedPairs X Y).hom ≫ first (opOver Y) (opOver X) = opFunctor.map (second X Y) :=
  by
    let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
    exact IsPullback.isoPullback_hom_fst
      ((IsPullback.of_hasPullback X.hom Y.hom).map opFunctor).flip

@[reassoc (attr := simp)]
private theorem reversedPairs_second {S : SSet.{u}} (X Y : Over S) :
    (reversedPairs X Y).hom ≫ second (opOver Y) (opOver X) = opFunctor.map (first X Y) :=
  by
    let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
    exact IsPullback.isoPullback_hom_snd
      ((IsPullback.of_hasPullback X.hom Y.hom).map opFunctor).flip

private def reversedCylinder {S : SSet.{u}} (X Y : Over S) :
    cylinder (opOver Y) (opOver X) ≅ (cylinder X Y).op :=
  whiskerRightIso (reversedPairs X Y).symm I ≪≫
    IntervalCorrespondence.oppositePrismIso (pairs X Y)

@[reassoc (attr := simp)]
private theorem reversedCylinder_face {S : SSet.{u}} (X Y : Over S) (i : Fin 2) :
    face (pairs (opOver Y) (opOver X)) i ≫ (reversedCylinder X Y).hom =
      (reversedPairs X Y).inv ≫ opFunctor.map (face (pairs X Y) i.rev) := by
  change face _ i ≫ (reversedPairs X Y).inv ▷ I ≫ _ = _
  rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc]
  exact congrArg ((reversedPairs X Y).inv ≫ ·)
    (IntervalCorrespondence.oppositePrismIso_face (pairs X Y) i)

@[reassoc]
private theorem reversedPairs_inv_first {S : SSet.{u}} (X Y : Over S) :
    (reversedPairs X Y).inv ≫ opFunctor.map (first X Y) = second (opOver Y) (opOver X) := by
  rw [← reversedPairs_second, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem reversedPairs_inv_second {S : SSet.{u}} (X Y : Over S) :
    (reversedPairs X Y).inv ≫ opFunctor.map (second X Y) = first (opOver Y) (opOver X) := by
  rw [← reversedPairs_first, Iso.inv_hom_id_assoc]

private def reverseJoin {S : SSet.{u}} (X Y : Over S) :
    carrier (opOver Y) (opOver X) ⟶ (carrier X Y).op :=
  RelativeFatJoin.desc (opFunctor.map (inr X Y)) ((reversedCylinder X Y).hom ≫
    opFunctor.map (middle X Y)) (opFunctor.map (inl X Y))
    (by
      change face _ 0 ≫ _ = _
      rw [reversedCylinder_face_assoc, ← Functor.map_comp]
      change _ ≫ opFunctor.map (SSet.ι₁ ≫ middle X Y) = _
      rw [ι₁_middle,
        Functor.map_comp, reversedPairs_inv_second_assoc])
    (by
      change face _ 1 ≫ _ = _
      rw [reversedCylinder_face_assoc, ← Functor.map_comp]
      change _ ≫ opFunctor.map (SSet.ι₀ ≫ middle X Y) = _
      rw [ι₀_middle,
        Functor.map_comp, reversedPairs_inv_first_assoc])

@[reassoc (attr := simp)]
private theorem inl_reverseJoin {S : SSet.{u}} (X Y : Over S) :
    inl (opOver Y) (opOver X) ≫ reverseJoin X Y = opFunctor.map (inr X Y) := by
  simp only [reverseJoin, inl_desc]

@[reassoc (attr := simp)]
private theorem inr_reverseJoin {S : SSet.{u}} (X Y : Over S) :
    inr (opOver Y) (opOver X) ≫ reverseJoin X Y = opFunctor.map (inl X Y) := by
  simp only [reverseJoin, inr_desc]

@[reassoc (attr := simp)]
private theorem middle_reverseJoin {S : SSet.{u}} (X Y : Over S) :
    middle (opOver Y) (opOver X) ≫ reverseJoin X Y =
      (reversedCylinder X Y).hom ≫ opFunctor.map (middle X Y) := by
  simp only [reverseJoin, middle_desc]

private abbrev opFF : opFunctor.{u}.FullyFaithful :=
  SSet.opEquivalence.fullyFaithfulFunctor

private theorem reverseJoin_bijective_op {S W : SSet.{u}} (X Y : Over S) :
    Function.Bijective (fun f : (carrier X Y).op ⟶ W.op ↦ reverseJoin X Y ≫ f) := by
  constructor
  · intro f g h
    suffices hs : opFF.preimage f = opFF.preimage g by
      simpa only [opFF.map_preimage] using congrArg opFunctor.map hs
    apply RelativeFatJoin.hom_ext
    · apply opFF.map_injective
      simpa only [Functor.map_comp, Functor.FullyFaithful.map_preimage, inr_reverseJoin_assoc] using
        congrArg (inr (opOver Y) (opOver X) ≫ ·) h
    · apply opFF.map_injective
      apply (cancel_epi (reversedCylinder X Y).hom).1
      simpa only [Functor.map_comp, Functor.FullyFaithful.map_preimage, middle_reverseJoin_assoc,
        Category.assoc] using congrArg (middle (opOver Y) (opOver X) ≫ ·) h
    · apply opFF.map_injective
      simpa only [Functor.map_comp, Functor.FullyFaithful.map_preimage, inl_reverseJoin_assoc] using
        congrArg (inl (opOver Y) (opOver X) ≫ ·) h
  · intro f
    let a := opFF.preimage (inr (opOver Y) (opOver X) ≫ f)
    let b := opFF.preimage (inl (opOver Y) (opOver X) ≫ f)
    let c := opFF.preimage ((reversedCylinder X Y).inv ≫ middle (opOver Y) (opOver X) ≫ f)
    have ha : SSet.ι₀ ≫ c = first X Y ≫ a := by
      apply opFF.map_injective
      rw [Functor.map_comp, Functor.map_comp, opFF.map_preimage, opFF.map_preimage]
      have h := reversedCylinder_face X Y 1
      change SSet.ι₁ ≫ (reversedCylinder X Y).hom =
        (reversedPairs X Y).inv ≫ opFunctor.map (SSet.ι₀ : pairs X Y ⟶ _) at h
      have hh := congrArg (fun m ↦ (reversedPairs X Y).hom ≫ m ≫ (reversedCylinder X Y).inv) h
      simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at hh
      rw [← Category.assoc, ← hh]
      simp only [Category.assoc, ι₁_middle_assoc, reversedPairs_second_assoc]
    have hb : SSet.ι₁ ≫ c = second X Y ≫ b := by
      apply opFF.map_injective
      rw [Functor.map_comp, Functor.map_comp, opFF.map_preimage, opFF.map_preimage]
      have h := reversedCylinder_face X Y 0
      change SSet.ι₀ ≫ (reversedCylinder X Y).hom =
        (reversedPairs X Y).inv ≫ opFunctor.map (SSet.ι₁ : pairs X Y ⟶ _) at h
      have hh := congrArg (fun m ↦ (reversedPairs X Y).hom ≫ m ≫ (reversedCylinder X Y).inv) h
      simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at hh
      rw [← Category.assoc, ← hh]
      simp only [Category.assoc, ι₀_middle_assoc, reversedPairs_first_assoc]
    let d := RelativeFatJoin.desc a c b ha hb
    refine ⟨opFunctor.map d, ?_⟩
    apply RelativeFatJoin.hom_ext
    · rw [inl_reverseJoin_assoc, ← Functor.map_comp, inr_desc, opFF.map_preimage]
    · rw [middle_reverseJoin_assoc, ← Functor.map_comp, middle_desc, opFF.map_preimage,
        Iso.hom_inv_id_assoc]
    · rw [inr_reverseJoin_assoc, ← Functor.map_comp, inl_desc, opFF.map_preimage]

private instance reverseJoin_isIso {S : SSet.{u}} (X Y : Over S) : IsIso (reverseJoin X Y) := by
  apply isIso_of_coyoneda_map_bijective
  intro W
  let e := SSet.opFunctorCompOpFunctorIso.app W
  constructor
  · intro a b h
    apply (cancel_mono e.inv).1
    apply (reverseJoin_bijective_op (W := W.op) X Y).1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) h).trans (Category.assoc _ _ _))
  · intro a
    obtain ⟨b, hb⟩ := (reverseJoin_bijective_op (W := W.op) X Y).2 (a ≫ e.inv)
    change reverseJoin X Y ≫ b = _ at hb
    refine ⟨b ≫ e.hom, ?_⟩
    change reverseJoin X Y ≫ b ≫ e.hom = a
    rw [← Category.assoc, hb, Category.assoc, e.inv_hom_id]
    exact Category.comp_id a

private theorem reverseJoin_over {S : SSet.{u}} (X Y : Over S) :
    reverseJoin X Y ≫ opFunctor.map (RelativeFatJoin.projection X Y) =
      RelativeFatJoin.projection (opOver Y) (opOver X) := by
  apply RelativeFatJoin.hom_ext
  · rw [inl_reverseJoin_assoc, ← Functor.map_comp, inr_projection, inl_projection]
    rfl
  · rw [middle_reverseJoin_assoc, ← Functor.map_comp, middle_projection, middle_projection]
    simp only [cylinderProjection, Functor.map_comp]
    change (reversedPairs X Y).inv ▷ I ≫ (IntervalCorrespondence.oppositePrismIso (pairs X Y)).hom ≫
      opFunctor.map (fst (pairs X Y) I) ≫ opFunctor.map (first X Y) ≫ opFunctor.map X.hom = _
    rw [IntervalCorrespondence.oppositePrismIso_hom_fst_assoc, whiskerRight_fst_assoc,
      reversedPairs_inv_first_assoc]
    congr 1
    exact pullback.condition.symm
  · rw [inr_reverseJoin_assoc, ← Functor.map_comp, inl_projection, inr_projection]
    rfl

private def reverseJoinIso {S : SSet.{u}} (X Y : Over S) :
    RelativeFatJoin.obj (opOver Y) (opOver X) ≅ (opSlice S).functor.obj (RelativeFatJoin.obj X Y) :=
  by
    let e := @asIso SSet.{u} _ _ _ (reverseJoin X Y) (reverseJoin_isIso X Y)
    exact Over.isoMk e (reverseJoin_over X Y)

@[simp]
private theorem reverseJoinIso_left {S : SSet.{u}} (X Y : Over S) :
    (reverseJoinIso X Y).hom.left = reverseJoin X Y := rfl

@[simp]
private theorem opSlice_map_left {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    ((opSlice S).functor.map f).left = opFunctor.map f.left := rfl


open ParametrizedFatOvercategory (productOver mapProbe probePairsMap probePairsMap_first
  probePairsMap_second probeCylinderMap)

@[reassoc]
private theorem reversedPairs_probe {S K Z W : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    pairsMapRight (opOver (productOver K S)) (opOver (Over.mk a)) (opOverMap f) ≫
        (reversedPairs (Over.mk b) (productOver K S)).inv =
      (reversedPairs (Over.mk a) (productOver K S)).inv ≫ opFunctor.map (probePairsMap f) := by
  apply (cancel_mono (reversedPairs (Over.mk b) (productOver K S)).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc, pairsMapRight_first, reversedPairs_first, ← Functor.map_comp,
      probePairsMap_second, reversedPairs_inv_second]
  · simp only [Category.assoc, pairsMapRight_second, reversedPairs_second, ← Functor.map_comp,
      probePairsMap_first]
    rw [Functor.map_comp, reversedPairs_inv_first_assoc]
    rfl

@[reassoc]
private theorem reversedCylinder_probe {S K Z W : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    (cylinderMapRight (opOver (productOver K S)) (opOver (Over.mk a)) (opOverMap f)).left ≫
        (reversedCylinder (Over.mk b) (productOver K S)).hom =
      (reversedCylinder (Over.mk a) (productOver K S)).hom ≫
        opFunctor.map (probeCylinderMap f).left := by
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  apply BinaryFan.IsLimit.hom_ext
    (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor (pairs (Over.mk b) (productOver K S)) I)
  · rw [BinaryFan.fst, Category.assoc, Category.assoc]
    change _ ▷ I ≫ (_ ▷ I ≫ (IntervalCorrespondence.oppositePrismIso _).hom) ≫
        opFunctor.map (fst _ IntervalCorrespondence.I) =
      (_ ▷ I ≫ (IntervalCorrespondence.oppositePrismIso _).hom) ≫
        opFunctor.map (probeCylinderMap (K := K) f).left ≫ opFunctor.map (fst _ I)
    simp only [Category.assoc, IntervalCorrespondence.oppositePrismIso_hom_fst, whiskerRight_fst_assoc, whiskerRight_fst,
      probeCylinderMap, Over.homMk_left, ← Functor.map_comp]
    rw [Functor.map_comp, IntervalCorrespondence.oppositePrismIso_hom_fst_assoc,
      whiskerRight_fst_assoc]
    exact congrArg (fst _ I ≫ ·) (reversedPairs_probe (K := K) f)
  · rw [BinaryFan.snd, Category.assoc, Category.assoc]
    change _ ▷ I ≫ (_ ▷ I ≫ (IntervalCorrespondence.oppositePrismIso _).hom) ≫
        opFunctor.map (snd _ IntervalCorrespondence.I) =
      (_ ▷ I ≫ (IntervalCorrespondence.oppositePrismIso _).hom) ≫
        opFunctor.map (probeCylinderMap (K := K) f).left ≫ opFunctor.map (snd _ I)
    simp only [Category.assoc, IntervalCorrespondence.oppositePrismIso_hom_snd, whiskerRight_snd_assoc,
      probeCylinderMap, Over.homMk_left, ← Functor.map_comp]
    rw [whiskerRight_snd, IntervalCorrespondence.oppositePrismIso_hom_snd, whiskerRight_snd_assoc]

private theorem reverseJoin_probe {S K Z W : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    mapRight (opOver (productOver K S)) (opOver (Over.mk a)) (opOverMap f) ≫
        (reverseJoinIso (Over.mk b) (productOver K S)).hom =
      (reverseJoinIso (Over.mk a) (productOver K S)).hom ≫ (opSlice S).functor.map (mapProbe f) := by
  apply Over.OverMorphism.ext
  let X := Over.mk a
  let Z' := Over.mk b
  let Y := productOver K S
  let v := mapRight (opOver Y) (opOver X) (opOverMap f)
  have hl := congrArg Over.Hom.left (inlOver_mapRight (opOver Y) (opOver X) (opOverMap f))
  have hc := congrArg Over.Hom.left (middleOver_mapRight (opOver Y) (opOver X) (opOverMap f))
  have hr := congrArg Over.Hom.left (inrOver_mapRight (opOver Y) (opOver X) (opOverMap f))
  have ml := congrArg Over.Hom.left (inlOver_descOver .. :
    inlOver X Y ≫ mapProbe (K := K) f = f ≫ inlOver Z' Y)
  have mc := congrArg Over.Hom.left (middleOver_descOver .. :
    middleOver X Y ≫ mapProbe (K := K) f = probeCylinderMap f ≫ middleOver Z' Y)
  have mr := congrArg Over.Hom.left (inrOver_descOver .. :
    inrOver X Y ≫ mapProbe (K := K) f = inrOver Z' Y)
  simp only [Over.comp_left, inlOver_left, inrOver_left, middleOver_left, opSlice_map_left] at hl hc hr ml mc mr
  change v.left ≫ reverseJoin Z' Y = reverseJoin X Y ≫ opFunctor.map (mapProbe f).left
  apply RelativeFatJoin.hom_ext
  · rw [← Category.assoc, show inl (opOver Y) (opOver X) ≫ v.left = _ from hl,
      inl_reverseJoin, inl_reverseJoin_assoc, ← Functor.map_comp]
    exact congrArg opFunctor.map mr.symm
  · rw [← Category.assoc, show middle (opOver Y) (opOver X) ≫ v.left = _ from hc,
      Category.assoc, middle_reverseJoin, ← Category.assoc, reversedCylinder_probe,
      Category.assoc, ← Functor.map_comp, middle_reverseJoin_assoc, ← Functor.map_comp]
    exact congrArg ((reversedCylinder X Y).hom ≫ opFunctor.map ·) mc.symm
  · rw [← Category.assoc, show inr (opOver Y) (opOver X) ≫ v.left = _ from hr,
      Category.assoc, inr_reverseJoin, inr_reverseJoin_assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg opFunctor.map ml.symm

open ParametrizedFatOvercategory (overObj projectionOver homEquiv homEquiv_inl homEquiv_precomp)

private abbrev opDiagram {S K M : SSet.{u}} (q : M ⟶ S) (p : K ⊗ S ⟶ M)
    (hp : p ≫ q = snd K S) : opOver (productOver K S) ⟶ opOver (Over.mk q) :=
  opOverMap (Over.homMk p hp)

private def flipExtension {S K M Z : SSet.{u}} {a : Z ⟶ S} {q : M ⟶ S}
    (p : K ⊗ S ⟶ M) (hp : p ≫ q = snd K S) :
    ParametrizedFatOvercategory.Extensions a q p hp ≃
      {d : RelativeFatJoin.obj (opOver (productOver K S)) (opOver (Over.mk a)) ⟶
        opOver (Over.mk q) // inlOver _ _ ≫ d = opDiagram q p hp} := by
  let F := (opSlice S).functor
  -- Use precomposition with the reversed join, whose left inclusion is the old right inclusion.
  let e' : (RelativeFatJoin.obj (Over.mk a) (productOver K S) ⟶ Over.mk q) ≃ _ :=
    ((opSlice S).fullyFaithfulFunctor.homEquiv).trans
      (Iso.homCongr (reverseJoinIso (Over.mk a) (productOver K S)).symm (Iso.refl _))
  have he (d : RelativeFatJoin.obj (Over.mk a) (productOver K S) ⟶ Over.mk q) :
      e' d = (reverseJoinIso (Over.mk a) (productOver K S)).hom ≫ F.map d := by
    exact Category.comp_id ((reverseJoinIso (Over.mk a) (productOver K S)).hom ≫ F.map d)
  refine e'.subtypeEquiv fun d ↦ ?_
  rw [he]
  have hh : inlOver (opOver (productOver K S)) (opOver (Over.mk a)) ≫
      (reverseJoinIso (Over.mk a) (productOver K S)).hom =
        F.map (inrOver (Over.mk a) (productOver K S)) := by
    apply Over.OverMorphism.ext
    dsimp only [F]
    simp only [Over.comp_left, inlOver_left, reverseJoinIso_left, inl_reverseJoin,
      opSlice_map_left, inrOver_left]
  rw [← Category.assoc, hh, ← Functor.map_comp, opDiagram]
  exact ⟨congrArg F.map, fun h ↦ F.map_injective h⟩

private theorem flipExtension_val {S K M Z : SSet.{u}} {a : Z ⟶ S} {q : M ⟶ S}
    (p : K ⊗ S ⟶ M) (hp : p ≫ q = snd K S)
    (d : ParametrizedFatOvercategory.Extensions a q p hp) :
    ((flipExtension p hp) d).val =
      (reverseJoinIso (Over.mk a) (productOver K S)).hom ≫ (opSlice S).functor.map d.val := by
  exact Category.comp_id ((reverseJoinIso (Over.mk a) (productOver K S)).hom ≫
    (opSlice S).functor.map d.val)

private def oppositeSliceHomEquiv {S K M Z : SSet.{u}} (a : Z ⟶ S) (q : M ⟶ S)
    (p : K ⊗ S ⟶ M) (hp : p ≫ q = snd K S) :
    (Over.mk a ⟶ overObj q p) ≃
      (opOver (Over.mk a) ⟶ ParametrizedFatUndercategory.obj (opDiagram q p hp)) :=
  (homEquiv a q p hp).trans ((flipExtension p hp).trans
    (ParametrizedFatUndercategory.homEquiv (opDiagram q p hp) _).symm)

private theorem oppositeSliceHomEquiv_precomp {S K M Z W : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    {q : M ⟶ S} (p : K ⊗ S ⟶ M) (hp : p ≫ q = snd K S)
    (f : Over.mk a ⟶ Over.mk b) (g : Over.mk b ⟶ overObj q p) :
    oppositeSliceHomEquiv a q p hp (f ≫ g) =
      opOverMap f ≫ oppositeSliceHomEquiv b q p hp g := by
  apply (ParametrizedFatUndercategory.homEquiv (opDiagram q p hp) _).injective
  apply Subtype.ext
  rw [ParametrizedFatUndercategory.homEquiv_apply_val (opDiagram q p hp) (opOverMap f ≫ _),
    ParametrizedFatUndercategory.extend_naturality, ← ParametrizedFatUndercategory.homEquiv_apply_val]
  change ((ParametrizedFatUndercategory.homEquiv _ _) ((ParametrizedFatUndercategory.homEquiv _ _).symm _)).val =
    _ ≫ ((ParametrizedFatUndercategory.homEquiv _ _) ((ParametrizedFatUndercategory.homEquiv _ _).symm _)).val
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, flipExtension_val, flipExtension_val,
    homEquiv_precomp, Functor.map_comp, ← Category.assoc, ← reverseJoin_probe,
    Category.assoc]

private def oppositeSliceMap {S K M : SSet.{u}} (q : M ⟶ S) (p : K ⊗ S ⟶ M)
    (hp : p ≫ q = snd K S) :
    opOver (overObj q p) ⟶ ParametrizedFatUndercategory.obj (opDiagram q p hp) :=
  oppositeSliceHomEquiv (overObj q p).hom q p hp (𝟙 _)

private theorem oppositeSliceMap_projection {S K M : SSet.{u}} (q : M ⟶ S) (p : K ⊗ S ⟶ M)
    (hp : p ≫ q = snd K S) :
    oppositeSliceMap q p hp ≫ ParametrizedFatUndercategory.projection (opDiagram q p hp) =
      (opSlice S).functor.map (projectionOver q p) := by
  rw [← ParametrizedFatUndercategory.inr_extend, ← ParametrizedFatUndercategory.homEquiv_apply_val]
  change inrOver _ _ ≫ ((ParametrizedFatUndercategory.homEquiv _ _)
    ((ParametrizedFatUndercategory.homEquiv _ _).symm _)).val = _
  rw [Equiv.apply_symm_apply, flipExtension_val]
  have h : inrOver (opOver (productOver K S)) (opOver (overObj q p)) ≫
      (reverseJoinIso (overObj q p) (productOver K S)).hom =
        (opSlice S).functor.map (inlOver (overObj q p) (productOver K S)) := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, inrOver_left, reverseJoinIso_left, inr_reverseJoin,
      opSlice_map_left, inlOver_left]
  let d := (homEquiv (overObj q p).hom q p hp (𝟙 _)).val
  change _ ≫ (reverseJoinIso (overObj q p) (productOver K S)).hom ≫
    (opSlice S).functor.map d = _
  rw [← Category.assoc, h, ← Functor.map_comp]
  apply congrArg (opSlice S).functor.map
  exact (homEquiv_inl (overObj q p).hom q p hp (𝟙 _)).trans (Category.id_comp _)

private theorem oppositeSliceMap_isIso {S K M : SSet.{u}} (q : M ⟶ S) (p : K ⊗ S ⟶ M)
    (hp : p ≫ q = snd K S) : IsIso (oppositeSliceMap q p hp) := by
  apply isIso_of_yoneda_map_bijective
  intro A
  let e := (opSlice S).counitIso.app A
  let F := (opSlice S).functor
  let a := ((opSlice S).inverse.obj A).hom
  let E := (opSlice S).fullyFaithfulFunctor
  have h : Function.Bijective
      (fun f : F.obj (Over.mk a) ⟶ F.obj (overObj q p) ↦ f ≫ oppositeSliceMap q p hp) := by
    have he (f : Over.mk a ⟶ overObj q p) :
        F.map f ≫ oppositeSliceMap q p hp = oppositeSliceHomEquiv a q p hp f := by
      have hf := oppositeSliceHomEquiv_precomp p hp
        (show Over.mk a ⟶ Over.mk (overObj q p).hom from f) (𝟙 _)
      rw [Category.comp_id] at hf
      exact hf.symm
    have hEq : (fun f : _ ↦ f ≫ oppositeSliceMap q p hp) =
        (oppositeSliceHomEquiv a q p hp ∘ E.homEquiv.symm) := by
      funext f
      rw [Function.comp_apply, ← he]
      congr 1
    rw [hEq]
    exact (oppositeSliceHomEquiv a q p hp).bijective.comp E.homEquiv.symm.bijective
  constructor
  · intro f g he
    apply (cancel_epi e.hom).1
    apply h.1
    exact (Category.assoc _ _ _).trans
      ((congrArg (e.hom ≫ ·) he).trans (Category.assoc _ _ _).symm)
  · intro f
    obtain ⟨g, hg⟩ := h.2 (e.hom ≫ f)
    refine ⟨e.inv ≫ g, ?_⟩
    change g ≫ oppositeSliceMap q p hp = _ at hg
    change (e.inv ≫ g) ≫ oppositeSliceMap q p hp = f
    rw [Category.assoc, hg, e.inv_hom_id_assoc]


/-! Changing the fixed input by the product comparison for the opposite functor. -/

private def leftPairsMap {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    pairs A Z ⟶ pairs B Z :=
  pullback.lift (first A Z ≫ f.left) (second A Z) (by
    rw [Category.assoc, Over.w f]
    exact pullback.condition)

@[reassoc (attr := simp)]
private theorem leftPairsMap_first {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    leftPairsMap f Z ≫ first B Z = first A Z ≫ f.left := pullback.lift_fst ..

@[reassoc (attr := simp)]
private theorem leftPairsMap_second {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    leftPairsMap f Z ≫ second B Z = second A Z := pullback.lift_snd ..

private def leftCylinderMap {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    cylinderOver A Z ⟶ cylinderOver B Z :=
  Over.homMk (leftPairsMap f Z ▷ I) (by
    change leftPairsMap f Z ▷ I ≫ fst _ _ ≫ first B Z ≫ B.hom = fst _ _ ≫ first A Z ≫ A.hom
    rw [whiskerRight_fst_assoc, leftPairsMap_first_assoc, Over.w f])

private def joinMapLeft {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    RelativeFatJoin.obj A Z ⟶ RelativeFatJoin.obj B Z :=
  descOver A Z (f ≫ inlOver B Z) (leftCylinderMap f Z ≫ middleOver B Z) (inrOver B Z)
    (by
      change SSet.ι₀ ≫ leftPairsMap f Z ▷ I ≫ middle B Z = first A Z ≫ f.left ≫ inl B Z
      rw [SSet.ι₀_comp_assoc, ι₀_middle, leftPairsMap_first_assoc])
    (by
      change SSet.ι₁ ≫ leftPairsMap f Z ▷ I ≫ middle B Z = second A Z ≫ inr B Z
      rw [SSet.ι₁_comp_assoc, ι₁_middle, leftPairsMap_second_assoc])

@[reassoc (attr := simp)]
private theorem inl_joinMapLeft {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    inlOver A Z ≫ joinMapLeft f Z = f ≫ inlOver B Z := inlOver_descOver ..

@[reassoc (attr := simp)]
private theorem middle_joinMapLeft {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    middleOver A Z ≫ joinMapLeft f Z = leftCylinderMap f Z ≫ middleOver B Z :=
  middleOver_descOver ..

@[reassoc (attr := simp)]
private theorem inr_joinMapLeft {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) (Z : Over S) :
    inrOver A Z ≫ joinMapLeft f Z = inrOver B Z := inrOver_descOver ..

private theorem joinMapLeft_cancel {S : SSet.{u}} {A B : Over S} (e : A ≅ B) (Z : Over S) :
    joinMapLeft e.hom Z ≫ joinMapLeft e.inv Z = 𝟙 _ := by
  apply RelativeFatJoin.hom_ext_over
  · simp
  · simp only [middle_joinMapLeft_assoc, Category.comp_id, middle_joinMapLeft]
    rw [← Category.assoc]
    suffices hi : leftCylinderMap e.hom Z ≫ leftCylinderMap e.inv Z = 𝟙 _ by
      rw [hi, Category.id_comp]
    apply Over.OverMorphism.ext
    change leftPairsMap e.hom Z ▷ I ≫ leftPairsMap e.inv Z ▷ I = 𝟙 _
    rw [← comp_whiskerRight]
    have hh : leftPairsMap e.hom Z ≫ leftPairsMap e.inv Z = 𝟙 _ := by
      have he : e.hom.left ≫ e.inv.left = 𝟙 A.left := congrArg Over.Hom.left e.hom_inv_id
      apply pullback.hom_ext
      · rw [Category.assoc, leftPairsMap_first, leftPairsMap_first_assoc, he, Category.comp_id,
          Category.id_comp]
      · simp
    rw [hh, id_whiskerRight]
  · simp

private theorem joinMapLeft_right {S : SSet.{u}} {A B Z W : Over S} (f : A ⟶ B) (g : Z ⟶ W) :
    mapRight A Z g ≫ joinMapLeft f W = joinMapLeft f Z ≫ mapRight B Z g := by
  apply RelativeFatJoin.hom_ext_over
  · simp
  · simp only [middleOver_mapRight_assoc, middle_joinMapLeft_assoc, middle_joinMapLeft, middleOver_mapRight]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change _ ▷ I ≫ _ ▷ I = _ ▷ I ≫ _ ▷ I
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    congr 1
    apply pullback.hom_ext <;> simp
  · simp

open ParametrizedFatUndercategory (extend extend_naturality inr_extend)

private def underChange {S : SSet.{u}} {A B Y : Over S} (f : A ⟶ B) (p : B ⟶ Y) :
    ParametrizedFatUndercategory.obj p ⟶ ParametrizedFatUndercategory.obj (f ≫ p) :=
  (ParametrizedFatUndercategory.homEquiv (f ≫ p) _).symm ⟨joinMapLeft f _ ≫ extend p (𝟙 _), by simp⟩

private theorem underChange_extend {S : SSet.{u}} {A B Y Z : Over S}
    (f : A ⟶ B) (p : B ⟶ Y) (g : Z ⟶ ParametrizedFatUndercategory.obj p) :
    extend (f ≫ p) (g ≫ underChange f p) = joinMapLeft f Z ≫ extend p g := by
  have h := extend_naturality p g (𝟙 _)
  rw [Category.comp_id] at h
  rw [extend_naturality, h, ← Category.assoc, ← joinMapLeft_right, Category.assoc]
  congr 1
  rw [← ParametrizedFatUndercategory.homEquiv_apply_val]
  exact congrArg Subtype.val
    (Equiv.apply_symm_apply (ParametrizedFatUndercategory.homEquiv (f ≫ p) _) _)

private theorem underChange_projection {S : SSet.{u}} {A B Y : Over S}
    (f : A ⟶ B) (p : B ⟶ Y) :
    underChange f p ≫ ParametrizedFatUndercategory.projection (f ≫ p) =
      ParametrizedFatUndercategory.projection p := by
  rw [← inr_extend, ← Category.id_comp (underChange f p), underChange_extend,
    inr_joinMapLeft_assoc, inr_extend, Category.id_comp]

private instance underChange_isIso {S : SSet.{u}} {A B Y : Over S}
    (e : A ≅ B) (p : B ⟶ Y) : IsIso (underChange e.hom p) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  have h (g : Z ⟶ ParametrizedFatUndercategory.obj p) :
      extend (e.hom ≫ p) (g ≫ underChange e.hom p) = joinMapLeft e.hom Z ≫ extend p g :=
    underChange_extend e.hom p g
  constructor
  · intro f g hfg
    change f ≫ underChange e.hom p = g ≫ underChange e.hom p at hfg
    have hh := congrArg (extend (e.hom ≫ p)) hfg
    rw [h, h] at hh
    have : IsIso (joinMapLeft e.hom Z) :=
      ⟨⟨joinMapLeft e.inv Z, joinMapLeft_cancel e Z, joinMapLeft_cancel e.symm Z⟩⟩
    apply (ParametrizedFatUndercategory.homEquiv p Z).injective
    apply Subtype.ext
    rw [ParametrizedFatUndercategory.homEquiv_apply_val, ParametrizedFatUndercategory.homEquiv_apply_val]
    exact (cancel_epi (joinMapLeft e.hom Z)).1 hh
  · intro g
    let l := (ParametrizedFatUndercategory.homEquiv p Z).symm
      ⟨joinMapLeft e.inv Z ≫ extend (e.hom ≫ p) g, by simp⟩
    refine ⟨l, ?_⟩
    apply (ParametrizedFatUndercategory.homEquiv (e.hom ≫ p) Z).injective
    apply Subtype.ext
    rw [ParametrizedFatUndercategory.homEquiv_apply_val, ParametrizedFatUndercategory.homEquiv_apply_val]
    change extend (e.hom ≫ p) (l ≫ underChange e.hom p) = extend (e.hom ≫ p) g
    have hl : extend p l = joinMapLeft e.inv Z ≫ extend (e.hom ≫ p) g := by
      rw [← ParametrizedFatUndercategory.homEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (ParametrizedFatUndercategory.homEquiv p Z) _)
    rw [h, hl, ← Category.assoc, joinMapLeft_cancel, Category.id_comp]


open ParametrizedFatUndercategory (constantShape postcomp postcomp_identityTargetIso_hom
  identityTargetIso isCartesianFibration_postcomp_constantShape)
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)

private def opParameterIso (K S : SSet.{u}) :
    constantShape K.op S.op ≅ opOver (productOver K S) := by
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let e := prodComparisonIso opFunctor K S
  exact Over.isoMk e.symm (e.inv_comp_eq.2 (CartesianMonoidalCategory.prodComparison_snd opFunctor K S).symm)

private theorem isCartesianEdge_sourceIso {X Y S : SSet.{u}} (e : X ≅ Y)
    (p : Y ⟶ S) (a : I ⟶ X) :
    IsCartesianEdge (e.hom ≫ p) a ↔ IsCartesianEdge p (a ≫ e.hom) := by
  have h₁ : IsPullback e.hom (e.hom ≫ p) p (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have h₂ : IsPullback e.inv p (e.hom ≫ p) (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  refine ⟨fun h ↦ ?_, fun h ↦ isCartesianEdge_of_isPullback h₁ a h⟩
  apply isCartesianEdge_of_isPullback h₂ (a ≫ e.hom)
  simpa only [Category.assoc, e.hom_inv_id, Category.comp_id] using h

/-- The actual parametrized overcategory has coCartesian projection, and its edges are
coCartesian exactly when their free-vertex evaluations are coCartesian. -/
theorem isCocartesianFibration_projection {K M S : SSet.{u}} {q : M ⟶ S}
    (hq : IsCocartesianFibration q) (p : K ⊗ S ⟶ M) (hp : p ≫ q = snd K S) :
    IsCocartesianFibration (ParametrizedFatOvercategory.projection q p ≫ q) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ ParametrizedFatOvercategory.obj q p,
        IsCocartesianEdge (ParametrizedFatOvercategory.projection q p ≫ q) e ↔
          IsCocartesianEdge q (e ≫ ParametrizedFatOvercategory.projection q p) := by
  let pOp := opDiagram q p hp
  let eK := opParameterIso K S
  let f := eK.hom ≫ pOp
  let Y := opOver (Over.mk q)
  let t : Y ⟶ Over.mk (𝟙 S.op) := Over.mkIdTerminal.from _
  have ht : t.left = opFunctor.map q := Over.mkIdTerminal_from_left Y
  obtain ⟨hf, hEdge⟩ := isCartesianFibration_postcomp_constantShape K.op f t (ht.symm ▸ hq)
  let v := (postcomp f t).left
  let r := (identityTargetIso (f ≫ t)).hom
  have hpr : v ≫ r = (ParametrizedFatUndercategory.obj f).hom :=
    postcomp_identityTargetIso_hom f t
  let : InnerFibration v := hf.innerFibration
  have hfBase : IsCartesianFibration (ParametrizedFatUndercategory.obj f).hom :=
    hpr ▸ isCartesianFibration_comp hf (isCartesianFibration_of_isIso r)
  have hfEdge (a : I ⟶ (ParametrizedFatUndercategory.obj f).left) :
      IsCartesianEdge (ParametrizedFatUndercategory.obj f).hom a ↔
        IsCartesianEdge (opFunctor.map q) (a ≫ (ParametrizedFatUndercategory.projection f).left) := by
    rw [← hpr]
    exact (⟨isCartesianEdge_of_isCartesianEdge_comp v r a (isCartesianEdge_of_isIso r (a ≫ v)),
      fun h ↦ isCartesianEdge_comp v r a h (isCartesianEdge_of_isIso r (a ≫ v))⟩ : _ ↔
        IsCartesianEdge v a).trans (ht ▸ hEdge a)
  let : IsIso (oppositeSliceMap q p hp) := oppositeSliceMap_isIso q p hp
  let i := (Over.forget S.op).mapIso
    (asIso (oppositeSliceMap q p hp) ≪≫ asIso (underChange eK.hom pOp))
  have hi : i.hom ≫ (ParametrizedFatUndercategory.obj f).hom =
      opFunctor.map (ParametrizedFatOvercategory.projection q p ≫ q) := by
    exact Over.w (oppositeSliceMap q p hp ≫ underChange eK.hom pOp)
  have heval : i.hom ≫ (ParametrizedFatUndercategory.projection f).left =
      opFunctor.map (ParametrizedFatOvercategory.projection q p) := by
    change ((oppositeSliceMap q p hp ≫ underChange eK.hom pOp) ≫
      ParametrizedFatUndercategory.projection f).left = _
    rw [Category.assoc, underChange_projection, oppositeSliceMap_projection, opSlice_map_left,
      ParametrizedFatOvercategory.projectionOver_left]
  constructor
  · change IsCartesianFibration (opFunctor.map (ParametrizedFatOvercategory.projection q p ≫ q))
    rw [← hi]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso i.hom) hfBase
  · intro a
    change IsCartesianEdge (opFunctor.map (ParametrizedFatOvercategory.projection q p ≫ q))
        (opEdgeMap a) ↔ IsCartesianEdge (opFunctor.map q)
          (opEdgeMap (a ≫ ParametrizedFatOvercategory.projection q p))
    rw [← hi, isCartesianEdge_sourceIso, hfEdge, Category.assoc, heval, opEdgeMap_comp]


/-! Families of coCartesian sections of the given map to the interval. -/

open LeanFormalizations.Quasicategories (cocartesianEdgeSections sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter sectionEdge_vertex
  mem_cocartesianEdgeSections_obj_zero edgeSectionEvaluation edgeSectionEvaluation_fst_eq_family
  rlp_monomorphisms_cocartesianEdgeSectionSource cocartesianEdgeSectionSource)

private abbrev Sections {M : SSet.{u}} (q : M ⟶ I) :=
  (cocartesianEdgeSections q (𝟙 I) : SSet.{u})

private abbrev sectionsInclusion {M : SSet.{u}} (q : M ⟶ I) :=
  (cocartesianEdgeSections q (𝟙 I)).ι

private def sectionFamily {M T : SSet.{u}} {q : M ⟶ I} (f : T ⟶ Sections q) :
    T ⊗ I ⟶ M :=
  (β_ T I).hom ≫ (sectionSpaceHomEquiv q (𝟙 I) T (f ≫ sectionsInclusion q)).val

private theorem sectionFamily_over {M T : SSet.{u}} {q : M ⟶ I} (f : T ⟶ Sections q) :
    sectionFamily f ≫ q = snd T I := by
  rw [sectionFamily, Category.assoc,
    (sectionSpaceHomEquiv q (𝟙 I) T (f ≫ sectionsInclusion q)).property, Category.comp_id,
    braiding_hom_fst]

private theorem sectionFamily_precomp {M T U : SSet.{u}} {q : M ⟶ I}
    (f : T ⟶ U) (g : U ⟶ Sections q) :
    sectionFamily (f ≫ g) = f ▷ I ≫ sectionFamily g := by
  rw [sectionFamily, sectionFamily, Category.assoc f, sectionSpaceHomEquiv_comp_parameter,
    ← Category.assoc]
  have h := BraidedCategory.braiding_naturality f (𝟙 I)
  rw [tensorHom_id, id_tensorHom] at h
  rw [← h, Category.assoc]

private theorem sectionFamily_cocartesian {M T : SSet.{u}} {q : M ⟶ I}
    (f : T ⟶ Sections q) (x : T _⦋0⦌) :
    IsCocartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ sectionFamily f) := by
  have h := (mem_cocartesianEdgeSections_obj_zero q (𝟙 I) _).1 (f.app (Opposite.op ⦋0⦌) x).property
  change LeanFormalizations.Quasicategories.IsCocartesianEdge q
    (LeanFormalizations.Quasicategories.sectionEdge q (𝟙 I)
      ((f ≫ sectionsInclusion q).app (Opposite.op ⦋0⦌) x)) at h
  rw [sectionEdge_vertex] at h
  apply (isCocartesianEdge_iff_shared _ _).2
  rw [sectionFamily, ← Category.assoc, lift_braiding_hom]
  exact h

private def sectionsOfFamily {M T : SSet.{u}} {q : M ⟶ I}
    (F : T ⊗ I ⟶ M) (hF : F ≫ q = snd T I)
    (hEdge : ∀ x : T _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ F)) :
    T ⟶ Sections q := by
  let d : {h : I ⊗ T ⟶ M // h ≫ q = fst I T ≫ 𝟙 I} :=
    ⟨(β_ I T).hom ≫ F, by rw [Category.assoc, hF, braiding_hom_snd, Category.comp_id]⟩
  let f := (sectionSpaceHomEquiv q (𝟙 I) T).symm d
  refine Subcomplex.lift f (LeanFormalizations.Quasicategories.range_le_cocartesianEdgeSections q (𝟙 I) f ?_)
  intro x
  rw [sectionEdge_vertex, show (sectionSpaceHomEquiv q (𝟙 I) T f).val = d.val from
    congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv q (𝟙 I) T) d)]
  change LeanFormalizations.Quasicategories.IsCocartesianEdge q
    (lift (𝟙 I) (SSet.const x) ≫ (β_ I T).hom ≫ F)
  rw [← Category.assoc, lift_braiding_hom]
  exact (isCocartesianEdge_iff_shared _ _).1 (hEdge x)

private theorem sectionFamily_sectionsOfFamily {M T : SSet.{u}} {q : M ⟶ I}
    (F : T ⊗ I ⟶ M) (hF : F ≫ q = snd T I)
    (hEdge : ∀ x : T _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ F)) :
    sectionFamily (sectionsOfFamily F hF hEdge) = F := by
  rw [sectionFamily, sectionsOfFamily, Subcomplex.lift_ι, Equiv.apply_symm_apply]
  change (β_ T I).hom ≫ (β_ I T).hom ≫ F = F
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding, Iso.inv_hom_id_assoc]

private theorem sectionEndpoint_eq (i : Fin 2) :
    stdSimplex.δ.{u} i.rev ≫ 𝟙 I = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  fin_cases i
  · simp only [Category.comp_id]
    exact stdSimplex.δ_one_eq_const
  · simp only [Category.comp_id]
    exact stdSimplex.δ_zero_eq_const

private def sectionEvaluation {M : SSet.{u}} (q : M ⟶ I) (i : Fin 2) :
    Sections q ⟶ correspondenceFiber q i :=
  sectionsInclusion q ≫ edgeSectionEvaluation q (𝟙 I) i.rev ≫
    (pullback.congrHom rfl (sectionEndpoint_eq i)).hom

private theorem sectionEvaluation_fst {M T : SSet.{u}} {q : M ⟶ I}
    (i : Fin 2) (f : T ⟶ Sections q) :
    f ≫ sectionEvaluation q i ≫ pullback.fst _ _ = face T i ≫ sectionFamily f := by
  have h : (pullback.congrHom (f₁ := q) rfl (sectionEndpoint_eq i)).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ := by simp [pullback.congrHom]
  simp only [sectionEvaluation, Category.assoc, h]
  rw [← Category.assoc f, edgeSectionEvaluation_fst_eq_family]
  rw [sectionFamily, ← Category.assoc]
  have hh : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ stdSimplex.δ i.rev ▷ T =
      face T i ≫ (β_ T I).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, braiding_hom_fst, face, lift_snd, whiskerRight_fst,
        lift_fst_assoc]
      have hδ := (Category.comp_id _).symm.trans (sectionEndpoint_eq i)
      rw [hδ, SSet.comp_const]
    · simp only [Category.assoc, braiding_hom_snd, face, lift_fst, whiskerRight_snd, lift_snd]
  rw [hh, Category.assoc]

private theorem sectionEvaluation_source_rlp {M : SSet.{u}} {q : M ⟶ I}
    (hq : IsCocartesianFibration q) : (monomorphisms SSet.{u}).rlp (sectionEvaluation q 0) := by
  change (monomorphisms SSet.{u}).rlp (cocartesianEdgeSectionSource q (𝟙 I) ≫ _)
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _
    (rlp_monomorphisms_cocartesianEdgeSectionSource q ((isCocartesianFibration_iff_shared _).1 hq) _)
    ((monomorphisms SSet.{u}).rlp.of_isIso _)


open AssociatedRelativeOvercategory (fiberHom_ext coherentFace coherentDiagram coherentSliceRestriction
  exists_coherentConeExtension coherentFace_natural_assoc coherentFamily_curry_precomp coherentSliceRestriction_rlp
  coherentSliceRestriction_value relativeCone relativeCone_over relativeCone_projection
  relativeConeAt relativeConeAt_eq relativeConeAt_fst)
open MonoidalClosed

/-- A map between the strict endpoint slices is associated to the coCartesian
correspondence when witnessed by this cylinder in the actual relative slice. -/
structure AssociatedTransport {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1]) where
  functor : fatOvercategory (endpointDiagram p hp 0) ⟶ fatOvercategory (endpointDiagram p hp 1)
  cylinder : fatOvercategory (endpointDiagram p hp 0) ⊗ Δ[1] ⟶ ParametrizedFatOvercategory.obj q p
  over : cylinder ≫ projection q p = snd _ _
  source : face _ 0 ≫ cylinder = (endpointIso p hp 0).inv ≫ pullback.fst _ _
  target : face _ 1 ≫ cylinder = functor ≫ (endpointIso p hp 1).inv ≫ pullback.fst _ _
  cocartesian : ∀ x : (fatOvercategory (endpointDiagram p hp 0)) _⦋0⦌,
    IsCocartesianEdge (projection q p) (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ cylinder)

/-- The actual interval correspondence, with its strict endpoint isomorphisms. -/
@[expose]
def intervalCorrespondence {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1]) :
    IntervalCorrespondence (fatOvercategory (endpointDiagram p hp 0))
      (fatOvercategory (endpointDiagram p hp 1)) where
  total := ParametrizedFatOvercategory.obj q p
  projection := projection q p
  source := (endpointIso p hp 0).inv
  target := (endpointIso p hp 1).inv
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

/-- The transport cylinder exhibits the associated functor in the Book's
interval correspondence API. -/
theorem AssociatedTransport.isAssociatedLeft {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    {p : K ⊗ Δ[1] ⟶ M} {hp : p ≫ q = snd K Δ[1]} (r : AssociatedTransport p hp) :
    (intervalCorrespondence p hp).IsAssociatedLeft r.functor :=
  ⟨⟨r.cylinder, r.over, r.source, r.target⟩, r.cocartesian⟩

/-- Every parameter diagram has an associated functor between its actual endpoint slices. -/
theorem exists_associatedTransport {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (hq : IsCocartesianFibration q) (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1]) :
    Nonempty (AssociatedTransport p hp) := by
  let r := projection q p
  have hr : IsCocartesianFibration r := (isCocartesianFibration_projection hq p hp).1
  obtain ⟨s, _, hs, _, _, _⟩ :=
    SSet.exists_coherentSection_of_rlp_monomorphisms (sectionEvaluation_source_rlp hr)
  let t := (endpointIso p hp 0).inv ≫ s
  refine ⟨⟨t ≫ sectionEvaluation r 1 ≫ (endpointIso p hp 1).hom, sectionFamily t,
    sectionFamily_over t, ?_, ?_, sectionFamily_cocartesian t⟩⟩
  · rw [← sectionEvaluation_fst, show t = (endpointIso p hp 0).inv ≫ s from rfl,
      Category.assoc, reassoc_of% hs]
  · rw [← sectionEvaluation_fst]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl

/-- Different coCartesian cylinders over the prescribed source slice induce
coherently homotopic endpoint maps. -/
theorem AssociatedTransport.exists_coherentComparison
    {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    {p : K ⊗ Δ[1] ⟶ M} {hp : p ≫ q = snd K Δ[1]}
    (hq : IsCocartesianFibration q) (a b : AssociatedTransport p hp) :
    ∃ H : fatOvercategory (endpointDiagram p hp 0) ⊗ coherentIso ⟶
        fatOvercategory (endpointDiagram p hp 1),
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = a.functor ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = b.functor := by
  let r := projection q p
  let x (c : AssociatedTransport p hp) := sectionsOfFamily c.cylinder c.over c.cocartesian
  let u := (endpointIso p hp 0).inv
  have hx (c : AssociatedTransport p hp) : x c ≫ sectionEvaluation r 0 = u := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, sectionFamily_sectionsOfFamily]
    exact c.source
  have hy (c : AssociatedTransport p hp) :
      x c ≫ sectionEvaluation r 1 = c.functor ≫ (endpointIso p hp 1).inv := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, sectionFamily_sectionsOfFamily, Category.assoc]
    exact c.target
  have hr : IsCocartesianFibration r := (isCocartesianFibration_projection hq p hp).1
  obtain ⟨H, h₀, h₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (sectionEvaluation_source_rlp hr) (hx a) (hx b)
  refine ⟨H ≫ sectionEvaluation r 1 ≫ (endpointIso p hp 1).hom, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, h₀, Category.assoc, reassoc_of% (hy a),
      Iso.inv_hom_id, Category.comp_id]
  · rw [← Category.assoc, ← Category.assoc, h₁, Category.assoc, reassoc_of% (hy b),
      Iso.inv_hom_id, Category.comp_id]

/-- The coCartesian comparison uses the supplied parameter and the chosen original
transport cylinder. The coherent family carries the original parameter and the
postcomposed parameter as its two restrictions. -/
structure AssociatedSliceFunctorResult {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1])
    (F : correspondenceFiber q 0 ⟶ correspondenceFiber q 1)
    (α : correspondenceFiber q 0 ⊗ Δ[1] ⟶ M) where
  diagramHomotopy : K ⊗ coherentIso ⟶ correspondenceFiber q 1
  diagramSource : lift (𝟙 K) (SSet.const coherentIso.x₀) ≫ diagramHomotopy =
    endpointDiagram p hp 0 ≫ F
  diagramTarget : lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ diagramHomotopy =
    endpointDiagram p hp 1
  diagramCylinder : (K ⊗ coherentIso) ⊗ Δ[1] ⟶ M
  diagramCylinderOver : diagramCylinder ≫ q = snd _ _
  diagramCylinderInitial : (lift (𝟙 K) (SSet.const coherentIso.x₀) ▷ Δ[1]) ≫ diagramCylinder =
    (endpointDiagram p hp 0 ▷ Δ[1]) ≫ α
  diagramCylinderFinal : (lift (𝟙 K) (SSet.const coherentIso.x₁) ▷ Δ[1]) ≫ diagramCylinder = p
  diagramCylinderSource : face _ 0 ≫ diagramCylinder =
    fst K coherentIso ≫ endpointDiagram p hp 0 ≫ pullback.fst _ _
  diagramCylinderTarget : face _ 1 ≫ diagramCylinder = diagramHomotopy ≫ pullback.fst _ _
  diagramCylinderCocartesian : ∀ x : (K ⊗ coherentIso) _⦋0⦌,
    IsCocartesianEdge q (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ diagramCylinder)
  changeSection : fatOvercategory (endpointDiagram p hp 0 ≫ F) ⟶
    fatOvercategory (coherentDiagram diagramHomotopy)
  changeSection_spec :
    changeSection ≫ coherentSliceRestriction diagramHomotopy coherentIso.x₀ diagramSource = 𝟙 _
  change : fatOvercategory (endpointDiagram p hp 0 ≫ F) ⟶ fatOvercategory (endpointDiagram p hp 1)
  change_spec : changeSection ≫
    coherentSliceRestriction diagramHomotopy coherentIso.x₁ diagramTarget = change
  changeEquivalence : SSet.categoricalEquivalences change
  transport : AssociatedTransport p hp
  functorHomotopy : fatOvercategory (endpointDiagram p hp 0) ⊗ coherentIso ⟶
    fatOvercategory (endpointDiagram p hp 1)
  functorHomotopySource : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ functorHomotopy =
    fatOvercategoryChange (endpointDiagram p hp 0) (𝟙 K) F (Category.id_comp _) ≫ change
  functorHomotopyTarget : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ functorHomotopy = transport.functor

/-- HTT Lemma 5.2.5.3(2), with the comparison induced by the actual diagram. -/
theorem exists_associatedSliceFunctor {K M : SSet.{u}} {q : M ⟶ (Δ[1] : SSet.{u})}
    (hq : IsCocartesianFibration q) (p : K ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd K Δ[1])
    (hCocart : ∀ k : K _⦋0⦌, IsCocartesianEdge q (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ p))
    (F : correspondenceFiber q 0 ⟶ correspondenceFiber q 1)
    (α : correspondenceFiber q 0 ⊗ Δ[1] ⟶ M) (hα : α ≫ q = snd _ _)
    (hα₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ α =
      pullback.fst _ _)
    (hα₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ α =
      F ≫ pullback.fst _ _)
    (hαCocart : ∀ x : (correspondenceFiber q 0) _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ α)) :
    Nonempty (AssociatedSliceFunctorResult p hp F α) := by
  let C := correspondenceFiber q 0
  let D := correspondenceFiber q 1
  let _ : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  let _ : D.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let d₀ := endpointDiagram p hp 0
  let d₁ := endpointDiagram p hp 1
  let T := fatOvercategory d₀
  let g := sectionsOfFamily p hp hCocart
  let a := sectionsOfFamily α hα hαCocart
  let t := sectionEvaluation q 0
  let s := sectionEvaluation q 1
  have ht := sectionEvaluation_source_rlp hq
  have hag : a ≫ t = 𝟙 C := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, sectionFamily_sectionsOfFamily, Category.id_comp]
    exact hα₀
  have has : a ≫ s = F := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, sectionFamily_sectionsOfFamily]
    exact hα₁
  have hgt : g ≫ t = d₀ := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, sectionFamily_sectionsOfFamily, endpointDiagram_fst]
  have hgs : g ≫ s = d₁ := by
    apply fiberHom_ext
    rw [Category.assoc, sectionEvaluation_fst, sectionFamily_sectionsOfFamily, endpointDiagram_fst]
  obtain ⟨H, hH₀, hH₁, hHt⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms ht
    (show (d₀ ≫ a) ≫ t = d₀ by rw [Category.assoc, hag, Category.comp_id]) hgt
  let κ := H ≫ s
  have hκ₀ : coherentFace K coherentIso.x₀ ≫ κ = d₀ ≫ F := by
    change _ ≫ H ≫ s = _
    rw [← Category.assoc, hH₀, Category.assoc, has]
  have hκ₁ : coherentFace K coherentIso.x₁ ≫ κ = d₁ := by
    change _ ≫ H ≫ s = _
    rw [← Category.assoc, hH₁, hgs]
  let b := (fatOvercategoryHomEquiv d₀ T (𝟙 _)).val
  have hb : fatJoinInr T K ≫ b = d₀ := (fatOvercategoryHomEquiv d₀ T (𝟙 _)).property
  obtain ⟨P, hP₀, hPfixed, hPt⟩ := exists_coherentConeExtension ht b (b ≫ a) H
    (by rw [Category.assoc, hag, Category.comp_id])
    (by rw [hHt, hb]) (by rw [hH₀, ← Category.assoc, hb])
  let l := coherentFace (fatJoin T K) coherentIso.x₁ ≫ P
  have hlt : l ≫ t = b := by
    change (coherentFace (fatJoin T K) coherentIso.x₁ ≫ P) ≫ t = b
    rw [Category.assoc, hPt, lift_fst_assoc, Category.id_comp]
  have hlg : fatJoinInr T K ≫ l = g := by
    change fatJoinInr T K ≫ coherentFace (fatJoin T K) coherentIso.x₁ ≫ P = g
    rw [← coherentFace_natural_assoc, hPfixed, hH₁]
  let coneFamily := sectionFamily l
  have coneOver := sectionFamily_over l
  have coneFixed : fatJoinInr T K ▷ I ≫ coneFamily = p := by
    change fatJoinInr T K ▷ I ≫ sectionFamily l = p
    rw [← sectionFamily_precomp, hlg, sectionFamily_sectionsOfFamily]
  let Y := P ≫ s
  have hY : fatJoinInr T K ▷ (coherentIso : SSet.{u}) ≫ Y = κ := by
    change _ ≫ P ≫ s = _
    rw [← Category.assoc, hPfixed]
  let L := fatOvercategory (d₀ ≫ F)
  let W := fatOvercategory (coherentDiagram κ)
  let u₀ : W ⟶ L := coherentSliceRestriction κ coherentIso.x₀ hκ₀
  let u₁ : W ⟶ fatOvercategory d₁ := coherentSliceRestriction κ coherentIso.x₁ hκ₁
  have hu₀ := coherentSliceRestriction_rlp κ coherentIso.x₀ hκ₀
  have hu₁ := coherentSliceRestriction_rlp κ coherentIso.x₁ hκ₁
  obtain ⟨sec, _, hsec, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hu₀
  let E := sec ≫ u₁
  have hEqE : SSet.categoricalEquivalences E := by
    apply SSet.categoricalEquivalences.comp_mem
    · apply SSet.categoricalEquivalences.of_postcomp sec u₀
        (SSet.categoricalEquivalence_of_rlp_monomorphisms hu₀)
      rw [hsec]
      exact SSet.categoricalEquivalences.id_mem _
    · exact SSet.categoricalEquivalence_of_rlp_monomorphisms hu₁
  have hc : fatJoinInr T K ≫ coherentDiagram Y = coherentDiagram κ := by
    change fatJoinInr T K ≫ curry ((β_ (coherentIso : SSet.{u}) (fatJoin T K)).hom ≫ Y) = _
    rw [coherentFamily_curry_precomp, hY]
  let c : T ⟶ W := (fatOvercategoryHomEquiv (coherentDiagram κ) T).symm ⟨coherentDiagram Y, hc⟩
  let postcompose : T ⟶ L := fatOvercategoryChange d₀ (𝟙 K) F (Category.id_comp _)
  have hc₀ : c ≫ u₀ = postcompose := by
    apply (fatOvercategoryHomEquiv _ T).injective
    apply Subtype.ext
    change (fatOvercategoryHomEquiv _ T (c ≫ u₀)).val =
      (fatOvercategoryHomEquiv _ T (fatOvercategoryChange d₀ (𝟙 K) F (Category.id_comp _))).val
    have hpostcompose : (fatOvercategoryHomEquiv (d₀ ≫ F) T postcompose).val = b ≫ F := by
      conv_lhs => rw [← Category.id_comp postcompose]
      change (fatOvercategoryHomEquiv (d₀ ≫ F) T
        (𝟙 T ≫ fatOvercategoryChange d₀ (𝟙 K) F (Category.id_comp _))).val = _
      rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [hpostcompose]
    have h := coherentSliceRestriction_value κ Y hY coherentIso.x₀ hκ₀
    change (fatOvercategoryHomEquiv (d₀ ≫ F) T (c ≫ u₀)).val =
      coherentFace (fatJoin T K) coherentIso.x₀ ≫ Y at h
    rw [h]
    change _ ≫ P ≫ s = _
    rw [← Category.assoc, hP₀, Category.assoc, has]
  let U := relativeCone p hp coneFamily coneOver coneFixed
  let transport := c ≫ u₁
  have endpointOne : relativeConeAt p hp coneFamily coneOver coneFixed 1 ≫ (endpointIso p hp 1).hom = transport := by
    apply relativeConeAt_eq
    have h := coherentSliceRestriction_value κ Y hY coherentIso.x₁ hκ₁
    change (fatOvercategoryHomEquiv d₁ T transport).val = l ≫ s at h
    rw [h, Category.assoc, sectionEvaluation_fst]
  have endpointZero : relativeConeAt p hp coneFamily coneOver coneFixed 0 ≫ (endpointIso p hp 0).hom = 𝟙 T := by
    apply relativeConeAt_eq
    change _ ≫ sectionFamily l = b ≫ pullback.fst _ _
    rw [← sectionEvaluation_fst, ← Category.assoc, hlt]
  have atOne : face T 1 ≫ U = transport ≫ (endpointIso p hp 1).inv ≫ pullback.fst _ _ := by
    rw [← relativeConeAt_fst, ← endpointOne, Category.assoc, Iso.hom_inv_id_assoc]
  have atZero : face T 0 ≫ U = (endpointIso p hp 0).inv ≫ pullback.fst _ _ := by
    rw [← relativeConeAt_fst, ← Category.id_comp ((endpointIso p hp 0).inv ≫ _),
      ← endpointZero, Category.assoc, Iso.hom_inv_id_assoc]
  have hUcocart (x : T _⦋0⦌) :
      IsCocartesianEdge (projection q p) (lift (SSet.const x) (𝟙 I) ≫ U) := by
    apply ((isCocartesianFibration_projection hq p hp).2 _).2
    rw [Category.assoc, relativeCone_projection]
    change IsCocartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ fatJoinInl T K ▷ I ≫ sectionFamily l)
    rw [← sectionFamily_precomp]
    exact sectionFamily_cocartesian (fatJoinInl T K ≫ l) x
  obtain ⟨Q, hQ₀, hQ₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hu₀
    (show (postcompose ≫ sec) ≫ u₀ = postcompose by rw [Category.assoc, hsec, Category.comp_id]) hc₀
  exact ⟨{
    diagramHomotopy := κ
    diagramSource := hκ₀
    diagramTarget := hκ₁
    diagramCylinder := sectionFamily H
    diagramCylinderOver := sectionFamily_over H
    diagramCylinderInitial := by
      rw [← sectionFamily_precomp, hH₀, sectionFamily_precomp, sectionFamily_sectionsOfFamily]
    diagramCylinderFinal := by
      rw [← sectionFamily_precomp, hH₁, sectionFamily_sectionsOfFamily]
    diagramCylinderSource := by
      rw [← sectionEvaluation_fst, ← Category.assoc, hHt, Category.assoc]
    diagramCylinderTarget := (sectionEvaluation_fst 1 H).symm
    diagramCylinderCocartesian := sectionFamily_cocartesian H
    changeSection := sec
    changeSection_spec := hsec
    change := E
    change_spec := rfl
    changeEquivalence := hEqE
    transport := ⟨transport, U, relativeCone_over p hp coneFamily coneOver coneFixed, atZero, atOne, hUcocart⟩
    functorHomotopy := Q ≫ u₁
    functorHomotopySource := by rw [← Category.assoc, hQ₀, Category.assoc]
    functorHomotopyTarget := by rw [← Category.assoc, hQ₁] }⟩


/-! ### Composition in the product correspondence -/

private def forgetColor {S Z : SSet.{u}} (a : Z ⟶ S) (L : SSet.{u}) :
    carrier (Over.mk a) (productOver L S) ⟶ fatJoin Z L :=
  let X := Over.mk a
  let Y := productOver L S
  let v : pairs X Y ⟶ Z ⊗ L := lift (first X Y) (second X Y ≫ fst L S)
  RelativeFatJoin.desc (fatJoinInl Z L) (v ▷ I ≫ fatJoinCylinder Z L)
    (fst L S ≫ fatJoinInr Z L)
    (by rw [SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder, lift_fst_assoc])
    (by rw [SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder, lift_snd_assoc, Category.assoc])

@[reassoc (attr := simp)]
private theorem forgetColor_inl {S Z : SSet.{u}} (a : Z ⟶ S) (L : SSet.{u}) :
    inl (Over.mk a) (productOver L S) ≫ forgetColor a L = fatJoinInl Z L := inl_desc ..

@[reassoc (attr := simp)]
private theorem forgetColor_inr {S Z : SSet.{u}} (a : Z ⟶ S) (L : SSet.{u}) :
    inr (Over.mk a) (productOver L S) ≫ forgetColor a L = fst L S ≫ fatJoinInr Z L := inr_desc ..

@[reassoc (attr := simp)]
private theorem forgetColor_middle {S Z : SSet.{u}} (a : Z ⟶ S) (L : SSet.{u}) :
    middle (Over.mk a) (productOver L S) ≫ forgetColor a L =
      (lift (first _ _) (second _ _ ≫ fst L S) ▷ I) ≫ fatJoinCylinder Z L :=
  middle_desc ..

@[reassoc]
private theorem forgetColor_probe {S L Z W : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    (mapProbe f).left ≫ forgetColor b L = forgetColor a L ≫ fatJoin.map f.left (𝟙 L) := by
  let X := Over.mk a
  let Y := productOver L S
  let X' := Over.mk b
  have hl := congrArg Over.Hom.left (inlOver_descOver .. :
    inlOver X Y ≫ mapProbe (K := L) f = f ≫ inlOver X' Y)
  have hc := congrArg Over.Hom.left (middleOver_descOver .. :
    middleOver X Y ≫ mapProbe (K := L) f = probeCylinderMap f ≫ middleOver X' Y)
  have hr := congrArg Over.Hom.left (inrOver_descOver .. :
    inrOver X Y ≫ mapProbe (K := L) f = inrOver X' Y)
  simp only [Over.comp_left, inlOver_left, middleOver_left, inrOver_left] at hl hc hr
  apply RelativeFatJoin.hom_ext
  · rw [← Category.assoc, show inl X Y ≫ (mapProbe f).left = _ from hl,
      Category.assoc, forgetColor_inl, forgetColor_inl_assoc]
    exact (fatJoin.inl_map f.left (𝟙 L)).symm
  · rw [← Category.assoc, show middle X Y ≫ (mapProbe f).left = _ from hc,
      Category.assoc, forgetColor_middle, forgetColor_middle_assoc, fatJoin.cylinder_map, ← Category.assoc,
      ← Category.assoc]
    change (probePairsMap f ▷ I ≫ _ ▷ I) ≫ _ = _
    rw [← comp_whiskerRight]
    have hh : probePairsMap (K := L) f ≫ lift (first X' Y) (second X' Y ≫ fst L S) =
        lift (first X Y) (second X Y ≫ fst L S) ≫ (f.left ⊗ₘ 𝟙 L) := by
      apply CartesianMonoidalCategory.hom_ext
      · change (_ ≫ lift (first X' Y) (second X' Y ≫ fst L S)) ≫ fst W L = _
        rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc]
        exact probePairsMap_first f
      · change (_ ≫ lift (first X' Y) (second X' Y ≫ fst L S)) ≫ snd W L = _
        simp [X, X', Y]
    rw [hh, comp_whiskerRight]
    rfl
  · rw [← Category.assoc, show inr X Y ≫ (mapProbe f).left = _ from hr,
      forgetColor_inr, forgetColor_inr_assoc, fatJoin.inr_map, Category.id_comp]
    rfl

/-- The product correspondence carrying the supplied diagram. -/
abbrev productDiagram {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) : K ⊗ Δ[1] ⟶ D ⊗ Δ[1] :=
  lift g (snd K Δ[1])

/-- The diagram with independent homotopy and correspondence parameters. -/
abbrev independentDiagram {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D ⊗ Δ[1] :=
  productDiagram (fst (K ⊗ Δ[1]) Δ[1] ≫ g)

/-- The diagonal uses the base interval itself as the homotopy parameter. -/
abbrev diagonal (K : SSet.{u}) : K ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (𝟙 _) (snd K Δ[1])

private def diagonalOver (K : SSet.{u}) : productOver K I ⟶ productOver (K ⊗ I) I :=
  Over.homMk (diagonal K) (lift_snd _ _)

private theorem diagonal_diagram {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    diagonal K ≫ independentDiagram g = productDiagram g := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private def independentCone {K D Z : SSet.{u}} (a : Z ⟶ I) (g : K ⊗ I ⟶ D)
    (x : Z ⟶ fatOvercategory g) :
    ParametrizedFatOvercategory.Extensions a (snd D I) (independentDiagram g) (lift_snd _ _) := by
  let X := Over.mk a
  let Y := productOver (K ⊗ I) I
  let d := (fatOvercategoryHomEquiv g Z x).val
  refine ⟨Over.homMk (lift (forgetColor a (K ⊗ I) ≫ d) (RelativeFatJoin.projection X Y))
    (lift_snd _ _), ?_⟩
  apply Over.OverMorphism.ext
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Over.comp_left, inrOver_left, Over.homMk_left, Category.assoc, lift_fst,
      forgetColor_inr_assoc]
    rw [(fatOvercategoryHomEquiv g Z x).property]
  · change (inr X Y ≫ lift _ (RelativeFatJoin.projection X Y)) ≫ snd D I = snd _ _
    rw [Category.assoc, lift_snd, inr_projection]
    rfl

/-- The canonical map from the product of the homotopy slice with the independent base
interval keeps the free cone vertex and the independent interval coordinate. -/
def independentConeMap {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    fatOvercategory g ⊗ Δ[1] ⟶
      ParametrizedFatOvercategory.obj (snd D Δ[1]) (independentDiagram g) :=
  ((homEquiv (snd (fatOvercategory g) I) (snd D I) (independentDiagram g) (lift_snd _ _)).symm
    (independentCone _ g (fst (fatOvercategory g) I))).left

private abbrev productQ {D : SSet.{u}} : D ⊗ I ⟶ I := snd D I

private def diagonalExtension {K D Z : SSet.{u}} (a : Z ⟶ I) (g : K ⊗ I ⟶ D)
    (d : ParametrizedFatOvercategory.Extensions a productQ (independentDiagram g) (lift_snd _ _)) :
    ParametrizedFatOvercategory.Extensions a productQ (productDiagram g) (lift_snd _ _) :=
  ⟨mapRight (Over.mk a) (productOver K I) (diagonalOver K) ≫ d.val, by
    rw [inrOver_mapRight_assoc, d.property]
    exact Over.OverMorphism.ext (diagonal_diagram g)⟩

private def diagonalRestrictionOver {K D : SSet.{u}} (g : K ⊗ I ⟶ D) :
    overObj productQ (independentDiagram g) ⟶ overObj productQ (productDiagram g) :=
  (homEquiv _ _ _ _).symm (diagonalExtension _ g ((homEquiv _ _ _ _) (𝟙 _)))

/-- Restriction along the literal diagonal of the two interval coordinates. -/
def diagonalRestriction {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    ParametrizedFatOvercategory.obj (snd D Δ[1]) (independentDiagram g) ⟶
      ParametrizedFatOvercategory.obj (snd D Δ[1]) (productDiagram g) :=
  (diagonalRestrictionOver g).left

/-- The actual cylinder is obtained by restriction along the diagonal. -/
abbrev productCylinder {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    fatOvercategory g ⊗ Δ[1] ⟶ ParametrizedFatOvercategory.obj (snd D Δ[1]) (productDiagram g) :=
  independentConeMap g ≫ diagonalRestriction g


private theorem mapProbe_mapRight {S K L Z W : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) (j : productOver K S ⟶ productOver L S) :
    mapProbe (K := K) f ≫ mapRight (Over.mk b) (productOver K S) j =
      mapRight (Over.mk a) (productOver K S) j ≫ mapProbe (K := L) f := by
  have hₗ (N : SSet.{u}) : inlOver (Over.mk a) (productOver N S) ≫ mapProbe f =
      f ≫ inlOver (Over.mk b) (productOver N S) := inlOver_descOver ..
  have hₘ (N : SSet.{u}) : middleOver (Over.mk a) (productOver N S) ≫ mapProbe f =
      probeCylinderMap f ≫ middleOver (Over.mk b) (productOver N S) := middleOver_descOver ..
  have hᵣ (N : SSet.{u}) : inrOver (Over.mk a) (productOver N S) ≫ mapProbe f =
      inrOver (Over.mk b) (productOver N S) := inrOver_descOver ..
  apply RelativeFatJoin.hom_ext_over
  · simp only [reassoc_of% (hₗ K), hₗ L, inlOver_mapRight, inlOver_mapRight_assoc]
  · simp only [reassoc_of% (hₘ K), hₘ L, middleOver_mapRight, middleOver_mapRight_assoc]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change _ ▷ I ≫ _ ▷ I = _ ▷ I ≫ _ ▷ I
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    congr 1
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ first (Over.mk b) (productOver L S) = _
      simp only [Category.assoc, pairsMapRight_first, pairsMapRight_first_assoc,
        probePairsMap_first]
    · change (_ ≫ _) ≫ second (Over.mk b) (productOver L S) = _
      simp only [Category.assoc, pairsMapRight_second,
        probePairsMap_second, reassoc_of% probePairsMap_second]
  · simp only [reassoc_of% (hᵣ K), hᵣ L, inrOver_mapRight, inrOver_mapRight_assoc]

private theorem diagonalRestriction_homEquiv {K D Z : SSet.{u}} (a : Z ⟶ I)
    (g : K ⊗ I ⟶ D) (f : Over.mk a ⟶ overObj productQ (independentDiagram g)) :
    (homEquiv a productQ (productDiagram g) (lift_snd _ _) (f ≫ diagonalRestrictionOver g)).val =
      mapRight (Over.mk a) (productOver K I) (diagonalOver K) ≫
        (homEquiv a productQ (independentDiagram g) (lift_snd _ _) f).val := by
  rw [homEquiv_precomp, diagonalRestrictionOver, Equiv.apply_symm_apply]
  dsimp only [diagonalExtension]
  rw [← Category.assoc, mapProbe_mapRight, Category.assoc, ← homEquiv_precomp, Category.comp_id]

private def independentConeOver {K D : SSet.{u}} (g : K ⊗ I ⟶ D) :
    productOver (fatOvercategory g) I ⟶ overObj productQ (independentDiagram g) :=
  (homEquiv (snd (fatOvercategory g) I) _ _ _).symm (independentCone _ g (fst _ _))

private def productCylinderOver {K D : SSet.{u}} (g : K ⊗ I ⟶ D) :
    productOver (fatOvercategory g) I ⟶ overObj productQ (productDiagram g) :=
  independentConeOver g ≫ diagonalRestrictionOver g

private theorem productCylinder_homEquiv {K D : SSet.{u}} (g : K ⊗ I ⟶ D) :
    let T := fatOvercategory g
    (homEquiv (snd T I) productQ (productDiagram g) (lift_snd _ _) (productCylinderOver g)).val =
      mapRight (productOver T I) (productOver K I) (diagonalOver K) ≫
        (independentCone (snd T I) g (fst T I)).val := by
  dsimp only [productCylinderOver]
  rw [diagonalRestriction_homEquiv, independentConeOver, Equiv.apply_symm_apply]

/-- The free vertex of the diagonal cylinder is constant in the interval direction. -/
@[reassoc]
theorem productCylinder_projection {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    productCylinder g ≫ ParametrizedFatOvercategory.projection (snd D Δ[1]) (productDiagram g) =
      productDiagram (fst (fatOvercategory g) Δ[1] ≫ fatOvercategoryProjection g) := by
  let T := fatOvercategory g
  have h := homEquiv_inl (snd T I) productQ (productDiagram g) (lift_snd _ _) (productCylinderOver g)
  rw [productCylinder_homEquiv, inlOver_mapRight_assoc] at h
  have he := congrArg Over.Hom.left h
  change _ ≫ lift (forgetColor _ _ ≫ _) _ = productCylinder g ≫ _ at he
  refine he.symm.trans ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, inlOver_left, lift_fst, forgetColor_inl_assoc,
      fatOvercategoryProjection_homEquiv]
    rfl
  · simp only [Category.assoc, inlOver_left, lift_snd]
    exact inl_projection (Over.mk (snd T I)) (productOver (K ⊗ I) I)

/-- The base component of the actual product cylinder is the second projection. -/
theorem productCylinder_over {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    productCylinder g ≫ projection (snd D Δ[1]) (productDiagram g) = snd (fatOvercategory g) Δ[1] :=
  Over.w (productCylinderOver g)


open AssociatedRelativeOvercategory (constantColor fiberProbe faceOver endpointJoin inl_endpointJoin_assoc
  inr_endpointJoin_assoc cylinder_endpointJoin_assoc fiberPairsIso fiberPairsIso_inv_first
  fiberPairsIso_inv_second endpointHomEquiv endpointHomEquiv_precomp extensionEquiv absoluteExtension_fst
  overProbeEquiv fiberLift fiberLift_fst)

private theorem endpointJoin_diagonal {T K : SSet.{u}} (i : Fin 2) :
    endpointJoin T K i ≫ (mapRight (fiberProbe T i) (productOver K I) (diagonalOver K)).left ≫
      forgetColor (constantColor T i) (K ⊗ I) = fatJoin.map (𝟙 T) (face K i) := by
  let X := fiberProbe T i
  let Y := productOver K I
  let Y' := productOver (K ⊗ I) I
  let m := mapRight X Y (diagonalOver K)
  have hl := congrArg Over.Hom.left (inlOver_mapRight X Y (diagonalOver K))
  have hm := congrArg Over.Hom.left (middleOver_mapRight X Y (diagonalOver K))
  have hr := congrArg Over.Hom.left (inrOver_mapRight X Y (diagonalOver K))
  simp only [Over.comp_left, inlOver_left, middleOver_left, inrOver_left, cylinderMapRight_left] at hl hm hr
  apply fatJoin.hom_ext
  · rw [inl_endpointJoin_assoc, ← Category.assoc, show inl X Y ≫ m.left = _ from hl,
      forgetColor_inl, fatJoin.inl_map, Category.id_comp]
  · rw [cylinder_endpointJoin_assoc, ← Category.assoc (middle X Y), show middle X Y ≫ m.left = _ from hm,
      Category.assoc, forgetColor_middle, fatJoin.cylinder_map]
    simp only [← Category.assoc]
    have hh : (fiberPairsIso T K i).inv ≫ pairsMapRight X Y (diagonalOver K) ≫
        lift (first X Y') (second X Y' ≫ fst (K ⊗ I) I) = (𝟙 T ⊗ₘ face K i) := by
      apply CartesianMonoidalCategory.hom_ext
      · change (_ ≫ _ ≫ lift (first X Y') (second X Y' ≫ fst (K ⊗ I) I)) ≫ fst T (K ⊗ I) = _
        rw [Category.assoc, Category.assoc, lift_fst, pairsMapRight_first, tensorHom_fst,
          Category.comp_id]
        exact fiberPairsIso_inv_first T K i
      · change (_ ≫ _ ≫ lift (first X Y') (second X Y' ≫ fst (K ⊗ I) I)) ≫ snd T (K ⊗ I) = _
        have he : (diagonalOver K).left ≫ fst (K ⊗ I) I = 𝟙 _ := lift_fst _ _
        simp [X, Y, Y', he, fiberPairsIso_inv_second, face]
    exact congrArg (fun f ↦ f ▷ I ≫ fatJoinCylinder T (K ⊗ I)) hh
  · rw [inr_endpointJoin_assoc, ← Category.assoc (inr X Y), show inr X Y ≫ m.left = _ from hr,
      Category.assoc, fatJoin.inr_map]
    change face K i ≫ diagonal K ≫ inr (Over.mk (constantColor T i)) (productOver (K ⊗ I) I) ≫
      forgetColor (constantColor T i) (K ⊗ I) = _
    rw [forgetColor_inr]
    simp only [lift_fst_assoc, Category.id_comp]

/-- The strict fiber of the product correspondence over a vertex is identified with
its fixed factor by the actual first projection. -/
def productFiberIso (D : SSet.{u}) (i : Fin 2) :
    correspondenceFiber (snd D Δ[1]) i ≅ D where
  hom := pullback.fst _ _ ≫ fst D Δ[1]
  inv := fiberLift (snd D I) i (face D i) (lift_snd _ _)
  hom_inv_id := by
    apply fiberHom_ext
    simp only [Category.assoc, fiberLift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, face, lift_fst, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, face, lift_snd, SSet.comp_const, Category.id_comp,
        pullback.condition]
  inv_hom_id := by rw [← Category.assoc, fiberLift_fst, face, lift_fst]

private theorem productEndpointDiagram {K D : SSet.{u}} (g : K ⊗ I ⟶ D) (i : Fin 2) :
    endpointDiagram (productDiagram g) (lift_snd _ _) i ≫ (productFiberIso D i).hom = face K i ≫ g := by
  rw [productFiberIso, ← Category.assoc, endpointDiagram_fst, Category.assoc, lift_fst]

private theorem productEndpointDiagram_inv {K D : SSet.{u}} (g : K ⊗ I ⟶ D) (i : Fin 2) :
    (face K i ≫ g) ≫ (productFiberIso D i).inv =
      endpointDiagram (productDiagram g) (lift_snd _ _) i := by
  rw [← productEndpointDiagram, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem fatSliceChange_cancel {K A B : SSet.{u}} (d : K ⟶ A) (e : A ≅ B)
    (d' : K ⟶ B) (h : d ≫ e.hom = d') (h' : d' ≫ e.inv = d) :
    fatOvercategoryChange d (𝟙 K) e.hom ((Category.id_comp _).trans h) ≫
      fatOvercategoryChange d' (𝟙 K) e.inv ((Category.id_comp _).trans h') = 𝟙 _ := by
  let f := fatOvercategoryChange d (𝟙 K) e.hom ((Category.id_comp _).trans h)
  let g := fatOvercategoryChange d' (𝟙 K) e.inv ((Category.id_comp _).trans h')
  have hf : (fatOvercategoryHomEquiv d' (fatOvercategory d) f).val =
      (fatOvercategoryHomEquiv d (fatOvercategory d) (𝟙 _)).val ≫ e.hom := by
    calc
      _ = (fatOvercategoryHomEquiv d' _ (𝟙 _ ≫ f)).val := by rw [Category.id_comp]
      _ = _ := by rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
  apply (fatOvercategoryHomEquiv d (fatOvercategory d)).injective
  apply Subtype.ext
  change (fatOvercategoryHomEquiv d _ (f ≫ g)).val = _
  rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp, hf, Category.assoc,
    e.hom_inv_id, Category.comp_id]

/-- The endpoint slices of the product correspondence are the fat slices of the
two endpoint restrictions of the given homotopy. -/
def productEndpointSliceIso {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) (i : Fin 2) :
    fatOvercategory (endpointDiagram (productDiagram g) (lift_snd _ _) i) ≅
      fatOvercategory (face K i ≫ g) where
  hom := fatOvercategoryChange _ (𝟙 K) (productFiberIso D i).hom
    ((Category.id_comp _).trans (productEndpointDiagram g i))
  inv := fatOvercategoryChange _ (𝟙 K) (productFiberIso D i).inv
    ((Category.id_comp _).trans (productEndpointDiagram_inv g i))
  hom_inv_id := fatSliceChange_cancel _ _ _ (productEndpointDiagram g i) (productEndpointDiagram_inv g i)
  inv_hom_id := fatSliceChange_cancel _ (productFiberIso D i).symm _ (productEndpointDiagram_inv g i)
    (productEndpointDiagram g i)

private theorem productEndpointSliceIso_cone {K D T : SSet.{u}} (g : K ⊗ I ⟶ D) (i : Fin 2)
    (f : T ⟶ fatOvercategory (endpointDiagram (productDiagram g) (lift_snd _ _) i)) :
    (fatOvercategoryHomEquiv _ T (f ≫ (productEndpointSliceIso g i).hom)).val =
      (fatOvercategoryHomEquiv _ T f).val ≫ (productFiberIso D i).hom := by
  rw [productEndpointSliceIso, fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

private def productCylinderAt {K D : SSet.{u}} (g : K ⊗ I ⟶ D) (i : Fin 2) :
    fatOvercategory g ⟶ correspondenceFiber (projection productQ (productDiagram g)) i :=
  fiberLift (projection productQ (productDiagram g)) i (face _ i ≫ productCylinder g)
    (by rw [Category.assoc, productCylinder_over]; exact lift_snd _ _)

private theorem productCylinderAt_fst {K D : SSet.{u}} (g : K ⊗ I ⟶ D) (i : Fin 2) :
    productCylinderAt g i ≫ pullback.fst _ _ = face _ i ≫ productCylinder g :=
  fiberLift_fst ..

/-- Under the strict fiber comparisons, the diagonal restricts to the two literal
restrictions of the cone on the original homotopy. -/
theorem productCylinder_endpoint {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) (i : Fin 2) :
    face _ i ≫ productCylinder g =
      productRestriction g i ≫ (productEndpointSliceIso g i).inv ≫
        (endpointIso (productDiagram g) (lift_snd _ _) i).inv ≫ pullback.fst _ _ := by
  let T := fatOvercategory g
  let p := productDiagram g
  let hp : p ≫ productQ = snd K I := lift_snd _ _
  let v := productCylinderAt g i
  let iso := endpointIso p hp i
  suffices hv : v ≫ iso.hom ≫ (productEndpointSliceIso g i).hom = productRestriction g i by
    rw [← productCylinderAt_fst, ← hv]
    change v ≫ pullback.fst _ _ = (v ≫ iso.hom ≫ (productEndpointSliceIso g i).hom) ≫
      (productEndpointSliceIso g i).inv ≫ iso.inv ≫ pullback.fst _ _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  rw [← Category.assoc]
  apply (fatOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [productEndpointSliceIso_cone, ← Category.id_comp (productRestriction g i),
    productRestriction_cone]
  change (fatOvercategoryHomEquiv _ T (v ≫ endpointHomEquiv p hp i _ (𝟙 _))).val ≫
    (productFiberIso D i).hom = _
  rw [← endpointHomEquiv_precomp, Category.comp_id]
  simp only [endpointHomEquiv, Equiv.trans_apply, extensionEquiv, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply]
  change _ ≫ pullback.fst _ _ ≫ fst D I = _
  rw [← Category.assoc, absoluteExtension_fst]
  have hev : (overProbeEquiv (projection productQ p) i) v = faceOver T i ≫ productCylinderOver g := by
    apply Over.OverMorphism.ext
    exact productCylinderAt_fst g i
  rw [hev, productCylinderOver, ← Category.assoc, diagonalRestriction_homEquiv,
    homEquiv_precomp, independentConeOver, Equiv.apply_symm_apply]
  simp only [Over.comp_left, independentCone, Over.homMk_left, Category.assoc, lift_fst]
  rw [forgetColor_probe_assoc]
  have hn := (fatOvercategoryHomEquiv_naturality g (face T i) (fst T I)).symm
  rw [show fatJoin.map (faceOver T i).left (𝟙 (K ⊗ I)) ≫
    (fatOvercategoryHomEquiv g (T ⊗ I) (fst T I)).val = _ from hn]
  change endpointJoin T K i ≫ _ ≫ forgetColor (constantColor T i) (K ⊗ I) ≫
    (fatOvercategoryHomEquiv g T (face T i ≫ fst T I)).val = _
  rw [show face T i ≫ fst T I = 𝟙 T from lift_fst _ _, ← Category.assoc]
  exact congrArg (fun f ↦ f ≫ (fatOvercategoryHomEquiv g T (𝟙 T)).val)
    (endpointJoin_diagonal (T := T) (K := K) i)


private theorem productPullback (D S : SSet.{u}) :
    IsPullback (fst D S) (snd D S) (terminal.from D) (terminal.from S) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct D S) terminalIsTerminal

/-- A product projection with quasicategory fiber is a coCartesian fibration. -/
theorem isCocartesianFibration_productProjection (D S : SSet.{u}) [D.Quasicategory] :
    IsCocartesianFibration (snd D S) :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback (productPullback D S)
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal))

set_option maxHeartbeats 800000 in
/-- The diagonal cylinder is pointwise coCartesian for every diagram homotopy. -/
theorem productCylinder_cocartesian {K D : SSet.{u}} [D.Quasicategory]
    (g : K ⊗ Δ[1] ⟶ D) (x : (fatOvercategory g) _⦋0⦌) :
    IsCocartesianEdge (projection (snd D Δ[1]) (productDiagram g))
      (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ productCylinder g) := by
  let q := snd D I
  have hq := isCocartesianFibration_productProjection D I
  apply ((isCocartesianFibration_projection hq (productDiagram g) (lift_snd _ _)).2 _).2
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback (productPullback D I)
  have hp : productCylinder g ≫ ParametrizedFatOvercategory.projection q (productDiagram g) ≫
      fst D I = fst (fatOvercategory g) I ≫ fatOvercategoryProjection g :=
    (productCylinder_projection_assoc g (fst D I)).trans (lift_fst _ _)
  change LeanFormalizations.Quasicategories.IsCocartesianEdge (terminal.from D)
    ((lift (SSet.const x) (𝟙 I) ≫ productCylinder g) ≫
      ParametrizedFatOvercategory.projection q (productDiagram g) ≫ fst D I)
  rw [Category.assoc, hp, lift_fst_assoc, SSet.const_comp]
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  let : Quasicategory (⊤_ SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const (terminal.from D) _

/-- In the product correspondence, transport along the given homotopy is the target
restriction of a section of the source restriction. The diagonal cylinder exhibits
this composite as an associated functor of the actual relative overcategory. -/
theorem exists_productTransport {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D)
    (hq : IsCocartesianFibration (snd D (Δ[1] : SSet.{u}))) :
    ∃ (s : fatOvercategory (face K 0 ≫ g) ⟶ fatOvercategory g)
      (r : AssociatedTransport (productDiagram g) (lift_snd _ _)),
      s ≫ productRestriction g 0 = 𝟙 _ ∧
      r.functor = (productEndpointSliceIso g 0).hom ≫ s ≫ productRestriction g 1 ≫
        (productEndpointSliceIso g 1).inv ∧
      r.cylinder = ((productEndpointSliceIso g 0).hom ≫ s) ▷ Δ[1] ≫ productCylinder g := by
  let : InnerFibration (snd D I) :=
    (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq |>.1
  let e := productFiberIso D 0
  let : (correspondenceFiber (snd D I) 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : InnerFibration e.inv := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let : D.Quasicategory := quasicategory_of_innerFibration e.inv
  obtain ⟨s, _, hs, _, _, _⟩ :=
    SSet.exists_coherentSection_of_rlp_monomorphisms (productRestriction_zero_rlp g)
  let e₀ := productEndpointSliceIso g 0
  let t := e₀.hom ≫ s
  refine ⟨s, ⟨t ≫ productRestriction g 1 ≫ (productEndpointSliceIso g 1).inv,
    t ▷ I ≫ productCylinder g, ?_, ?_, ?_, ?_⟩, hs, rfl, rfl⟩
  · rw [Category.assoc, productCylinder_over, whiskerRight_snd]
  · change face _ 0 ≫ (t ▷ I) ≫ productCylinder g = _
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      productCylinder_endpoint]
    change (e₀.hom ≫ s) ≫ productRestriction g 0 ≫ e₀.inv ≫ _ = _
    simp only [Category.assoc, reassoc_of% hs, Iso.hom_inv_id_assoc]
  · change face _ 1 ≫ (t ▷ I) ≫ productCylinder g = _
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      productCylinder_endpoint]
    simp only [Category.assoc]
  · intro x
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact productCylinder_cocartesian g _


/-! The independent cylinder presents the product of the absolute slice and the base. -/

private def forgetColorPairs {S Z : SSet.{u}} (a : Z ⟶ S) (L : SSet.{u}) :
    pairs (Over.mk a) (productOver L S) ≅ Z ⊗ L where
  hom := lift (first _ _) (second _ _ ≫ fst L S)
  inv := pullback.lift (fst Z L) (lift (snd Z L) (fst Z L ≫ a)) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      rfl
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, lift_snd]
      · simp only [Category.assoc, lift_snd, lift_fst_assoc]
        exact pullback.condition
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      exact pullback.lift_fst ..
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      rw [← Category.assoc, show _ ≫ second (Over.mk a) (productOver L S) =
        lift (snd Z L) (fst Z L ≫ a) from pullback.lift_snd .., lift_fst]

@[reassoc]
private theorem forgetColorPairs_inv_first {S Z : SSet.{u}} (a : Z ⟶ S) (L : SSet.{u}) :
    (forgetColorPairs a L).inv ≫ first (Over.mk a) (productOver L S) = fst Z L :=
  pullback.lift_fst ..

@[reassoc]
private theorem forgetColorPairs_inv_second {S Z : SSet.{u}} (a : Z ⟶ S) (L : SSet.{u}) :
    (forgetColorPairs a L).inv ≫ second (Over.mk a) (productOver L S) =
      lift (snd Z L) (fst Z L ≫ a) :=
  pullback.lift_snd ..

private theorem independentCone_bijective {K D Z : SSet.{u}} (a : Z ⟶ I) (g : K ⊗ I ⟶ D) :
    Function.Bijective (independentCone a g) := by
  let L := K ⊗ I
  let X := Over.mk a
  let Y := productOver L I
  let e := forgetColorPairs a L
  constructor
  · intro x y h
    have hh := congrArg (fun f : ParametrizedFatOvercategory.Extensions a productQ
      (independentDiagram g) (lift_snd _ _) ↦ f.val.left ≫ fst D I) h
    change lift (forgetColor a L ≫ (fatOvercategoryHomEquiv g Z x).val) _ ≫ fst D I =
      lift (forgetColor a L ≫ (fatOvercategoryHomEquiv g Z y).val) _ ≫ fst D I at hh
    rw [lift_fst, lift_fst] at hh
    apply (fatOvercategoryHomEquiv g Z).injective
    apply Subtype.ext
    apply fatJoin.hom_ext
    · have he := congrArg (inl (Over.mk a) (productOver L I) ≫ ·) hh
      rw [forgetColor_inl_assoc, forgetColor_inl_assoc] at he
      exact he
    · have he := congrArg (middle (Over.mk a) (productOver L I) ≫ ·) hh
      rw [forgetColor_middle_assoc, forgetColor_middle_assoc] at he
      change e.hom ▷ I ≫ fatJoinCylinder Z L ≫ _ = e.hom ▷ I ≫ fatJoinCylinder Z L ≫ _ at he
      have : IsIso (e.hom ▷ I) := (whiskerRightIso e I).isIso_hom
      exact (cancel_epi (e.hom ▷ I)).1 he
    · exact (fatOvercategoryHomEquiv g Z x).property.trans
        (fatOvercategoryHomEquiv g Z y).property.symm
  · intro d
    let w := d.val.left ≫ fst D I
    have hr : inr X Y ≫ w = fst L I ≫ g := by
      change inr X Y ≫ d.val.left ≫ fst D I = _
      rw [← Category.assoc]
      have h := congrArg Over.Hom.left d.property
      change inr X Y ≫ d.val.left = independentDiagram g at h
      rw [h, lift_fst]
    let c : (Z ⊗ L) ⊗ I ⟶ D := e.inv ▷ I ≫ middle X Y ≫ w
    have h₀ : SSet.ι₀ ≫ c = fst Z L ≫ inl X Y ≫ w := by
      rw [SSet.ι₀_comp_assoc, ι₀_middle_assoc, forgetColorPairs_inv_first_assoc]
    have h₁ : SSet.ι₁ ≫ c = snd Z L ≫ g := by
      rw [SSet.ι₁_comp_assoc, ι₁_middle_assoc, hr, forgetColorPairs_inv_second_assoc, lift_fst_assoc]
    let cone : fatJoin Z L ⟶ D := fatJoin.desc (inl X Y ≫ w) c g h₀ h₁
    let x := (fatOvercategoryHomEquiv g Z).symm
      ⟨cone, fatJoin.inr_desc ..⟩
    have hx : (fatOvercategoryHomEquiv g Z x).val = cone := by
      simp only [x, Equiv.apply_symm_apply]
    have hcone : forgetColor a L ≫ cone = w := by
      apply RelativeFatJoin.hom_ext
      · rw [forgetColor_inl_assoc]
        exact fatJoin.inl_desc ..
      · rw [forgetColor_middle_assoc]
        rw [show fatJoinCylinder Z L ≫ cone = c from fatJoin.cylinder_desc ..]
        change e.hom ▷ I ≫ e.inv ▷ I ≫ middle X Y ≫ w = _
        rw [← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]
      · rw [forgetColor_inr_assoc, show fatJoinInr Z L ≫ cone = g from fatJoin.inr_desc .., hr]
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · change lift (forgetColor a L ≫ (fatOvercategoryHomEquiv g Z x).val) _ ≫ fst D I = w
      rw [lift_fst, hx, hcone]
    · exact (Over.w d.val).symm

private theorem independentConeOver_isIso {K D : SSet.{u}} (g : K ⊗ I ⟶ D) :
    IsIso (independentConeOver g) := by
  apply isIso_of_yoneda_map_bijective
  intro A
  let a := A.hom
  let T := fatOvercategory g
  let f (x : A ⟶ productOver T I) : A.left ⟶ T := x.left ≫ fst T I
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Over.OverMorphism.ext
      exact CartesianMonoidalCategory.hom_ext _ _ h ((Over.w x).trans (Over.w y).symm)
    · intro x
      exact ⟨Over.homMk (lift x a) (lift_snd _ _), lift_fst _ _⟩
  let e := homEquiv a productQ (independentDiagram g) (lift_snd _ _)
  have h (x : A ⟶ productOver T I) :
      (e (x ≫ independentConeOver g)).val = (independentCone a g (f x)).val := by
    change (homEquiv a _ _ _ ((show Over.mk a ⟶ productOver T I from x) ≫ _)).val = _
    rw [homEquiv_precomp, independentConeOver, Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · change (mapProbe x).left ≫ lift
        (forgetColor (snd T I) (K ⊗ I) ≫ (fatOvercategoryHomEquiv g _ (fst T I)).val) _ ≫ fst D I =
        lift (forgetColor a (K ⊗ I) ≫ (fatOvercategoryHomEquiv g _ (f x)).val) _ ≫ fst D I
      rw [lift_fst, lift_fst, forgetColor_probe_assoc]
      exact congrArg (forgetColor a (K ⊗ I) ≫ ·)
        (fatOvercategoryHomEquiv_naturality g x.left (fst T I)).symm
    · exact (Over.w (_ ≫ (independentCone _ g _).val)).trans
        (Over.w (independentCone a g (f x)).val).symm
  have hh : (fun x : A ⟶ productOver T I ↦ x ≫ independentConeOver g) =
      e.symm ∘ independentCone a g ∘ f := by
    funext x
    apply e.injective
    apply Subtype.ext
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h x
  rw [hh]
  exact e.symm.bijective.comp ((independentCone_bijective a g).comp hf)

/-- The actual relative slice of the independent diagram is the absolute slice
of the homotopy times the correspondence interval. -/
def independentConeIso {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    fatOvercategory g ⊗ Δ[1] ≅
      ParametrizedFatOvercategory.obj (snd D Δ[1]) (independentDiagram g) :=
  let : IsIso (independentConeOver g) := independentConeOver_isIso g
  (Over.forget (Δ[1] : SSet.{u})).mapIso (asIso (independentConeOver g))

/-- The forward map of the product identification is the map used in the
literal diagonal comparison. -/
@[simp]
theorem independentConeIso_hom {K D : SSet.{u}} (g : K ⊗ Δ[1] ⟶ D) :
    (independentConeIso g).hom = independentConeMap g := by
  unfold independentConeIso independentConeMap
  rfl

end

end HigherToposTheory.CocartesianParametrizedOvercategories
