module

public import HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
import all HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
public import HigherToposTheory.Chapter3.CartesianFibrationExtension
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import all Mathlib.AlgebraicTopology.ModelCategory.Over
import HigherToposTheory.Chapter3.CartesianEquivalenceSaturation
import HigherToposTheory.Chapter3.LeftCofinalCartesianBaseChange
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import HigherToposTheory.Chapter3.SharpRightAnodyne
import Mathlib.CategoryTheory.Adhesive.Basic
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Base change of the Cartesian model structure

[HTT Proposition 3.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=222)
(April 2017, printed pp. 204–205).

For a monomorphic categorical equivalence, the counit on a naturally marked
Cartesian fibration attaches the marked core of the target first. The remaining
attachment has minimal marking. Both attachments are trivial cofibrations in
the original target slice.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory
  CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

private abbrev core (X : MarkedSSet.{u}) : SSet.{u} := markedCore X

private def coreInclusion (X : MarkedSSet.{u}) : sharp.obj (core X) ⟶ X :=
  (sharpHomEquivMarkedCore _ _).symm (𝟙 _)

private theorem coreInclusion_hom (X : MarkedSSet.{u}) :
    (coreInclusion X).hom = (markedCore X).ι := by
  change 𝟙 _ ≫ _ = _
  simp

private theorem coreInclusion_naturality {A B : MarkedSSet.{u}} (f : A ⟶ B) :
    sharp.map (markedCoreMap f) ≫ coreInclusion B = coreInclusion A ≫ f := by
  apply MarkedSSet.hom_ext
  simpa only [comp_hom, coreInclusion_hom, sharp_map_hom] using markedCoreMap_ι f

private theorem exists_edge_coreInclusion (B : MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ B.obj) (he : e ∈ B.marked) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ core B, d ≫ (coreInclusion B).hom = e := by
  refine ⟨SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv e,
    (edge_mem_markedCore_iff B _).2 (by simpa using he)⟩, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, coreInclusion_hom]
  rfl

private instance isIso_markedCore_sharp_ι (S : SSet.{u}) :
    IsIso (markedCore (sharp.obj S)).ι := by
  let k : sharp.obj S ⟶ sharp.obj S := 𝟙 _
  let s := (sharpHomEquivMarkedCore S (sharp.obj S)) k
  have hs : s ≫ (markedCore (sharp.obj S)).ι = 𝟙 S := rfl
  exact ⟨⟨s, (cancel_mono (markedCore (sharp.obj S)).ι).1 (by simp [Category.assoc, hs]), hs⟩⟩

private theorem isPushout_over {S : SSet.{u}} {A B C D : MarkedSSetOver S}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout f.left g.left i.left j.left) : IsPushout f g i j := by
  exact IsPushout.of_map (Over.forget _) (Over.OverMorphism.ext h.w) h

private theorem cartesianEquivalence_flat_of_categorical {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    {A B : Over S} (f : A ⟶ B) [Mono f.left] (hf : categoricalEquivalences f.left) :
    IsCartesianEquivalence ((flatOver S).map f) := by
  let : ModelCategory (Over S) := joyalSliceModel S
  have h : trivialCofibrations (Over S) f := by
    refine ⟨?_, ?_⟩
    · exact (joyalSlice_cofibrations f).2 inferInstance
    · exact (joyalSlice_weakEquivalences f).2 hf
  have hw := (isQuillenAdjunction_flatOver hC hW).map_trivialCofibration f h
  have he := hw.2
  rw [hW] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
private theorem cartesianEquivalence_of_core_attachment {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    {A B : MarkedSSetOver S} (f : A ⟶ B) [Mono f.left.hom]
    (hTotal : categoricalEquivalences f.left.hom)
    (hCore : categoricalEquivalences (markedCoreMap f.left))
    (hPullback : IsPullback (markedCoreMap f.left) (markedCore A.left).ι
      (markedCore B.left).ι f.left.hom) :
    IsCartesianEquivalence f := by
  let a := coreInclusion A.left
  let b := coreInclusion B.left
  let c := sharp.map (markedCoreMap f.left)
  let V : MarkedSSetOver S := Over.mk (a ≫ A.hom)
  let U : MarkedSSetOver S := Over.mk (b ≫ B.hom)
  let x : V ⟶ A := Over.homMk a rfl
  let y : U ⟶ B := Over.homMk b rfl
  let g : V ⟶ U := Over.homMk c (by
    change c ≫ (b ≫ B.hom) = a ≫ A.hom
    rw [← Category.assoc, show c ≫ b = a ≫ f.left from coreInclusion_naturality f.left,
      Category.assoc, Over.w f])
  let P := pushout x g
  let m : A ⟶ P := pushout.inl x g
  let n : U ⟶ P := pushout.inr x g
  have sq : IsPushout x g m n := IsPushout.of_hasPushout _ _
  have comm : x ≫ f = g ≫ y := by
    apply Over.OverMorphism.ext
    exact (coreInclusion_naturality f.left).symm
  let k : P ⟶ B := sq.desc f y comm
  have hmk : m ≫ k = f := sq.inl_desc _ _ _
  have hnk : n ≫ k = y := sq.inr_desc _ _ _
  have hx : cofibrationsOver S x := (cofibrations_iff _).2 (by
    change Mono a.hom
    rw [coreInclusion_hom]
    infer_instance)
  have hcMono : Mono (markedCoreMap f.left) := by
    apply mono_of_mono_fac (markedCoreMap_ι f.left)
  have hRight : rightAnodyneExtensions (markedCoreMap f.left) := by
    intro I J p hp
    have hpCart : IsCartesianFibration p := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
      ((isRightFibration_iff_rightFibrations p).2 hp)).1
    exact IsCartesianFibration.categoricalFibrations_of_arbitrary_base hpCart _ ⟨hcMono, hCore⟩
  have hm : IsCartesianEquivalence m := isCartesianEquivalence_of_isPushout_of_cofibration sq hx
    (isCartesianEquivalence_of_markedAnodyne g (markedAnodyne_sharp_map_of_rightAnodyne hRight))
  have sqUnderlying := sq.map (Over.forget (sharp.obj S) ⋙ forget)
  change IsPushout a.hom (markedCoreMap f.left) m.left.hom n.left.hom at sqUnderlying
  let : Mono a.hom := by dsimp only [a]; rw [coreInclusion_hom]; infer_instance
  have hmTotal : categoricalEquivalences m.left.hom :=
    categoricalEquivalences_of_isPushout_of_mono sqUnderlying.flip hCore
  have hPullback' : IsPullback a.hom (markedCoreMap f.left) f.left.hom b.hom := by
    dsimp only [a, b]
    rw [coreInclusion_hom, coreInclusion_hom]
    exact hPullback.flip
  have hbMono : Mono b.hom := by rw [coreInclusion_hom]; infer_instance
  have hkEq : sqUnderlying.desc f.left.hom b.hom hPullback'.w = k.left.hom := by
    apply sqUnderlying.hom_ext
    · rw [sqUnderlying.inl_desc]
      exact (congrArg (fun i : A ⟶ B ↦ i.left.hom) hmk).symm
    · rw [sqUnderlying.inr_desc]
      exact (congrArg (fun i : U ⟶ B ↦ i.left.hom) hnk).symm
  let : Mono k.left.hom := hkEq ▸ IsPushout.desc_mono_of_isPullback sqUnderlying hPullback'
  have hkTotal : categoricalEquivalences k.left.hom := by
    apply categoricalEquivalences.of_precomp _ _ hmTotal
    change categoricalEquivalences (m ≫ k).left.hom
    rwa [hmk]
  let j := (flatOver S).map ((forgetOver S).map k)
  let p := (flatOverAdjunction S).counit.app P
  let q := (flatOverAdjunction S).counit.app B
  have hkPush : IsPushout p j k q := by
    apply isPushout_over
    apply isPushout_of_isPushout_hom
    · change IsPushout (𝟙 P.left.obj) k.left.hom k.left.hom (𝟙 B.left.obj)
      exact IsPushout.of_id_fst
    · intro e he
      obtain ⟨d, hd⟩ := exists_edge_coreInclusion B.left e he
      refine Or.inl ⟨d ≫ n.left.hom, n.left.map_mem trivial, ?_⟩
      rw [Category.assoc]
      exact (congrArg (fun i : U ⟶ B ↦ d ≫ i.left.hom) hnk).trans hd
  have hp : cofibrationsOver S p := (cofibrations_iff _).2 (by
    change Mono p.left.hom
    dsimp only [p]
    rw [flatOverAdjunction_counit_hom]
    apply (monomorphisms SSet.{u}).id_mem)
  let : Mono ((forgetOver S).map k).left := ‹Mono k.left.hom›
  have hj : IsCartesianEquivalence j := cartesianEquivalence_flat_of_categorical hC hW _ hkTotal
  exact hmk ▸ (cartesianEquivalences S).comp_mem _ _ hm
    (isCartesianEquivalence_of_isPushout_of_cofibration hkPush hp hj)


set_option backward.isDefEq.respectTransparency false in
private theorem cartesianEquivalence_postcompose {S T : SSet.{u}} {i : S ⟶ T}
    {A B : MarkedSSetOver S} {f : A ⟶ B} (hf : IsCartesianEquivalence f) :
    IsCartesianEquivalence ((Over.map (sharp.map i)).map f) := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Z p hp
  let b := pullback.snd p i
  let pb := IsPullback.of_hasPullback p i
  let hb := isCartesianFibration_of_isPullback pb hp
  let Y := MarkedSSetOver.mk (natural p hp) p
  let Y' := MarkedSSetOver.mk (natural b hb) b
  let hpull : IsPullback (naturalBaseChangeMap pb hp) Y'.hom Y.hom (sharp.map i) :=
    isPullback_naturalHom_of_isPullback pb hp
  let F := Over.map (sharp.map i)
  let eA := sharpMapOverPullbackIso (g := i) (Y := Y) (B := Y') A hpull
  let eB := sharpMapOverPullbackIso (g := i) (Y := Y) (B := Y') B hpull
  let pre := sharpMapOverPrecomp (F.map f) Y
  let pre' := sharpMapOverPrecomp f Y'
  have w : pre ≫ eA.hom = eB.hom ≫ pre' := by
    rw [comp_sharpMapOverPullbackIso_hom]
    apply (sharpMapOverEquiv _ A Y').injective
    apply Subtype.ext
    apply hpull.hom_ext
    · rw [sharpMapOverPullbackEquiv_fst, sharpMapOverEquiv_precomp, Category.assoc]
      have heB : eB.hom = sharpMapOverPullbackEquiv _ B hpull (𝟙 _) := by
        rw [← comp_sharpMapOverPullbackIso_hom B hpull, Category.id_comp]
      rw [heB, sharpMapOverPullbackEquiv_fst]
      dsimp only [pre]
      rw [← Category.id_comp (sharpMapOverPrecomp (F.map f) Y), sharpMapOverEquiv_precomp]
      rfl
    · exact ((sharpMapOverEquiv _ A Y') _).2.trans
        ((sharpMapOverEquiv _ A Y') _).2.symm
  let : (sharpMapOver A Y' : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural _ hb).1
  let : (sharpMapOver B Y' : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural _ hb).1
  let : (sharpMapOver (F.obj A) Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  let : (sharpMapOver (F.obj B) Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  apply hasSimplicialHomotopyInverse_of_iso_square pre' pre eB.inv eA.inv
  · apply (cancel_mono eA.hom).1
    rw [Category.assoc, eA.inv_hom_id, Category.comp_id, Category.assoc, w,
      eB.inv_hom_id_assoc]
  · exact (isCartesianEquivalence_iff_sharpMapOverPrecomp f).1 hf b hb

private theorem markedCoreMap_sharp_categorical {S T : SSet.{u}} {i : S ⟶ T}
    (hi : categoricalEquivalences i) :
    categoricalEquivalences (markedCoreMap (sharp.map i)) := by
  apply categoricalEquivalences.of_postcomp _ (markedCore (sharp.obj T)).ι
    (categoricalEquivalences.of_isIso _)
  rw [markedCoreMap_ι]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hi

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cartesianEquivalence_mono_naturalProjection {S T B A : SSet.{u}}
    [ModelCategory (MarkedSSetOver T)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver T) = cofibrationsOver T)
    (hW : weakEquivalences (MarkedSSetOver T) = cartesianEquivalences T)
    {p : B ⟶ T} {q : A ⟶ S} {f : A ⟶ B} {i : S ⟶ T} [Mono i]
    (hp : IsCartesianFibration p) (hi : SimplicialMap.IsCategoricalEquivalence i)
    (pb : IsPullback f q p i) :
    IsCartesianEquivalence (Over.homMk (naturalBaseChangeMap pb hp)
      (hom_ext pb.w) : (Over.map (sharp.map i)).obj
        (MarkedSSetOver.mk (natural q (isCartesianFibration_of_isPullback pb hp)) q) ⟶
          MarkedSSetOver.mk (natural p hp) p) := by
  let hq := isCartesianFibration_of_isPullback pb hp
  let k := naturalBaseChangeMap pb hp
  let g := markedCoreMap k
  have isRight := rightFibrations_markedCoreMap (rlp_markedAnodyne_naturalHom hp)
  have isCart : IsCartesianFibration (markedCoreMap (naturalHom p hp)) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      ((isRightFibration_iff_rightFibrations _).2 isRight)).1
  have corePb := isPullback_markedCoreMap (isPullback_naturalHom_of_isPullback pb hp)
  have hCore := (IsCartesianFibration.isCategoricalEquivalence_pullback_fst isCart
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (markedCoreMap_sharp_categorical hi.categoricalEquivalences))).categoricalEquivalences
  have hg : categoricalEquivalences g := by
    dsimp only [g, k]
    rw [← corePb.isoPullback_hom_fst]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hCore
  have corePb' : IsPullback g ((markedCore (natural q hq)).ι ≫ q)
      ((markedCore (natural p hp)).ι ≫ p) i := by
    refine corePb.of_iso (Iso.refl _) (Iso.refl _)
      (asIso (markedCore (sharp.obj S)).ι) (asIso (markedCore (sharp.obj T)).ι)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl) ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp, asIso_hom, markedCoreMap_ι]
      rfl
    · rw [Iso.refl_hom, Category.id_comp, asIso_hom, markedCoreMap_ι]
      rfl
    · exact markedCoreMap_ι (sharp.map i)
  let mix := corePb'.flip.of_right' pb.flip
  have hι : pb.flip.lift ((markedCore (natural q hq)).ι ≫ q)
      (g ≫ (markedCore (natural p hp)).ι) corePb'.flip.w = (markedCore (natural q hq)).ι := by
    apply pb.flip.hom_ext
    · exact pb.flip.lift_fst _ _ _
    · rw [pb.flip.lift_snd]
      exact markedCoreMap_ι k
  have hmixed : IsPullback g (markedCore (natural q hq)).ι (markedCore (natural p hp)).ι f :=
    hι ▸ mix.flip
  let P : MarkedSSetOver T := (Over.map (sharp.map i)).obj (MarkedSSetOver.mk (natural q hq) q)
  let N := MarkedSSetOver.mk (natural p hp) p
  let v : P ⟶ N := Over.homMk k (hom_ext pb.w)
  let : Mono v.left.hom := pb.mono_fst_of_mono
  have hf : categoricalEquivalences f := by
    rw [← pb.isoPullback_hom_fst]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (IsCartesianFibration.isCategoricalEquivalence_pullback_fst hp hi).categoricalEquivalences
  exact cartesianEquivalence_of_core_attachment hC hW v hf hg hmixed

open scoped SSet.modelCategoryQuillen in
set_option backward.isDefEq.respectTransparency false in
private theorem cartesianEquivalence_naturalProjection {S T B A : SSet.{u}}
    {p : B ⟶ T} {q : A ⟶ S} {f : A ⟶ B} {i : S ⟶ T}
    (hp : IsCartesianFibration p) (hi : SimplicialMap.IsCategoricalEquivalence i)
    (pb : IsPullback f q p i) :
    IsCartesianEquivalence (Over.homMk (naturalBaseChangeMap pb hp)
      (hom_ext pb.w) : (Over.map (sharp.map i)).obj
        (MarkedSSetOver.mk (natural q (isCartesianFibration_of_isPullback pb hp)) q) ⟶
          MarkedSSetOver.mk (natural p hp) p) := by
  let fact := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations i
  have hTriv : (monomorphisms SSet.{u}).rlp fact.p := by
    rw [SSet.rlp_monomorphisms]
    exact fact.hp
  let : Mono fact.i := fact.hi
  have hi₁ : SimplicialMap.IsCategoricalEquivalence fact.i := by
    apply (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hTriv).of_postcomp
    rwa [fact.fac]
  let right := IsPullback.of_hasPullback p fact.p
  let hp' := isCartesianFibration_of_isPullback right hp
  have outer : IsPullback f q p (fact.i ≫ fact.p) := fact.fac.symm ▸ pb
  let left := outer.of_right' right
  let A' := MarkedSSetOver.mk (natural q (isCartesianFibration_of_isPullback left hp')) q
  let M := MarkedSSetOver.mk (natural (pullback.snd p fact.p) hp') (pullback.snd p fact.p)
  let N := MarkedSSetOver.mk (natural p hp) p
  let a : (Over.map (sharp.map fact.i)).obj A' ⟶ M :=
    Over.homMk (naturalBaseChangeMap left hp') (hom_ext left.w)
  let b : (Over.map (sharp.map fact.p)).obj M ⟶ N :=
    Over.homMk (naturalBaseChangeMap right hp) (hom_ext right.w)
  obtain ⟨M₁, _, hC₁, hW₁, _, _⟩ := exists_cartesianModelCategory fact.Z
  let : ModelCategory (MarkedSSetOver fact.Z) := M₁
  have ha' : IsCartesianEquivalence a :=
    cartesianEquivalence_mono_naturalProjection hC₁ hW₁ hp' hi₁ left
  have hb : IsCartesianEquivalence b := by
    apply isCartesianEquivalence_of_rlp_cofibrationsOver
    apply (rlp_cofibrationsOver_iff b).2
    exact ⟨(monomorphisms SSet.{u}).rlp.of_isPullback right.flip hTriv,
      fun e he ↦ (mem_natural_baseChange_iff right hp e).2 he⟩
  -- Compare the composite with the counit over the original base.
  let C := (Over.map (sharp.map i)).obj
    (MarkedSSetOver.mk (natural q (isCartesianFibration_of_isPullback pb hp)) q)
  let C' := (Over.map (sharp.map fact.p)).obj ((Over.map (sharp.map fact.i)).obj A')
  let e : C ≅ C' := Over.isoMk (Iso.refl _) (by
    apply hom_ext
    change q ≫ fact.i ≫ fact.p = q ≫ i
    rw [fact.fac])
  let c : C ⟶ N := Over.homMk (naturalBaseChangeMap pb hp) (hom_ext pb.w)
  have hc : c = e.hom ≫ (Over.map (sharp.map fact.p)).map a ≫ b := by
    apply Over.OverMorphism.ext
    apply hom_ext
    change f = 𝟙 A ≫ (right.lift f (q ≫ fact.i) outer.w ≫ pullback.fst p fact.p)
    rw [Category.id_comp]
    exact (right.lift_fst f (q ≫ fact.i) outer.w).symm
  rw [show (Over.homMk (naturalBaseChangeMap pb hp) (hom_ext pb.w) : C ⟶ N) = c from rfl, hc]
  apply (cartesianEquivalences T).comp_mem _ _ (isCartesianEquivalence_of_isIso e.hom)
  apply (cartesianEquivalences T).comp_mem _ _ _ hb
  exact cartesianEquivalence_postcompose ha'


/-- The original terminal-map and Cartesian extension tests for fibrancy agree. -/
theorem isFibrant_iff_cartesianFibrant {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hF : fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp)
    (Y : MarkedSSetOver S) : IsFibrant Y ↔ IsCartesianFibrant Y := by
  rw [isFibrant_iff, fibration_iff, hF]
  constructor
  · intro hy A B i hi hw a
    have sq : CommSq a i (terminal.from Y) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    obtain ⟨l⟩ := ((hy i ⟨hi, hw⟩).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left⟩
  · intro hy A B i hi
    constructor
    intro a b _
    obtain ⟨l, hl⟩ := hy i hi.1 hi.2 a
    exact ⟨⟨l, hl, terminal.hom_ext _ _⟩⟩

private theorem isCofibrant_of_cartesianClasses {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (X : MarkedSSetOver S) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC]
  apply (cofibrations_iff _).2
  let F : MarkedSSetOver S ⥤ SSet.{u} := Over.forget _ ⋙ forget
  change Mono (F.map (initial.to X))
  let e := PreservesInitial.iso F
  have h : F.map (initial.to X) = e.hom ≫ initial.to (F.obj X) :=
    (isColimitOfHasInitialOfPreservesColimit F).hom_ext _ _
  rw [h]
  infer_instance

private theorem isQuillenAdjunction_cartesianBaseChange {S T : SSet.{u}}
    (i : S ⟶ T) [ModelCategory (MarkedSSetOver S)] [ModelCategory (MarkedSSetOver T)]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hWS : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hCT : HomotopicalAlgebra.cofibrations (MarkedSSetOver T) = cofibrationsOver T)
    (hWT : weakEquivalences (MarkedSSetOver T) = cartesianEquivalences T) :
    IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map i)) where
  map_cofibration _ _ f hf := by
    rwa [hCT, show cofibrationsOver T ((Over.map (sharp.map i)).map f) ↔
      cofibrationsOver S f from Iff.rfl, ← hCS]
  map_trivialCofibration _ _ f hf := by
    rw [trivialCofibrations, hCT, hWT]
    rw [trivialCofibrations, hCS, hWS] at hf
    exact ⟨hf.1, cartesianEquivalence_postcompose hf.2⟩

private def naturalPullbackIso {S T A B : SSet.{u}} {i : S ⟶ T} {p : B ⟶ T}
    {q : A ⟶ S} {f : A ⟶ B} (pb : IsPullback f q p i) (hp : IsCartesianFibration p) :
    MarkedSSetOver.mk (natural q (isCartesianFibration_of_isPullback pb hp)) q ≅
      (Over.pullback (sharp.map i)).obj (MarkedSSetOver.mk (natural p hp) p) :=
  let h := isPullback_naturalHom_of_isPullback pb hp
  Over.isoMk h.isoPullback h.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
/-- The actual counit at a Cartesian fibrant object is a weak equivalence after
base change along a categorical equivalence. -/
theorem cartesianBaseChange_counit {S T : SSet.{u}} {i : S ⟶ T}
    [ModelCategory (MarkedSSetOver T)]
    (hW : weakEquivalences (MarkedSSetOver T) = cartesianEquivalences T)
    (hF : fibrations (MarkedSSetOver T) = (cofibrationsOver T ⊓ cartesianEquivalences T).rlp)
    (hi : SimplicialMap.IsCategoricalEquivalence i) (Y : MarkedSSetOver T) [IsFibrant Y] :
    WeakEquivalence ((Over.mapPullbackAdj (sharp.map i)).counit.app Y) := by
  let L := Over.map (sharp.map i)
  let R := Over.pullback (sharp.map i)
  let adj := Over.mapPullbackAdj (sharp.map i)
  let W := cartesianEquivalences T
  obtain ⟨B, p, hp, ⟨e⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural Y).1
    ((isFibrant_iff_cartesianFibrant hF Y).1 inferInstance)
  let N := MarkedSSetOver.mk (natural p hp) p
  let pb := IsPullback.of_hasPullback p i
  let j := naturalPullbackIso pb hp
  let f : L.obj (MarkedSSetOver.mk (natural (pullback.snd p i)
      (isCartesianFibration_of_isPullback pb hp)) (pullback.snd p i)) ⟶ N :=
    CategoryTheory.Over.homMk (naturalBaseChangeMap pb hp) (hom_ext pb.w)
  have hj : L.map j.hom ≫ adj.counit.app N = f := by
    apply Over.OverMorphism.ext
    exact (isPullback_naturalHom_of_isPullback pb hp).isoPullback_hom_fst
  have hN : W (adj.counit.app N) := by
    apply W.of_precomp _ _ (isCartesianEquivalence_of_isIso (L.map j.hom))
    rw [hj]
    exact cartesianEquivalence_naturalProjection hp hi pb
  rw [weakEquivalence_iff, hW]
  apply W.of_postcomp _ e.hom (isCartesianEquivalence_of_isIso e.hom)
  have hn : L.map (R.map e.hom) ≫ adj.counit.app N = adj.counit.app Y ≫ e.hom := by
    simpa only [Functor.comp_map, Functor.id_map] using adj.counit.naturality e.hom
  change W (adj.counit.app Y ≫ e.hom)
  rw [← hn]
  exact W.comp_mem _ _ (isCartesianEquivalence_of_isIso _) hN

set_option backward.isDefEq.respectTransparency false in
private theorem cartesianBaseChange_exists_fibrant_image {S T : SSet.{u}} {i : S ⟶ T}
    [ModelCategory (MarkedSSetOver S)] [ModelCategory (MarkedSSetOver T)]
    (hWS : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hFS : fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp)
    (hFT : fibrations (MarkedSSetOver T) = (cofibrationsOver T ⊓ cartesianEquivalences T).rlp)
    (hi : SimplicialMap.IsCategoricalEquivalence i) (X : MarkedSSetOver S) :
    ∃ (Y : MarkedSSetOver T) (_ : IsFibrant Y)
      (f : X ⟶ (Over.pullback (sharp.map i)).obj Y), WeakEquivalence f := by
  let X' := FibrantObject.HoCat.resolutionObj X
  let u := FibrantObject.HoCat.iResolutionObj X
  obtain ⟨A, p, hp, ⟨e⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural X').1
    ((isFibrant_iff_cartesianFibrant hFS X').1 inferInstance)
  obtain ⟨B, q, hq, hqS, a, ha⟩ := hp.exists_extension_of_categoricalEquivalence hi
  let Y := MarkedSSetOver.mk (natural q hq) q
  let j := naturalPullbackIso (IsPullback.of_hasPullback q i) hq
  refine ⟨Y, (isFibrant_iff_cartesianFibrant hFT Y).2 (isCartesianFibrant_natural q hq),
    u ≫ e.hom ≫ a ≫ j.hom, ?_⟩
  rw [weakEquivalence_iff, hWS]
  let W := cartesianEquivalences S
  have hu : W u := by
    change cartesianEquivalences S u
    rw [← hWS]
    exact mem_weakEquivalences _
  exact W.comp_mem _ _ hu (W.comp_mem _ _ (isCartesianEquivalence_of_isIso e.hom)
    (W.comp_mem _ _ ha (isCartesianEquivalence_of_isIso j.hom)))

private theorem quillenCriterion_of_counit_and_fibrant_image
    {C D : Type*} [Category C] [Category D] [ModelCategory C] [ModelCategory D]
    {L : C ⥤ D} {R : D ⥤ C} {adj : L ⊣ R}
    (h : IsQuillenAdjunction adj) (hC : ∀ X : C, IsCofibrant X)
    (hε : ∀ Y : D, IsFibrant Y → WeakEquivalence (adj.counit.app Y))
    (hImage : ∀ X : C, ∃ (Y : D) (_ : IsFibrant Y) (f : X ⟶ R.obj Y), WeakEquivalence f) :
    h.WeakEquivalenceCriterion := by
  let QC := (weakEquivalences C).Q
  let QD := (weakEquivalences D).Q
  have atFibrant (Y : D) [IsFibrant Y] :
      IsIso (h.derivedAdjunction.counit.app (QD.obj Y)) := by
    let f := adj.counit.app Y
    let : IsCofibrant (R.obj Y) := hC _
    let : WeakEquivalence f := hε Y inferInstance
    let : IsIso (QD.map f) := (weakEquivalence_iff_localization_isIso f).1 inferInstance
    let e := h.derivedAdjunction.homEquiv (QC.obj (R.obj Y)) (QD.obj Y)
    have hcomp := h.derived_homEquiv f
    have hmate : adj.homEquiv _ _ f = 𝟙 (R.obj Y) := by
      rw [Adjunction.homEquiv_unit]
      exact adj.right_triangle_components Y
    change e (h.leftComparison.app (R.obj Y) ≫ QD.map f) =
      QC.map (adj.homEquiv _ _ f) ≫ h.rightComparison.app Y at hcomp
    rw [hmate, QC.map_id, Category.id_comp] at hcomp
    have he := congrArg e.symm hcomp
    rw [Equiv.symm_apply_apply] at he
    change _ = (h.derivedAdjunction.homEquiv _ _).symm _ at he
    rw [Adjunction.homEquiv_counit] at he
    exact (isIso_comp_left_iff (h.leftDerived.map (h.rightComparison.app Y)) _).1
      (he ▸ (inferInstance : IsIso (h.leftComparison.app (R.obj Y) ≫ QD.map f)))
  obtain ⟨_, _⟩ := h.rightDerived_full_and_faithful_of_isIso_counit fun Y ↦ atFibrant Y
  let : h.rightDerived.EssSurj := ⟨fun Z ↦ by
    obtain ⟨Y, hY, f, hf⟩ := hImage (QC.objPreimage Z)
    let : IsFibrant Y := hY
    let : IsIso (QC.map f) := (weakEquivalence_iff_localization_isIso f).1 hf
    exact ⟨QD.obj Y, ⟨(asIso (h.rightComparison.app Y)).symm ≪≫
      (asIso (QC.map f)).symm ≪≫ QC.objObjPreimageIso Z⟩⟩⟩
  apply h.right_isEquivalence_iff_criterion.1
  constructor <;> infer_instance

/-- **HTT Proposition 3.3.1.1.** Postcomposition and pullback along a categorical
equivalence of arbitrary simplicial bases give a Quillen equivalence for the
original Cartesian model structures. -/
theorem exists_cartesianSliceBaseChangeQuillenEquivalence {S T : SSet.{u}} (i : S ⟶ T)
    (hi : SimplicialMap.IsCategoricalEquivalence i) :
    ∃ (MS : ModelCategory (MarkedSSetOver S)) (MT : ModelCategory (MarkedSSetOver T)),
      letI := MS
      letI := MT
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      HomotopicalAlgebra.cofibrations (MarkedSSetOver T) = cofibrationsOver T ∧
      weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S ∧
      weakEquivalences (MarkedSSetOver T) = cartesianEquivalences T ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp ∧
      fibrations (MarkedSSetOver T) = (cofibrationsOver T ⊓ cartesianEquivalences T).rlp ∧
      ∃ h : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map i)), h.WeakEquivalenceCriterion := by
  obtain ⟨MS, _, hCS, hWS, hFS, _⟩ := exists_cartesianModelCategory S
  obtain ⟨MT, _, hCT, hWT, hFT, _⟩ := exists_cartesianModelCategory T
  let : ModelCategory (MarkedSSetOver S) := MS
  let : ModelCategory (MarkedSSetOver T) := MT
  let h := isQuillenAdjunction_cartesianBaseChange i hCS hWS hCT hWT
  refine ⟨MS, MT, hCS, hCT, hWS, hWT, hFS, hFT, h, ?_⟩
  apply quillenCriterion_of_counit_and_fibrant_image h (isCofibrant_of_cartesianClasses hCS)
  · intro Y hY
    let : IsFibrant Y := hY
    exact cartesianBaseChange_counit hWT hFT hi Y
  · exact cartesianBaseChange_exists_fibrant_image hWS hFS hFT hi

end

end HigherToposTheory.MarkedSSet
