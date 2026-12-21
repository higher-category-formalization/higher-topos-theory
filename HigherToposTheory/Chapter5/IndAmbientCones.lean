module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
public import HigherToposTheory.Chapter1.SimplicialCones
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
public import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import LeanFormalizations.Quasicategories.InitialObjects

/-!
# Simplicial cones and comma diagrams under universe lift

The comparisons use the join isomorphisms at the pinned shared revision.
They identify the actual evaluation on the comma simplicial set.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift uliftStdIso
  uliftJoinIso uliftJoinIso_inr uliftJoinIso_naturality uliftJoinStdIso uliftJoinStdIso_inl
  IsInitial isInitial_iff_boundary boundaryFirstVertex joinExtensions uliftJoinExtensionsIso
  uliftJoinExtensionsEquiv)
open scoped CategoryTheory.Prod Simplicial

universe u w s

namespace HigherToposTheory.IndAmbient

noncomputable section

open PointwiseKanExtension FullInclusionKanExtension

/-- The degreewise universe lift. -/
abbrev lift : SSet.{u} ⥤ SSet.{max u w} := SSet.uliftFunctor.{w, u}

/-- Degreewise smallness retains its original universe under simplicial lift. -/
theorem small_lift (K : SSet.{u}) [FunctorToTypes.Small.{s} K] :
    FunctorToTypes.Small.{s} (lift.{u, w}.obj K) :=
  fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective

/-- Lift a given cone, keeping its shape and the standard point at its apex. -/
@[expose] def liftCone {K B : SSet.{u}} (c : simplicialRightCone K ⟶ B) :
    simplicialRightCone (lift.{u, w}.obj K) ⟶ lift.{u, w}.obj B :=
  (uliftJoinStdIso.{u, w} K ⦋0⦌).inv ≫ lift.map c

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem liftCone_diagram {K B : SSet.{u}} (c : simplicialRightCone K ⟶ B) :
    simplicialRightConeDiagram.app (lift.{u, w}.obj K) ≫ liftCone.{u, w} c =
      lift.map (simplicialRightConeDiagram.app K ≫ c) := by
  change _ ≫ (uliftJoinStdIso.{u, w} K ⦋0⦌).inv ≫ lift.map c = lift.map (_ ≫ c)
  have h : lift.{u, w}.map (simplicialRightConeDiagram.app K) ≫
      (uliftJoinStdIso.{u, w} K ⦋0⦌).hom =
      simplicialRightConeDiagram.app (lift.{u, w}.obj K) :=
    uliftJoinStdIso_inl K ⦋0⦌
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem liftJoinStdIso_inr (K : SSet.{u}) (d : SimplexCategory) :
    lift.{u, w}.map (simplicialJoinInr K (stdSimplex.obj d)) ≫
        (uliftJoinStdIso.{u, w} K d).hom =
      (uliftStdIso.{u, w} d).hom ≫ simplicialJoinInr (lift.{u, w}.obj K) (stdSimplex.obj d) := by
  have h : lift.{u, w}.map (simplicialJoinInr K (stdSimplex.obj d)) ≫
      (uliftJoinIso.{u, w} K (stdSimplex.obj d)).hom = _ :=
    uliftJoinIso_inr K (stdSimplex.obj d)
  rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc, h]
  exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso d).hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem liftCone_point {K B : SSet.{u}} (c : simplicialRightCone K ⟶ B) :
    simplicialJoinInr (lift.{u, w}.obj K) Δ[0] ≫ liftCone.{u, w} c =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫ lift.map (simplicialJoinInr K Δ[0] ≫ c) := by
  unfold liftCone
  apply (cancel_epi (uliftStdIso.{u, w} ⦋0⦌).hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← liftJoinStdIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc, Functor.map_comp]

@[simp]
theorem lift_const {B : SSet.{u}} (x : B _⦋0⦌) :
    (uliftStdIso.{u, w} ⦋0⦌).inv ≫ lift.{u, w}.map (SSet.const x : Δ[0] ⟶ B) =
      SSet.const (ULift.up x) := by
  apply SSet.yonedaEquiv.injective
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem liftCone_naturality {K L B : SSet.{u}} (a : K ⟶ L) (c : simplicialRightCone L ⟶ B) :
    simplicialJoinBifunctor.map (lift.{u, w}.map a ×ₘ 𝟙 Δ[0]) ≫ liftCone.{u, w} c =
      liftCone.{u, w} (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Δ[0]) ≫ c) := by
  have hn : lift.{u, w}.map (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Δ[0])) ≫
      (uliftJoinStdIso.{u, w} L ⦋0⦌).hom =
      (uliftJoinStdIso.{u, w} K ⦋0⦌).hom ≫
        simplicialJoinBifunctor.map (lift.{u, w}.map a ×ₘ 𝟙 Δ[0]) := by
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have h : lift.{u, w}.map (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Δ[0])) ≫
        (uliftJoinIso.{u, w} L Δ[0]).hom = _ :=
      uliftJoinIso_naturality.{u, w} a (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc, h, Category.assoc, Category.assoc]
    apply congrArg ((uliftJoinIso.{u, w} K Δ[0]).hom ≫ ·)
    change simplicialJoinBifunctor.map (lift.{u,w}.map a ×ₘ lift.map (𝟙 Δ[0])) ≫
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u,w} ⦋0⦌).hom) =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u,w} ⦋0⦌).hom) ≫
        simplicialJoinBifunctor.map (lift.map a ×ₘ 𝟙 Δ[0])
    simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    rw [show lift.{u,w}.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from lift.map_id _, Category.id_comp]
  have h : simplicialJoinBifunctor.map (lift.{u, w}.map a ×ₘ 𝟙 Δ[0]) ≫
      (uliftJoinStdIso.{u, w} L ⦋0⦌).inv =
      (uliftJoinStdIso.{u, w} K ⦋0⦌).inv ≫
        lift.{u, w}.map (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Δ[0])) := by
    apply (cancel_mono (uliftJoinStdIso.{u, w} L ⦋0⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      hn, Iso.inv_hom_id_assoc]
  rw [liftCone, liftCone, ← Category.assoc, h, Category.assoc, Functor.map_comp]

private def liftBoundaryIso (n : ℕ) :
    lift.{u, w}.obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{max u w}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem isInitial_lift_iff {X : SSet.{u}} (x : X _⦋0⦌) :
    IsInitial (lift.{u, w}.obj X) (ULift.up x) ↔ IsInitial X x := by
  rw [isInitial_iff_boundary, isInitial_iff_boundary]
  let ff := fullyFaithfulSSetULift.{u, w}
  constructor
  · intro h n f hf
    let b := liftBoundaryIso.{u, w} (n + 1)
    let d := uliftStdIso.{u, w} ⦋n + 1⦌
    have hi : b.hom ≫ (boundary (n + 1)).ι =
        lift.{u, w}.map (boundary (n + 1)).ι ≫ d.hom := rfl
    have hv : (b.inv ≫ lift.{u, w}.map f).app (op ⦋0⦌) (boundaryFirstVertex n) =
        ULift.up x := congrArg ULift.up hf
    obtain ⟨g, hg⟩ := h n _ hv
    refine ⟨ff.preimage (d.hom ≫ g), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← hi,
      Category.assoc, hg, Iso.hom_inv_id_assoc]
  · intro h n f hf
    let b := liftBoundaryIso.{u, w} (n + 1)
    let d := uliftStdIso.{u, w} ⦋n + 1⦌
    let f' := ff.preimage (b.hom ≫ f)
    have hv := congrArg (fun m : lift.{u, w}.obj (∂Δ[n + 1] : SSet.{u}) ⟶
        lift.{u, w}.obj X ↦ m.app (op ⦋0⦌) (ULift.up (boundaryFirstVertex.{u} n)))
      (ff.map_preimage (b.hom ≫ f))
    change ULift.up (f'.app (op ⦋0⦌) (boundaryFirstVertex n)) =
      f.app (op ⦋0⦌) (boundaryFirstVertex n) at hv
    rw [hf] at hv
    obtain ⟨g, hg⟩ := h n f' (ULift.up.inj hv)
    refine ⟨d.inv ≫ lift.map g, (cancel_epi b.hom).1 ?_⟩
    have hi : b.hom ≫ (boundary (n + 1)).ι =
        lift.{u, w}.map (boundary (n + 1)).ι ≫ d.hom := rfl
    rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
    exact ff.map_preimage _

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_iff_shared {K B : SSet.{u}} (p : K ⟶ B)
    (c : simplicialRightCone K ⟶ B) (hc : simplicialRightConeDiagram.app K ≫ c = p) :
    IsColimitDiagram c ↔ IsInitial (joinExtensions p) (Under.homMk c hc) := by
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  have hx : (simplicialUndercategoryVertexEquiv p x).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hs : (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) x = Under.homMk c hc := by
    apply Under.UnderMorphism.ext
    exact (sharedUndercategoryVertex_right p x).trans hx
  calc
    IsColimitDiagram c ↔ IsInfinityColimit p x := hx ▸
      (isInfinityColimit_iff_isColimitDiagram p x).symm
    _ ↔ _ := by
      rw [isInfinityColimit_iff_isColimitCocone]
      change IsInitial _ _ ↔ _
      rw [hs]

set_option backward.isDefEq.respectTransparency false in
/-- The supplied cocone is colimiting exactly when its universe lift is colimiting. -/
theorem isColimitDiagram_liftCone_iff {K B : SSet.{u}} (c : simplicialRightCone K ⟶ B) :
    IsColimitDiagram (liftCone.{u, w} c) ↔ IsColimitDiagram c := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let x : (joinExtensions p) _⦋0⦌ := Under.homMk c rfl
  let e := uliftJoinExtensionsIso.{u, w} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk (liftCone.{u, w} c) (liftCone_diagram c) : (joinExtensions (lift.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    simp only [e, uliftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change liftCone.{u, w} c ≫ 𝟙 _ = liftCone.{u, w} c
    exact Category.comp_id _
  rw [isColimitDiagram_iff_shared _ _ (liftCone_diagram c),
    isColimitDiagram_iff_shared p c rfl, ← he, ← isInitial_iff_of_iso]
  exact isInitial_lift_iff x

set_option backward.isDefEq.respectTransparency false in
/-- The lift of a comma index maps to the actual comma index of the lifted map. -/
def liftComma {A B : SSet.{u}} (i : A ⟶ B) (x : B _⦋0⦌) :
    lift.{u, w}.obj (relativeLink i (SSet.const x : Δ[0] ⟶ B)) ⟶
      relativeLink (lift.{u, w}.map i) (SSet.const (ULift.up x) : Δ[0] ⟶ _) :=
  linkMapFromCone (lift.map (linkProjection i (SSet.const x)))
    (liftCone.{u, w} (linkEvaluation i (SSet.const x)))
    (by
      change simplicialRightConeDiagram.app _ ≫ _ = _
      rw [liftCone_diagram]
      have h := linkEvaluation_inl i (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B)
      change simplicialRightConeDiagram.app _ ≫ _ = _ at h
      rw [h, Functor.map_comp])
    (by rw [liftCone_point, linkEvaluation_inr, lift_const])

@[reassoc]
theorem liftComma_projection {A B : SSet.{u}} (i : A ⟶ B) (x : B _⦋0⦌) :
    liftComma.{u, w} i x ≫ linkProjection (lift.{u, w}.map i) (SSet.const (ULift.up x) : Δ[0] ⟶ _) =
      lift.map (linkProjection i (SSet.const x : Δ[0] ⟶ B)) :=
  linkMapFromCone_projection ..

@[reassoc]
theorem liftComma_evaluation {A B : SSet.{u}} (i : A ⟶ B) (x : B _⦋0⦌) :
    simplicialJoinBifunctor.map (liftComma.{u, w} i x ×ₘ 𝟙 Δ[0]) ≫
      linkEvaluation (lift.{u, w}.map i) (SSet.const (ULift.up x)) =
        liftCone.{u, w} (linkEvaluation i (SSet.const x)) :=
  linkMapFromCone_evaluation ..

set_option backward.isDefEq.respectTransparency false in
private theorem liftComma_probe_bijective {A B : SSet.{u}} (i : A ⟶ B) (x : B _⦋0⦌)
    (T : SSet.{u}) : Function.Bijective
      (fun a : T ⟶ relativeLink i (SSet.const x) ↦ lift.{u, w}.map a ≫ liftComma.{u, w} i x) := by
  let F := lift.{u, w}
  let ff := fullyFaithfulSSetULift.{u, w}
  let z : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
  let z' : (Δ[0] : SSet.{max u w}) ⟶ F.obj B := SSet.const (ULift.up x)
  let j := linkProjection i z
  let j' := linkProjection (F.map i) z'
  let c := linkEvaluation i z
  let c' := linkEvaluation (F.map i) z'
  let m := liftComma.{u, w} i x
  have hp (a : T ⟶ relativeLink i z) : (F.map a ≫ m) ≫ j' = F.map (a ≫ j) := by
    rw [Category.assoc, liftComma_projection, Functor.map_comp]
  have he (a : T ⟶ relativeLink i z) :
      simplicialJoinBifunctor.map ((F.map a ≫ m) ×ₘ 𝟙 Δ[0]) ≫ c' =
        liftCone.{u, w} (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Δ[0]) ≫ c) := by
    have hm : (F.map a ≫ m) ×ₘ 𝟙 Δ[0] =
        (F.map a ×ₘ 𝟙 Δ[0]) ≫ (m ×ₘ 𝟙 Δ[0]) := by rw [prod_comp, Category.comp_id]
    rw [hm, Functor.map_comp, Category.assoc, liftComma_evaluation, liftCone_naturality]
  refine ⟨?_, ?_⟩
  · intro a b hab
    change F.map a ≫ m = F.map b ≫ m at hab
    apply linkMap_ext
    · apply ff.map_injective
      rw [← hp, ← hp, hab]
    · apply ff.map_injective
      apply (cancel_epi (uliftJoinStdIso.{u, w} T ⦋0⦌).inv).1
      change liftCone.{u, w} _ = liftCone.{u, w} _
      rw [← he, ← he, hab]
  · intro b
    let a := ff.preimage (b ≫ j')
    let q' := simplicialJoinBifunctor.map (b ×ₘ 𝟙 Δ[0]) ≫ c'
    let e := uliftJoinStdIso.{u, w} T ⦋0⦌
    let q := ff.preimage (e.hom ≫ q')
    have hq : liftCone.{u, w} q = q' := by
      change e.inv ≫ F.map q = _
      rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    have h₀ : simplicialJoinInl T Δ[0] ≫ q = a ≫ i := by
      apply ff.map_injective
      change F.map (simplicialRightConeDiagram.app T ≫ q) = _
      rw [← liftCone_diagram, hq, Functor.map_comp, ff.map_preimage]
      change simplicialJoinInl (F.obj T) Δ[0] ≫
        simplicialJoinBifunctor.map (b ×ₘ 𝟙 Δ[0]) ≫ c' = _
      have hi : simplicialJoinInl (relativeLink (F.map i) z') Δ[0] ≫ c' = j' ≫ F.map i :=
        linkEvaluation_inl (F.map i) z'
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hi, Category.assoc]
    have h₁ : simplicialJoinInr T Δ[0] ≫ q = z := by
      apply ff.map_injective
      apply (cancel_epi (uliftStdIso.{u, w} ⦋0⦌).inv).1
      rw [← liftCone_point, hq, lift_const]
      dsimp only [q']
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
    let k := linkMapFromCone a q h₀ h₁
    refine ⟨k, linkMap_ext ?_ ?_⟩
    · rw [hp, linkMapFromCone_projection, ff.map_preimage]
    · change simplicialJoinBifunctor.map ((F.map k ≫ m) ×ₘ 𝟙 Δ[0]) ≫ c' = q'
      rw [he, linkMapFromCone_evaluation, hq]

set_option backward.isDefEq.respectTransparency false in
/-- The comma comparison is a simplicial isomorphism. -/
theorem isIso_liftComma {A B : SSet.{u}} (i : A ⟶ B) (x : B _⦋0⦌) :
    IsIso (liftComma.{u, w} i x) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  let ff := fullyFaithfulSSetULift.{u, w}
  let e := uliftStdIso.{u, w} d.unop
  let m := liftComma.{u, w} i x
  let K := relativeLink i (SSet.const x : Δ[0] ⟶ B)
  let K' := relativeLink (lift.{u, w}.map i) (SSet.const (ULift.up x) : Δ[0] ⟶ _)
  let L : (SSet.stdSimplex.obj d.unop ⟶ lift.{u, w}.obj K) ≃
      (SSet.stdSimplex.obj d.unop ⟶ K) :=
    (Iso.homCongr e (Iso.refl (lift.{u, w}.obj K))).symm.trans ff.homEquiv.symm
  let R : (lift.{u, w}.obj (SSet.stdSimplex.obj d.unop) ⟶ K') ≃
      (SSet.stdSimplex.obj d.unop ⟶ K') := Iso.homCongr e (Iso.refl K')
  let E : (lift.{u, w}.obj K).obj d ≃ (SSet.stdSimplex.obj d.unop ⟶ K) :=
    SSet.yonedaEquiv.symm.trans L
  have h (a : (lift.{u, w}.obj K).obj d) :
      SSet.yonedaEquiv (R (lift.{u, w}.map (E a) ≫ m)) = m.app d a := by
    have hw : (Iso.homCongr e (Iso.refl (lift.{u, w}.obj K)))
        (ff.homEquiv (E a)) = SSet.yonedaEquiv.symm a := by
      simp [E, L]
    change (e.inv ≫ lift.{u, w}.map (E a)) ≫ 𝟙 _ = _ at hw
    rw [Category.comp_id] at hw
    change SSet.yonedaEquiv ((e.inv ≫ (lift.{u, w}.map (E a) ≫ m)) ≫ 𝟙 _) = _
    rw [Category.comp_id, ← Category.assoc, hw, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change Function.Bijective (fun a ↦ m.app d a)
  rw [← funext h]
  exact SSet.yonedaEquiv.bijective.comp (R.bijective.comp
    ((liftComma_probe_bijective.{u, w} i x _).comp E.bijective))

/-- A shape small in the original universe admits a representative there.
The lift goes directly to the common ambient. -/
def shrinkLiftIso (K : SSet.{max u w}) [FunctorToTypes.Small.{u} K] :
    lift.{u,w}.obj (FunctorToTypes.shrink.{u} K) ≅ K :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (equivShrink (K.obj d)).symm).toIso)
    (by
      intro d e f
      ext x
      exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)

set_option backward.isDefEq.respectTransparency false in
/-- A cone on a lifted shape with values in a lifted category descends in full,
including its apex and its mixed simplices. -/
@[expose] def descendCone {J B : SSet.{u}} (c : simplicialRightCone (lift.{u,w}.obj J) ⟶ lift.{u,w}.obj B) :
    simplicialRightCone J ⟶ B :=
  (fullyFaithfulSSetULift.{u,w}).preimage ((uliftJoinStdIso.{u,w} J ⦋0⦌).hom ≫ c)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem liftCone_descendCone {J B : SSet.{u}}
    (c : simplicialRightCone (lift.{u,w}.obj J) ⟶ lift.{u,w}.obj B) :
    liftCone.{u,w} (descendCone.{u,w} c) = c := by
  unfold liftCone descendCone
  rw [Functor.FullyFaithful.map_preimage, Iso.inv_hom_id_assoc]


end

end HigherToposTheory.IndAmbient
