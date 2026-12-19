module

public import HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter3.CoherentUnstraighteningPullback
import all HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# The strict pointed-spaces comparison is an isomorphism

With the old block and apex fixed, a cone into the opposite Kan
enrichment lifts uniquely along the pointed-space correspondence.
The lift inverts the comparison on each forward Hom and preserves
the prescribed maps on the old block.

The resulting isomorphism over the actual diagram uses the
point-slice model of [HTT Corollaries 3.3.2.7–8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=231)
for the strict diagrams used in the proof of Proposition 3.3.4.5.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (tip)
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion reverseHomIsInitial)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.RelativeNerve

noncomputable section

private abbrev transportedHom {A : Type v} {B : Type w}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (F : EnrichedFunctor SSet.{u} A B) {x y : A} {a b : B} (hx : F.obj x = a) (hy : F.obj y = b) :
    (x ⟶[SSet.{u}] y) ⟶ (a ⟶[SSet.{u}] b) :=
  F.map x y ≫ eqToHom (by rw [hx, hy])

private theorem transportedHom_comp {A : Type u} {B : Type u} {E : Type w}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B] [EnrichedCategory SSet.{u} E]
    (f : EnrichedFunctor SSet.{u} A B) (g : EnrichedFunctor SSet.{u} B E)
    {x y : A} {a b : B} {s t : E} (hx : f.obj x = a) (hy : f.obj y = b)
    (ha : g.obj a = s) (hb : g.obj b = t) :
    transportedHom f hx hy ≫ transportedHom g ha hb =
      transportedHom (f.comp SSet.{u} g) ((congrArg g.obj hx).trans ha) ((congrArg g.obj hy).trans hb) := by
  subst a b s t
  simp only [transportedHom, eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map]
  exact (Category.comp_id _).symm

private theorem transportedHom_eComp {A : Type u} {B : Type w}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (f : EnrichedFunctor SSet.{u} A B) {x y z : A} {a b c : B}
    (hx : f.obj x = a) (hy : f.obj y = b) (hz : f.obj z = c) :
    eComp SSet.{u} x y z ≫ transportedHom f hx hz =
      (transportedHom f hx hy ⊗ₘ transportedHom f hy hz) ≫ eComp SSet.{u} a b c := by
  subst a b c
  simpa only [transportedHom, eqToHom_refl, Category.comp_id] using f.map_comp x y z

private theorem transportedHom_congr {A : Type u} {B : Type w}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    {f g : EnrichedFunctor SSet.{u} A B} (h : f = g) {x y : A} {a b : B}
    (hx : f.obj x = a) (hy : f.obj y = b) (gx : g.obj x = a) (gy : g.obj y = b) :
    transportedHom f hx hy = transportedHom g gx gy := by
  subst g
  rfl

private theorem transportedHom_eId {A : Type u} {B : Type w}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (f : EnrichedFunctor SSet.{u} A B) {x : A} {a : B} (hx : f.obj x = a) :
    eId SSet.{u} x ≫ transportedHom f hx hx = eId SSet.{u} a := by
  subst a
  simpa only [transportedHom, eqToHom_refl, Category.comp_id] using f.map_id x

private abbrev MarkedLargeMaps {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    (P : SimplicialPresheaf A) (R : SimplicialPresheaf D) (g : A ⟶ D)
    (J : EnrichedFunctor SSet.{u} (asSCat R) B) :=
  {f : EnrichedFunctor SSet.{u} (asSCat P) B //
    (inclusion P).comp SSet.{u} f = (g ≫ inclusion R).comp SSet.{u} J ∧ f.obj (apex P) = J.obj (apex R)}

private abbrev markedLargeOldObj {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf D} {g : A ⟶ D}
    {J : EnrichedFunctor SSet.{u} (asSCat R) B} (f : MarkedLargeMaps P R g J) (x : A) :
    f.val.obj (old P x) = J.obj (old R (g.obj x)) :=
  congrArg (fun k : EnrichedFunctor SSet.{u} A B ↦ k.obj x) f.property.1

private abbrev markedLargeForward {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf D} {g : A ⟶ D}
    {J : EnrichedFunctor SSet.{u} (asSCat R) B} (f : MarkedLargeMaps P R g J) (x : A) :
    P.value x ⟶ (J.obj (old R (g.obj x)) ⟶[SSet.{u}] J.obj (apex R)) :=
  transportedHom f.val (markedLargeOldObj f x) f.property.2

set_option backward.isDefEq.respectTransparency false in
private theorem markedLargeOldMap {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf D} {g : A ⟶ D}
    {J : EnrichedFunctor SSet.{u} (asSCat R) B} (f : MarkedLargeMaps P R g J) (x y : A) :
    transportedHom f.val (markedLargeOldObj f x) (markedLargeOldObj f y) =
      g.map x y ≫ J.map (old R (g.obj x)) (old R (g.obj y)) := by
  have h := transportedHom_congr f.property.1 (markedLargeOldObj f x) (markedLargeOldObj f y) rfl rfl
  change (𝟙 _ ≫ f.val.map (old P x) (old P y)) ≫ eqToHom _ =
    ((g.map x y ≫ 𝟙 _) ≫ J.map (old R (g.obj x)) (old R (g.obj y))) ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
private theorem markedLargeMaps_ext {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf D} {g : A ⟶ D}
    {J : EnrichedFunctor SSet.{u} (asSCat R) B} {f k : MarkedLargeMaps P R g J}
    (h : ∀ x, markedLargeForward f x = markedLargeForward k x) : f = k := by
  apply Subtype.ext
  let e : ∀ x : asSCat P, f.val.obj x = k.val.obj x := fun x ↦ match x with
    | .some x => (markedLargeOldObj f x).trans (markedLargeOldObj k x).symm
    | .none => f.property.2.trans k.property.2.symm
  refine EnrichedFunctor.ext SSet.{u} e fun a b ↦ ?_
  have he {a b : asSCat P} {x y : B} (ha : k.val.obj a = x) (hb : k.val.obj b = y)
      (hh : transportedHom f.val ((e a).trans ha) ((e b).trans hb) = transportedHom k.val ha hb) :
      f.val.map a b ≫ eqToHom (by rw [e a, e b]) = k.val.map a b := by
    apply (cancel_mono (eqToHom (show (k.val.obj a ⟶[SSet.{u}] k.val.obj b) = (x ⟶[SSet.{u}] y) by rw [ha, hb]))).1
    simpa only [transportedHom, Category.assoc, eqToHom_trans] using hh
  cases a <;> cases b
  case some.some x y =>
    exact he (markedLargeOldObj k x) (markedLargeOldObj k y)
      ((markedLargeOldMap f x y).trans (markedLargeOldMap k x y).symm)
  case some.none x => exact he (markedLargeOldObj k x) k.property.2 (h x)
  case none.some x => exact (reverseHomIsInitial P x).hom_ext _ _
  case none.none =>
    have hi (t : MarkedLargeMaps P R g J) :
        transportedHom t.val t.property.2 t.property.2 = eId SSet.{u} (J.obj (apex R)) := by
      have ht := transportedHom_eId t.val t.property.2
      change 𝟙 _ ≫ transportedHom t.val t.property.2 t.property.2 = eId SSet.{u} (J.obj (apex R)) at ht
      exact (Category.id_comp _).symm.trans ht
    exact he k.property.2 k.property.2 ((hi f).trans (hi k).symm)

private def postcomposeLarge {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf D} {g : A ⟶ D}
    (J : EnrichedFunctor SSet.{u} (asSCat R) B) (f : MarkedCorrespondenceMaps P R g) :
    MarkedLargeMaps P R g J :=
  ⟨f.val.comp SSet.{u} J, congrArg (fun k : A ⟶ asSCat R ↦ k.comp SSet.{u} J) f.property.1,
    congrArg J.obj f.property.2⟩

private theorem postcomposeLarge_forward {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf D} {g : A ⟶ D}
    (J : EnrichedFunctor SSet.{u} (asSCat R) B) (f : MarkedCorrespondenceMaps P R g) (x : A) :
    markedLargeForward (postcomposeLarge J f) x =
      markedForward f x ≫ J.map (old R (g.obj x)) (apex R) := by
  exact (transportedHom_comp f.val J (markedOldObj f x) f.property.2 rfl rfl).symm.trans
    (congrArg (markedForward f x ≫ ·) (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
private def liftLarge {A D : SmallSimplicialCategory.{u}} {B : Type w} [EnrichedCategory SSet.{u} B]
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf D} {g : A ⟶ D}
    {J : EnrichedFunctor SSet.{u} (asSCat R) B}
    (hj : ∀ a : D, IsIso (J.map (old R a) (apex R))) (f : MarkedLargeMaps P R g J) :
    MarkedCorrespondenceMaps P R g := by
  letI (x : A) := hj (g.obj x)
  let m (x : A) : P.value x ⟶ R.value (g.obj x) :=
    markedLargeForward f x ≫ inv (J.map (old R (g.obj x)) (apex R))
  have hm (x y : A) : P.action x y ≫ m x =
      (g.map x y ⊗ₘ m y) ≫ R.action (g.obj x) (g.obj y) := by
    apply (cancel_mono (J.map (old R (g.obj x)) (apex R))).1
    have h := transportedHom_eComp f.val (markedLargeOldObj f x) (markedLargeOldObj f y) f.property.2
    change P.action x y ≫ markedLargeForward f x =
      (transportedHom f.val (markedLargeOldObj f x) (markedLargeOldObj f y) ⊗ₘ markedLargeForward f y) ≫
        eComp SSet.{u} (J.obj (old R (g.obj x))) (J.obj (old R (g.obj y))) (J.obj (apex R)) at h
    have hJ := J.map_comp (old R (g.obj x)) (old R (g.obj y)) (apex R)
    change R.action (g.obj x) (g.obj y) ≫ J.map (old R (g.obj x)) (apex R) =
      (J.map (old R (g.obj x)) (old R (g.obj y)) ⊗ₘ J.map (old R (g.obj y)) (apex R)) ≫
        eComp SSet.{u} (J.obj (old R (g.obj x))) (J.obj (old R (g.obj y))) (J.obj (apex R)) at hJ
    rw [markedLargeOldMap f x y] at h
    rw [Category.assoc (g.map x y ⊗ₘ m y), hJ, tensorHom_comp_tensorHom_assoc]
    simpa only [m, Category.assoc, IsIso.inv_hom_id, Category.comp_id] using h
  exact ⟨correspondenceMapAlong g m hm, correspondenceMapAlong_inclusion _ _ _, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem postcomposeLarge_bijective {A D : SmallSimplicialCategory.{u}} {B : Type w}
    [EnrichedCategory SSet.{u} B] {P : SimplicialPresheaf A} {R : SimplicialPresheaf D}
    {g : A ⟶ D} (J : EnrichedFunctor SSet.{u} (asSCat R) B)
    (hj : ∀ a : D, IsIso (J.map (old R a) (apex R))) :
    Function.Bijective (postcomposeLarge (P := P) (g := g) J) := by
  constructor
  · intro f k h
    apply markedCorrespondenceMaps_ext
    intro x
    let : IsIso (J.map (old R (g.obj x)) (apex R)) := hj (g.obj x)
    apply (cancel_mono (J.map (old R (g.obj x)) (apex R))).1
    exact (postcomposeLarge_forward J f x).symm.trans
      ((congrArg (fun t ↦ markedLargeForward t x) h).trans (postcomposeLarge_forward J k x))
  · intro f
    refine ⟨liftLarge hj f, markedLargeMaps_ext fun x ↦ ?_⟩
    let : IsIso (J.map (old R (g.obj x)) (apex R)) := hj (g.obj x)
    rw [postcomposeLarge_forward]
    change (markedLargeForward f x ≫ inv (J.map (old R (g.obj x)) (apex R))) ≫ 𝟙 _ ≫
      J.map (old R (g.obj x)) (apex R) = markedLargeForward f x
    simp only [Category.assoc, Category.id_comp, IsIso.inv_hom_id, Category.comp_id]

private abbrev nerveOfEnriched (B : Type w) [EnrichedCategory SSet.{u} B] :=
  SimplicialNerve (ForgetEnrichment SSet.{u} B)

private abbrev coneToNerve {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (f : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) B) :
    simplicialJoin (Δ[n] : SSet.{max u w}) Δ[0] ⟶ nerveOfEnriched B :=
  (simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm f

set_option backward.isDefEq.respectTransparency false in
private def joinedNerveSimplexEquiv (B : Type w) [EnrichedCategory SSet.{u} B] (n : ℕ) :
    (simplicialJoin (Δ[n] : SSet.{max u w}) Δ[0] ⟶ nerveOfEnriched B) ≃
      EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) B :=
  ((simplicialJoinStdIso.{max u w} n 0).homCongr (Iso.refl (nerveOfEnriched B))).trans SSet.yonedaEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem joinedNerveSimplexEquiv_symm {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (f : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) B) :
    (joinedNerveSimplexEquiv B n).symm f = coneToNerve f := by
  change ((simplicialJoinStdIso.{max u w} n 0).hom ≫ SSet.yonedaEquiv.symm f) ≫
    𝟙 (nerveOfEnriched B) = _
  exact Category.comp_id _

private theorem nerveProbe_restrict {B : Type w} [EnrichedCategory SSet.{u} B] {d e : SimplexCategory}
    (a : d ⟶ e) (f : EnrichedFunctor SSet.{u} (cosimplicialThickening.{u}.obj e) B) :
    SSet.yonedaEquiv (SSet.stdSimplex.map a ≫ (SSet.yonedaEquiv.symm f : _ ⟶ nerveOfEnriched B)) =
      (cosimplicialThickening.map a).comp SSet.{u} f :=
  (SSet.yonedaEquiv_naturality _ _).symm.trans (congrArg ((nerveOfEnriched B).map a.op) (Equiv.apply_symm_apply _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem coneToNerve_old {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (f : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) B) :
    SSet.yonedaEquiv (simplicialJoinInl (Δ[n] : SSet.{max u w}) Δ[0] ≫ coneToNerve f) =
      (relativeConeOldInclusion n).comp SSet.{u} f := by
  rw [← Category.assoc, simplicialJoinStdIso_inl, oldIncl_eq]
  exact nerveProbe_restrict _ _

set_option backward.isDefEq.respectTransparency false in
private theorem coneToNerve_apex {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (f : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) B) (p : (Δ[0] : SSet.{max u w}) ⟶ nerveOfEnriched B) :
    simplicialJoinInr (Δ[n] : SSet.{max u w}) Δ[0] ≫ coneToNerve f = p ↔
      f.obj (tip n) = (SSet.yonedaEquiv p).obj (SimplicialThickening.mk (ULift.up 0)) := by
  rw [← Category.assoc, simplicialJoinStdIso_inr, ← SSet.yonedaEquiv.injective.eq_iff]
  have hh := nerveProbe_restrict (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) f
  refine Iff.trans ⟨fun h ↦ hh.symm.trans h, fun h ↦ hh.trans h⟩ ?_
  have h : (cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)).obj
      (SimplicialThickening.mk (ULift.up 0)) = tip n :=
    congrArg (fun a ↦ SimplicialThickening.mk (ULift.up a))
      (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋0⦌ 0)
  have h' := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} B)).injective.eq_iff
    (a := (cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)).comp SSet.{u} f)
    (b := SSet.yonedaEquiv p)
  exact h'.symm.trans (congrArg (fun a ↦ f.obj a = _) h).to_iff

private abbrev sliceCone {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (p : (Δ[0] : SSet.{max u w}) ⟶ nerveOfEnriched B) (z : (simplicialOvercategory p) _⦋n⦌) :=
  joinedNerveSimplexEquiv B n (simplicialOvercategorySimplexEquiv p ⦋n⦌ z).val

private theorem sliceCone_apex {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (p : (Δ[0] : SSet.{max u w}) ⟶ nerveOfEnriched B) (z : (simplicialOvercategory p) _⦋n⦌) :
    (sliceCone p z).obj (tip n) = (SSet.yonedaEquiv p).obj (SimplicialThickening.mk (ULift.up 0)) :=
  (coneToNerve_apex _ _).1 (by
    rw [← joinedNerveSimplexEquiv_symm, show (joinedNerveSimplexEquiv B n).symm (sliceCone p z) =
      (simplicialOvercategorySimplexEquiv p ⦋n⦌ z).val from (joinedNerveSimplexEquiv B n).symm_apply_apply _]
    exact (simplicialOvercategorySimplexEquiv p ⦋n⦌ z).property)

set_option backward.isDefEq.respectTransparency false in
private theorem sliceCone_projection {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (p : (Δ[0] : SSet.{max u w}) ⟶ nerveOfEnriched B) (z : (simplicialOvercategory p) _⦋n⦌) :
    (simplicialOvercategoryProjection p).app (op ⦋n⦌) z =
      (relativeConeOldInclusion n).comp SSet.{u} (sliceCone p z) := by
  have h := congrArg SSet.yonedaEquiv (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm z))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_stdSimplex,
    simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h
  exact h.trans ((congrArg (fun f ↦ SSet.yonedaEquiv (simplicialJoinInl (Δ[n] : SSet.{max u w}) Δ[0] ≫ f))
    (((joinedNerveSimplexEquiv B n).symm_apply_apply (simplicialOvercategorySimplexEquiv p ⦋n⦌ z).val).symm.trans
      (joinedNerveSimplexEquiv_symm (sliceCone p z)))).trans
      (coneToNerve_old _))

private theorem sliceCone_injective {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (p : (Δ[0] : SSet.{max u w}) ⟶ nerveOfEnriched B) :
    Function.Injective (sliceCone (n := n) p) :=
  (joinedNerveSimplexEquiv B n).injective.comp
    (Subtype.val_injective.comp (simplicialOvercategorySimplexEquiv p ⦋n⦌).injective)

private def simplexOfCone {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (p : (Δ[0] : SSet.{max u w}) ⟶ nerveOfEnriched B) (f : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) B)
    (h : f.obj (tip n) = (SSet.yonedaEquiv p).obj (SimplicialThickening.mk (ULift.up 0))) :
    (simplicialOvercategory p) _⦋n⦌ :=
  (simplicialOvercategorySimplexEquiv p ⦋n⦌).symm ⟨coneToNerve f, (coneToNerve_apex f p).2 h⟩

private theorem sliceCone_simplexOfCone {B : Type w} [EnrichedCategory SSet.{u} B] {n : ℕ}
    (p : (Δ[0] : SSet.{max u w}) ⟶ nerveOfEnriched B) (f : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) B)
    (h : f.obj (tip n) = (SSet.yonedaEquiv p).obj (SimplicialThickening.mk (ULift.up 0))) :
    sliceCone p (simplexOfCone p f h) = f := by
  simp only [sliceCone, simplexOfCone, Equiv.apply_symm_apply]
  rw [← joinedNerveSimplexEquiv_symm, Equiv.apply_symm_apply]

private theorem stdSimplex_iso_hom_eq {d : SimplexCategory}
    (e : SSet.stdSimplex.{u}.obj d ≅ SSet.stdSimplex.{u}.obj d) : e.hom = 𝟙 _ := by
  let ff := SSet.stdSimplex.fullyFaithful.{u}
  let f := ff.preimage e.hom
  have hf : SSet.stdSimplex.map f = e.hom := ff.map_preimage _
  let : IsIso (SSet.stdSimplex.map f) := hf.symm ▸ e.isIso_hom
  let : IsIso f := isIso_of_reflects_iso f SSet.stdSimplex.{u}
  exact hf.symm.trans ((congrArg SSet.stdSimplex.map (SimplexCategory.eq_id_of_isIso f)).trans
    (SSet.stdSimplex.map_id d))

private theorem iso_to_stdSimplex_eq {X : SSet.{u}} {d : SimplexCategory}
    (e e' : X ≅ SSet.stdSimplex.{u}.obj d) : e = e' := by
  apply Iso.ext
  apply (cancel_epi e'.inv).1
  exact (stdSimplex_iso_hom_eq (e'.symm ≪≫ e)).trans e'.inv_hom_id.symm

private abbrev liftPointJoinIso (n : ℕ) :
    largeLift.{u}.obj (simplicialJoin (Δ[n] : SSet.{u}) Δ[0]) ≅
      simplicialJoin (Δ[n] : SSet.{u + 1}) Δ[0] :=
  uliftStdJoinIso.{u, u + 1} ⦋n⦌ (Δ[0] : SSet.{u}) ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (uliftStdIso.{u, u + 1} ⦋0⦌))

private theorem liftPointJoinIso_std (n : ℕ) :
    liftPointJoinIso.{u} n ≪≫ simplicialJoinStdIso.{u + 1} n 0 =
      largeLift.mapIso (simplicialJoinStdIso.{u} n 0) ≪≫ uliftStdIso.{u, u + 1} ⦋n + 1⦌ :=
  iso_to_stdSimplex_eq _ _

set_option backward.isDefEq.respectTransparency false in
private theorem sharedPointSlice_app {X : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ X) {n : ℕ}
    (z : (simplicialOvercategory p) _⦋n⦌) :
    (((simplicialOvercategoryIsoShared p).hom.app (op ⦋n⦌)) z).right =
      (simplicialOvercategorySimplexEquiv p ⦋n⦌ z).val := by
  let f := SSet.yonedaEquiv.symm z
  let e := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[n] (Under.mk p)
  let g := e.symm (f ≫ (simplicialOvercategoryIsoShared p).hom)
  have h := simplicialJoinUnderRight_homEquiv_app_right g (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  rw [show e g = f ≫ (simplicialOvercategoryIsoShared p).hom from Equiv.apply_symm_apply _ _,
    Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  have he : f.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = z :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hg := simplicialOvercategoryIsoShared_homEquiv p f
  rw [simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryStdHomEquiv, Equiv.trans_apply,
    show SSet.yonedaEquiv f = z from Equiv.apply_symm_apply _ _] at hg
  exact (congrArg (fun t ↦ (((simplicialOvercategoryIsoShared p).hom.app (op ⦋n⦌)) t).right)
    he.symm).trans (h.trans hg)

private theorem sharedSliceTransport_app {K X : SSet.{u}} {p q : K ⟶ X} (h : p = q)
    (d : SimplexCategoryᵒᵖ) (z : (leftJoinExtensions p).obj d) :
    ((eqToIso (congrArg leftJoinExtensions h)).hom.app d z).right = z.right := by
  subst q
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem uliftPointSlice_app_right {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ}
    (z : (leftJoinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋n⦌) :
    (((uliftPointOvercategoryIso.{u, u + 1} x).hom.app (op ⦋n⦌)) (ULift.up z)).right =
      (liftPointJoinIso n).inv ≫ largeLift.map z.right := by
  unfold uliftPointOvercategoryIso
  simp only [Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply, asIso_hom]
  change simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u, u + 1} ⦋0⦌).inv) ≫
      ((uliftStdJoinIso.{u, u + 1} ⦋n⦌ (Δ[0] : SSet.{u})).inv ≫ largeLift.map z.right ≫ 𝟙 _) =
    (liftPointJoinIso n).inv ≫ largeLift.map z.right
  simp only [Category.comp_id, liftPointJoinIso, Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv,
    Iso.refl_inv, Category.assoc]

variable {C : Type u} [SmallCategory C]

private abbrev inputPoint {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X :=
  SSet.const x

private abbrev outputPoint {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u + 1}) ⟶ largeLift.obj X :=
  SSet.const (ULift.up x)

private def bookPointLiftIso {X : SSet.{u}} (x : X _⦋0⦌) :
    largeLift.obj (simplicialOvercategory (inputPoint x)) ≅ simplicialOvercategory (outputPoint x) :=
  largeLift.mapIso (simplicialOvercategoryIsoShared (inputPoint x)) ≪≫
    uliftPointOvercategoryIso.{u, u + 1} x ≪≫ (simplicialOvercategoryIsoShared (outputPoint x)).symm

private theorem bookPointLiftIso_comp_shared {X : SSet.{u}} (x : X _⦋0⦌) :
    (bookPointLiftIso x).hom ≫ (simplicialOvercategoryIsoShared (outputPoint x)).hom =
      largeLift.map (simplicialOvercategoryIsoShared (inputPoint x)).hom ≫
        (uliftPointOvercategoryIso.{u, u + 1} x).hom := by
  simp only [bookPointLiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem bookPointLiftIso_shared_app {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ}
    (z : (simplicialOvercategory (inputPoint x)) _⦋n⦌) :
    (simplicialOvercategoryIsoShared (outputPoint x)).hom.app (op ⦋n⦌)
        ((bookPointLiftIso x).hom.app (op ⦋n⦌) (ULift.up z)) =
      (uliftPointOvercategoryIso.{u, u + 1} x).hom.app (op ⦋n⦌)
        (ULift.up ((simplicialOvercategoryIsoShared (inputPoint x)).hom.app (op ⦋n⦌) z)) := by
  let s := (simplicialOvercategoryIsoShared (inputPoint x)).hom
  let d := op ⦋n⦌
  let z' : (largeLift.obj (simplicialOvercategory (inputPoint x))).obj d := ULift.up z
  have h := NatTrans.congr_app (bookPointLiftIso_comp_shared x) d
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  have hc := ConcreteCategory.congr_hom h z'
  change _ = (uliftPointOvercategoryIso.{u, u + 1} x).hom.app d ((largeLift.map s).app d z') at hc
  have hz : (largeLift.map s).app d z' = ULift.up (s.app d z) := rfl
  exact hc.trans (congrArg ((uliftPointOvercategoryIso.{u, u + 1} x).hom.app d) hz)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem liftedPointSlice_app {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ}
    (z : (simplicialOvercategory (inputPoint x)) _⦋n⦌) :
    (simplicialOvercategorySimplexEquiv (outputPoint x) ⦋n⦌
      ((bookPointLiftIso x).hom.app (op ⦋n⦌) (ULift.up z))).val =
      (liftPointJoinIso n).inv ≫ largeLift.map (simplicialOvercategorySimplexEquiv (inputPoint x) ⦋n⦌ z).val := by
  rw [← sharedPointSlice_app (outputPoint x), bookPointLiftIso_shared_app x z,
    uliftPointSlice_app_right x, sharedPointSlice_app (inputPoint x) z]

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSliceMap_app (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) {n : ℕ}
    (z : (simplicialOvercategory (liftedCorrespondencePoint F)) _⦋n⦌) :
    (simplicialOvercategorySimplexEquiv rightSpacesPoint ⦋n⦌ ((pointedSliceMap F hF).app (op ⦋n⦌) z)).val =
      (simplicialOvercategorySimplexEquiv (liftedCorrespondencePoint F) ⦋n⦌ z).val ≫ pointedNerveMap F hF := by
  let f := SSet.yonedaEquiv.symm z
  have h := simplicialOvercategoryHomEquiv_change (liftedCorrespondencePoint F) (𝟙 _) (pointedNerveMap F hF)
    ((Category.id_comp _).trans (pointedNerveMap_point F hF)) f
  rw [simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryHomEquiv_stdSimplex,
    simplicialOvercategoryStdHomEquiv, simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.trans_apply,
    SSet.yonedaEquiv_comp, show SSet.yonedaEquiv f = z from Equiv.apply_symm_apply _ _,
    ← prod_id, CategoryTheory.Functor.map_id] at h
  exact h.trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSliceCone_comparison (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    {n : ℕ} (z : (simplicialOvercategory (correspondencePoint F)) _⦋n⦌) :
    sliceCone rightSpacesPoint
        (((liftedPointSliceIso F).hom ≫ pointedSliceMap F hF).app (op ⦋n⦌) (ULift.up z)) =
      (sliceCone (correspondencePoint F) z).comp SSet.{u} (strictKanDiagramPointedCorrespondence F hF) := by
  apply (joinedNerveSimplexEquiv _ n).symm.injective
  rw [joinedNerveSimplexEquiv_symm, joinedNerveSimplexEquiv_symm, ← joinedNerveSimplexEquiv_symm
    (sliceCone rightSpacesPoint _), show (joinedNerveSimplexEquiv _ n).symm (sliceCone rightSpacesPoint
      (((liftedPointSliceIso F).hom ≫ pointedSliceMap F hF).app (op ⦋n⦌) (ULift.up z))) =
      (simplicialOvercategorySimplexEquiv rightSpacesPoint ⦋n⦌
        (((liftedPointSliceIso F).hom ≫ pointedSliceMap F hF).app (op ⦋n⦌) (ULift.up z))).val from
        (joinedNerveSimplexEquiv _ n).symm_apply_apply _]
  change (simplicialOvercategorySimplexEquiv rightSpacesPoint ⦋n⦌
    ((pointedSliceMap F hF).app (op ⦋n⦌) ((liftedPointSliceIso F).hom.app (op ⦋n⦌) (ULift.up z)))).val = _
  rw [pointedSliceMap_app]
  have hLift := liftedPointSlice_app
    ((coherentNerveVertexEquiv (asSCat (normalized F))).symm (apex (normalized F))) z
  change (simplicialOvercategorySimplexEquiv (liftedCorrespondencePoint F) ⦋n⦌
    ((liftedPointSliceIso F).hom.app (op ⦋n⦌) (ULift.up z))).val = _ at hLift
  rw [hLift]
  have hz := ((joinedNerveSimplexEquiv _ n).symm_apply_apply
    (simplicialOvercategorySimplexEquiv (correspondencePoint F) ⦋n⦌ z).val).symm.trans
    (joinedNerveSimplexEquiv_symm (sliceCone (correspondencePoint F) z))
  let G := sliceCone (correspondencePoint F) z
  have hi : (liftPointJoinIso n).inv ≫ largeLift.map (simplicialJoinStdIso.{u} n 0).hom =
      (simplicialJoinStdIso.{u + 1} n 0).hom ≫ (uliftStdIso.{u, u + 1} ⦋n + 1⦌).inv := by
    have h : (liftPointJoinIso n).hom ≫ (simplicialJoinStdIso.{u + 1} n 0).hom =
        largeLift.map (simplicialJoinStdIso.{u} n 0).hom ≫ (uliftStdIso.{u, u + 1} ⦋n + 1⦌).hom :=
      congrArg Iso.hom (liftPointJoinIso_std.{u} n)
    apply (cancel_mono (uliftStdIso.{u, u + 1} ⦋n + 1⦌).hom).1
    rw [Category.assoc, ← h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hz, coneToNerve, Functor.map_comp, ← Category.assoc (liftPointJoinIso n).inv, hi]
  simp only [Category.assoc]
  change (simplicialJoinStdIso.{u + 1} n 0).hom ≫
      ((uliftStdIso.{u, u + 1} ⦋n + 1⦌).inv ≫ largeLift.map (SSet.yonedaEquiv.symm G) ≫ pointedNerveMap F hF) =
      (simplicialJoinStdIso.{u + 1} n 0).hom ≫ SSet.yonedaEquiv.symm
        (G.comp SSet.{u} (strictKanDiagramPointedCorrespondence F hF))
  apply congrArg ((simplicialJoinStdIso.{u + 1} n 0).hom ≫ ·)
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let X := simplicialNerveFunctor.obj (asSCat (normalized F))
  let a : X _⦋n + 1⦌ := G
  let p : (Δ[n + 1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm a
  have hy : SSet.yonedaEquiv ((uliftStdIso.{u, u + 1} ⦋n + 1⦌).inv ≫ largeLift.map p) =
      (ULift.up a : (largeLift.obj X) _⦋n + 1⦌) := by
    change ULift.up (SSet.yonedaEquiv p) = ULift.up a
    exact congrArg ULift.up (Equiv.apply_symm_apply _ _)
  rw [hy]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem compIsoHom_injective {A D : SmallSimplicialCategory.{u}} {B : Type w}
    [EnrichedCategory SSet.{u} B] (e : A ≅ D) :
    Function.Injective (fun f : EnrichedFunctor SSet.{u} D B ↦ e.hom.comp SSet.{u} f) := by
  intro f g h
  have hh := congrArg (e.inv.comp SSet.{u} ·) h
  change (e.inv ≫ e.hom).comp SSet.{u} f = (e.inv ≫ e.hom).comp SSet.{u} g at hh
  rw [e.inv_hom_id] at hh
  exact hh

private abbrev pointedOldChain {n : ℕ} (x : (nerve C).op _⦋n⦌) :=
  discreteNerveChain ((nerveOpIso C).inv.app (op ⦋n⦌) x)

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedLabel_app (F : C ⥤ SSet.{u}) {n : ℕ} (x : (nerve C).op _⦋n⦌) :
    (normalizedLabel F).app (op ⦋n⦌) x = pointedOldChain x ≫ inclusion (normalized F) := by
  rw [normalizedLabel, oppositeAugmentation_mate]
  rfl

private theorem pointedBase_app_ulift (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    {n : ℕ} (x : (nerve C).op _⦋n⦌) :
    (pointedBase F hF).app (op ⦋n⦌) (ULift.up x) =
      (pointedOldChain x ≫ inclusion (normalized F)).comp SSet.{u} (strictKanDiagramPointedCorrespondence F hF) := by
  have h := normalizedLabel_app F x
  exact congrArg (fun f : cosimplicialThickening.obj ⦋n⦌ ⟶ asSCat (normalized F) ↦
    f.comp SSet.{u} (strictKanDiagramPointedCorrespondence F hF)) h

private theorem correspondencePoint_apex (F : C ⥤ SSet.{u}) :
    (SSet.yonedaEquiv (correspondencePoint F)).obj (SimplicialThickening.mk (ULift.up 0)) =
      apex (normalized F) := by
  rw [SSet.yonedaEquiv_const, ← coherentNerveVertexEquiv_eval]
  exact Equiv.apply_symm_apply _ _

private theorem rightSpacesPoint_apex :
    (SSet.yonedaEquiv rightSpacesPoint.{u}).obj (SimplicialThickening.mk (ULift.up 0)) =
      op onePointSpace := by
  rw [rightSpacesPoint, EnrichedOver.yonedaEquiv_nervePoint]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def smallSliceMarked (F : C ⥤ SSet.{u}) {n : ℕ} (x : (nerve C).op _⦋n⦌)
    (z : (simplicialOvercategory (correspondencePoint F)) _⦋n⦌)
    (hz : (simplicialOvercategoryProjection (correspondencePoint F)).app (op ⦋n⦌) z =
      (normalizedLabel F).app (op ⦋n⦌) x) :
    MarkedCorrespondenceMaps (conePresheaf n) (normalized F) (pointedOldChain x) :=
  ⟨(coneModelIso n).hom ≫ sliceCone (correspondencePoint F) z, by
    rw [← Category.assoc]
    exact (congrArg (· ≫ sliceCone (correspondencePoint F) z)
      (enrichedHomPresheafEvaluation_inclusion (relativeConeOldInclusion n) (tip n))).trans
        ((sliceCone_projection _ _).symm.trans (hz.trans (normalizedLabel_app F x))),
    (sliceCone_apex (correspondencePoint F) z).trans (correspondencePoint_apex F)⟩

set_option backward.isDefEq.respectTransparency false in
private def largeSliceMarked (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    {n : ℕ} (x : (nerve C).op _⦋n⦌) (z : (simplicialOvercategory rightSpacesPoint.{u}) _⦋n⦌)
    (hz : (simplicialOvercategoryProjection rightSpacesPoint).app (op ⦋n⦌) z =
      (pointedBase F hF).app (op ⦋n⦌) (ULift.up x)) :
    MarkedLargeMaps (conePresheaf n) (normalized F) (pointedOldChain x)
      (strictKanDiagramPointedCorrespondence F hF) :=
  ⟨(coneModelIso n).hom.comp SSet.{u} (sliceCone rightSpacesPoint z), by
    change (inclusion (conePresheaf n) ≫ (coneModelIso n).hom).comp SSet.{u} _ = _
    exact (congrArg (fun k : _ ⟶ coneOrdinal.{u} n ↦ k.comp SSet.{u} (sliceCone rightSpacesPoint z))
      (enrichedHomPresheafEvaluation_inclusion (relativeConeOldInclusion n) (tip n))).trans
        ((sliceCone_projection _ _).symm.trans (hz.trans (pointedBase_app_ulift F hF x))),
    (sliceCone_apex rightSpacesPoint z).trans rightSpacesPoint_apex⟩

private theorem pointedCorrespondence_mixed_isIso (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    (x : OrdinaryOppositeBase C) :
    IsIso ((strictKanDiagramPointedCorrespondence F hF).map (old (normalized F) x) (apex (normalized F))) := by
  rw [show x = op x.unop from rfl, strictKanDiagramPointedCorrespondence_mixed]
  exact (mixedPointIso (F.obj x.unop)).isIso_hom

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSlice_existsUnique (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    {n : ℕ} (x : (nerve C).op _⦋n⦌) (z : (simplicialOvercategory rightSpacesPoint.{u}) _⦋n⦌)
    (hz : (simplicialOvercategoryProjection rightSpacesPoint).app (op ⦋n⦌) z =
      (pointedBase F hF).app (op ⦋n⦌) (ULift.up x)) :
    ∃! s : (simplicialOvercategory (correspondencePoint F)) _⦋n⦌,
      ((liftedPointSliceIso F).hom ≫ pointedSliceMap F hF).app (op ⦋n⦌) (ULift.up s) = z ∧
        (simplicialOvercategoryProjection (correspondencePoint F)).app (op ⦋n⦌) s =
          (normalizedLabel F).app (op ⦋n⦌) x := by
  let J := strictKanDiagramPointedCorrespondence F hF
  let t := largeSliceMarked F hF x z hz
  have hbij := postcomposeLarge_bijective (g := pointedOldChain x) (P := conePresheaf n) J
    (pointedCorrespondence_mixed_isIso F hF)
  obtain ⟨f, hf⟩ := hbij.2 t
  let lift := (coneModelIso n).inv ≫ f.val
  have ha : lift.obj (tip n) = (SSet.yonedaEquiv (correspondencePoint F)).obj (SimplicialThickening.mk (ULift.up 0)) :=
    (congrArg f.val.obj (coneModelIso_inv_tip n)).trans (f.property.2.trans (correspondencePoint_apex F).symm)
  let s := simplexOfCone (correspondencePoint F) lift ha
  have hsCone := sliceCone_simplexOfCone (correspondencePoint F) lift ha
  have hsProj : (simplicialOvercategoryProjection (correspondencePoint F)).app (op ⦋n⦌) s =
      (normalizedLabel F).app (op ⦋n⦌) x := by
    refine (sliceCone_projection (correspondencePoint F) s).trans ?_
    refine (congrArg ((relativeConeOldInclusion n).comp SSet.{u} ·) hsCone).trans ?_
    change relativeConeOldInclusion n ≫ (coneModelIso n).inv ≫ f.val = _
    rw [← Category.assoc, oldIncl_coneModelIso_inv, f.property.1]
    exact (normalizedLabel_app F x).symm
  have hsMarked : smallSliceMarked F x s hsProj = f := by
    apply Subtype.ext
    change (coneModelIso n).hom ≫ sliceCone (correspondencePoint F) s = _
    rw [hsCone, Iso.hom_inv_id_assoc]
  have hImage (k : (simplicialOvercategory (correspondencePoint F)) _⦋n⦌)
      (hk : (simplicialOvercategoryProjection (correspondencePoint F)).app (op ⦋n⦌) k =
        (normalizedLabel F).app (op ⦋n⦌) x) :
      postcomposeLarge J (smallSliceMarked F x k hk) = t ↔
        ((liftedPointSliceIso F).hom ≫ pointedSliceMap F hF).app (op ⦋n⦌) (ULift.up k) = z := by
    have hComp := pointedSliceCone_comparison F hF k
    constructor
    · intro h
      apply sliceCone_injective rightSpacesPoint
      rw [hComp]
      exact compIsoHom_injective (coneModelIso n) (congrArg Subtype.val h)
    · intro h
      apply Subtype.ext
      rw [h] at hComp
      exact congrArg ((coneModelIso n).hom.comp SSet.{u} ·) hComp.symm
  have hsLarge := (congrArg (postcomposeLarge J) hsMarked).trans hf
  refine ⟨s, ⟨(hImage s hsProj).1 hsLarge, hsProj⟩, fun k hk ↦ ?_⟩
  apply sliceCone_injective (correspondencePoint F)
  have hEq := hbij.1 (((hImage k hk.2).2 hk.1).trans hsLarge.symm)
  exact compIsoHom_injective (coneModelIso n) (congrArg Subtype.val hEq)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem strictPointedRightComparison_isIso (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    IsIso (strictPointedRightComparison F hF) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  rcases d with ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  let p := simplicialOvercategoryProjection (correspondencePoint F)
  let b := normalizedLabel F
  let q := simplicialOvercategoryProjection rightSpacesPoint
  let c := pointedBase F hF
  let l := (liftedPointSliceIso F).hom ≫ pointedSliceMap F hF
  let r : largeLift.obj (pullback p b) ⟶ pullback q c := strictPointedRightComparison F hF
  have hSmall := (Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback p b).app (op ⦋n⦌))
  have hLarge := (Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback q c).app (op ⦋n⦌))
  have h₁ : r ≫ pullback.fst q c = largeLift.map (pullback.fst p b) ≫ l :=
    pullback.lift_fst _ _ _
  have h₂ : r ≫ pullback.snd q c = largeLift.map (pullback.snd p b) :=
    pullback.lift_snd _ _ _
  have hFst (s : (pullback p b) _⦋n⦌) :
      (pullback.fst q c).app (op ⦋n⦌) (r.app (op ⦋n⦌) (ULift.up s)) =
        l.app (op ⦋n⦌) (ULift.up ((pullback.fst p b).app (op ⦋n⦌) s)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋n⦌))
      (ULift.up s : (largeLift.obj (pullback p b)) _⦋n⦌)
  have hSnd (s : (pullback p b) _⦋n⦌) :
      (pullback.snd q c).app (op ⦋n⦌) (r.app (op ⦋n⦌) (ULift.up s)) =
        ULift.up ((pullback.snd p b).app (op ⦋n⦌) s) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋n⦌))
      (ULift.up s : (largeLift.obj (pullback p b)) _⦋n⦌)
  have hSmallW (s : (pullback p b) _⦋n⦌) :
      p.app (op ⦋n⦌) ((pullback.fst p b).app (op ⦋n⦌) s) =
        b.app (op ⦋n⦌) ((pullback.snd p b).app (op ⦋n⦌) s) :=
    ConcreteCategory.congr_hom hSmall.1 s
  have hLargeW (s : (pullback q c) _⦋n⦌) :
      q.app (op ⦋n⦌) ((pullback.fst q c).app (op ⦋n⦌) s) =
        c.app (op ⦋n⦌) ((pullback.snd q c).app (op ⦋n⦌) s) :=
    ConcreteCategory.congr_hom hLarge.1 s
  constructor
  · intro ⟨s⟩ ⟨t⟩ h
    change r.app (op ⦋n⦌) (ULift.up s) = r.app (op ⦋n⦌) (ULift.up t) at h
    have hx := congrArg ((pullback.snd q c).app (op ⦋n⦌)) h
    rw [hSnd, hSnd, ULift.up.injEq] at hx
    have hy := congrArg ((pullback.fst q c).app (op ⦋n⦌)) h
    rw [hFst, hFst] at hy
    have hq := hLargeW (r.app (op ⦋n⦌) (ULift.up s))
    rw [hFst, hSnd] at hq
    obtain ⟨z, _, hz⟩ := pointedSlice_existsUnique F hF _ _ hq
    exact congrArg ULift.up (hSmall.2.1 s t
      ⟨(hz _ ⟨rfl, hSmallW s⟩).trans (hz _ ⟨hy.symm, (hSmallW t).trans (congrArg
        (b.app (op ⦋n⦌)) hx.symm)⟩).symm, hx⟩)
  · intro t
    let x := ((pullback.snd q c).app (op ⦋n⦌) t).down
    obtain ⟨z, hz, _⟩ := pointedSlice_existsUnique F hF x
      ((pullback.fst q c).app (op ⦋n⦌) t) (hLargeW t)
    obtain ⟨s, hs₁, hs₂⟩ := hSmall.2.2 z x hz.2
    refine ⟨ULift.up s, hLarge.2.1 _ _ ⟨?_, ?_⟩⟩
    · exact (hFst s).trans ((congrArg (fun a ↦ l.app (op ⦋n⦌) (ULift.up a)) hs₁).trans hz.1)
    · exact (hSnd s).trans (congrArg ULift.up hs₂)

/-- The existing comparison with the pullback of pointed spaces is an
isomorphism in the right-fibration orientation. -/
theorem isIso_strictKanDiagramPointedComparison (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    IsIso (strictKanDiagramPointedComparison F hF) := by
  let : IsIso (strictPointedRightComparison F hF) := strictPointedRightComparison_isIso F hF
  unfold strictKanDiagramPointedComparison
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem strictPointedRightSliceLeg_isPullback (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    IsPullback (strictPointedRightSliceLeg F hF)
      (largeLift.map (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).hom)
      (opFunctor.map pointedSpacesProjection) (opFunctor.map (strictKanDiagramNerve F hF)) := by
  let : IsIso (strictKanDiagramPointedComparison F hF) := isIso_strictKanDiagramPointedComparison F hF
  refine (IsPullback.of_hasPullback _ _).of_iso (asIso (strictKanDiagramPointedComparison F hF)).symm
    pointedSpacesSliceOppositeIso.symm (Iso.refl _) spacesNerveOppositeIso.symm ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom, asIso_inv, strictPointedRightSliceLeg, IsIso.inv_hom_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv]
    exact ((IsIso.inv_comp_eq _).2 (strictKanDiagramPointedComparison_projection F hF).symm).symm
  · simp only [Iso.symm_hom]
    apply (cancel_mono spacesNerveOppositeIso.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      ← pointedSpacesSliceOppositeIso_projection, Iso.inv_hom_id_assoc]
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp, strictKanDiagramPointedBase, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, spacesNerveOppositeIso]

set_option backward.isDefEq.respectTransparency false in
private theorem strictPointedLeftLeg_isPullback (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    IsPullback
      (opFunctor.map (strictPointedRightSliceLeg F hF) ≫
        (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex)).hom)
      (opFunctor.map (largeLift.map (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).hom) ≫
        (opFunctorCompOpFunctorIso.app (largeLift.obj (nerve C))).hom)
      pointedSpacesProjection (strictKanDiagramNerve F hF) := by
  let : PreservesLimits opFunctor.{u + 1} := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  refine ((strictPointedRightSliceLeg_isPullback F hF).map opFunctor).of_iso (Iso.refl _)
    (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex))
    (opFunctorCompOpFunctorIso.app (largeLift.obj (nerve C)))
    (opFunctorCompOpFunctorIso.app spaces) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact opFunctorCompOpFunctorIso.hom.naturality pointedSpacesProjection
  · exact opFunctorCompOpFunctorIso.hom.naturality (strictKanDiagramNerve F hF)

/-- The left-facing comparison with the actual pointed-space pullback
along the spaces-valued nerve is an isomorphism over that nerve. -/
theorem isIso_strictKanDiagramPointedLeftComparison (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    IsIso (strictKanDiagramPointedLeftComparison F hF) := by
  let h := strictPointedLeftLeg_isPullback F hF
  have he : h.isoPullback.hom = strictKanDiagramPointedLeftComparison F hF := by
    apply pullback.hom_ext
    · exact h.isoPullback_hom_fst.trans (pullback.lift_fst _ _ _).symm
    · exact h.isoPullback_hom_snd.trans (strictKanDiagramPointedLeftComparison_projection F hF).symm
  rw [← he]
  infer_instance

end

end HigherToposTheory.RelativeNerve
