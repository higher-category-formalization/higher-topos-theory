module

public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.IdentityQuillenEquivalence
public import HigherToposTheory.Chapter1.ReedySieveColimitComparison

import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The identity between the projective, Reedy and injective model structures

[HTT Remark A.2.9.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=863),
April 2017, printed p. 845. On diagrams indexed by a Reedy category the identity is a left
Quillen equivalence from the projective to the Reedy model structure and from the Reedy to
the injective one.

The weak equivalences are objectwise in all three cases, so the content is in two
containments between classes of cofibrations.

* A projective cofibration satisfies the latching condition (C) of HTT A.2.9.19. A lifting
  problem for the relative latching map at `j` against `p : X ⟶ Y` is a lifting problem of
  diagrams against a map whose component at `i` is a product over all arrows `i ⟶ j`: the
  factor is the identity of `X` if the arrow factors through a latching index, and `p`
  otherwise. This uses products of the size of the morphism types and no condition on the
  endomorphisms.
* A map with condition (C) is an objectwise cofibration, by the corrected HTT Lemma
  A.2.9.20. This uses that distinguished right endomorphisms are identities.

The Reedy model structure enters as any model structure `M` with the cofibrations (C) and the
objectwise weak equivalences (W). These two classes determine `M`. If all distinguished
endomorphisms are identities, the corrected HTT Proposition A.2.9.19 says that `M` exists and
that its fibrations are given by the matching condition (F). For the printed definition of a
Reedy category there may be no model structure with (C), (F) and (W), see
`Examples/ReedyModelCounterexample.lean` and
[Hub #2852](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2852).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.ReedyCategory

universe u v w z

variable {J : Type u} [Category.{v} J]

section LatchingFactorizations

variable (R : ReedyCategory J)

private theorem latching_domain_ne {j : J} {x y : J} (a : y ⟶ j) (ha : R.right a) (hy : y ≠ j)
    (r : x ⟶ y) (hr : R.right r) : x ≠ j := by
  rintro rfl
  exact R.wellFounded_step.asymmetric _ _ (reedyStep_iff.2 ⟨hy.symm, Or.inl ⟨r, hr⟩⟩)
    (reedyStep_iff.2 ⟨hy, Or.inl ⟨a, ha⟩⟩)

-- The first factor of a right map is a right map if the second one is.
private theorem right_of_comp {x y t : J} {f : x ⟶ y} {p : y ⟶ t}
    (hp : R.right p) (hfp : R.right (f ≫ p)) : R.right f := by
  refine (R.factorizationSystem.right_iff f).2 fun X Y i hi ↦
    hasUniqueLiftingProperty_iff.2 fun s t sq ↦ ?_
  obtain ⟨d, hd, unique⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.right_iff _).1 hfp i hi)
    (⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩ : CommSq s i (f ≫ p) (t ≫ p))
  obtain ⟨e, _, he⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.right_iff _).1 hp i hi)
    (⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩ : CommSq (s ≫ f) i p (t ≫ p))
  exact ⟨d, ⟨hd.1, (he _ ⟨by rw [← Category.assoc, hd.1], by rw [Category.assoc, hd.2]⟩).trans
    (he _ ⟨sq.w.symm, rfl⟩).symm⟩, fun k hk ↦ unique k ⟨hk.1, by rw [← Category.assoc, hk.2]⟩⟩

/-- The arrows into `j` which factor through a latching index at `j`. -/
private def FactorsThroughLatching {i j : J} (u : i ⟶ j) : Prop :=
  ∃ (a : (R.latchingObjects j).FullSubcategory) (k : i ⟶ a.obj.left.obj), k ≫ a.obj.hom.hom = u

variable {R}

private theorem FactorsThroughLatching.precomp {i i' j : J} {u : i' ⟶ j}
    (h : R.FactorsThroughLatching u) (t : i ⟶ i') : R.FactorsThroughLatching (t ≫ u) := by
  obtain ⟨a, k, rfl⟩ := h
  exact ⟨a, t ≫ k, Category.assoc _ _ _⟩

variable {A : Type w} [Category.{z} A] [HasColimitsOfSize.{v, max u v} A] {F G : J ⥤ A}

variable (G) in
/-- The leg of the latching colimit, with its source written as a value of the diagram. -/
private noncomputable def latchingLeg {j : J} (a : (R.latchingObjects j).FullSubcategory) :
    G.obj a.obj.left.obj ⟶ colimit (rightSieveDiagram G (R.latchingObjects j)) :=
  colimit.ι (rightSieveDiagram G (R.latchingObjects j)) a

private theorem map_latchingLeg {j : J} {a b : (R.latchingObjects j).FullSubcategory}
    (g : a ⟶ b) : G.map g.hom.left.hom ≫ latchingLeg G b = latchingLeg G a :=
  colimit.w (rightSieveDiagram G (R.latchingObjects j)) g

private theorem latchingLeg_latchingMap {j : J} (a : (R.latchingObjects j).FullSubcategory) :
    latchingLeg G a ≫ latchingMap G R j = G.map a.obj.hom.hom :=
  latchingMap_ι G R j a

private theorem latchingLeg_colimitMap (f : F ⟶ G) {j : J}
    (a : (R.latchingObjects j).FullSubcategory) :
    latchingLeg F a ≫ rightSieveColimitMap f (R.latchingObjects j) =
      f.app a.obj.left.obj ≫ latchingLeg G a :=
  rightSieveColimitMap_ι f _ a

/-- The map to the latching object does not depend on the factorization. -/
private theorem map_latchingLeg_eq {i j : J} (a b : (R.latchingObjects j).FullSubcategory)
    (k : i ⟶ a.obj.left.obj) (l : i ⟶ b.obj.left.obj)
    (h : k ≫ a.obj.hom.hom = l ≫ b.obj.hom.hom) :
    G.map k ≫ latchingLeg G a = G.map l ≫ latchingLeg G b := by
  obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData k
  have hda : R.right (d.p ≫ a.obj.hom.hom) := R.right.comp_mem _ _ d.hp a.obj.hom.property
  have sq : CommSq l d.i b.obj.hom.hom (d.p ≫ a.obj.hom.hom) :=
    ⟨by rw [← Category.assoc, d.fac, h]⟩
  obtain ⟨g, ⟨hg₁, hg₂⟩, _⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff _).1 d.hi _ b.obj.hom.property) sq
  have hg : R.right g := R.right_of_comp b.obj.hom.property (hg₂.symm ▸ hda)
  let c : (R.latchingObjects j).FullSubcategory :=
    ⟨Over.mk (Y := (⟨d.Z⟩ : WideSubcategory R.right)) ⟨d.p ≫ a.obj.hom.hom, hda⟩,
      R.latching_domain_ne a.obj.hom.hom a.obj.hom.property a.property d.p d.hp⟩
  let p : c ⟶ a := ObjectProperty.homMk (Over.homMk ⟨d.p, d.hp⟩ rfl)
  let q : c ⟶ b := ObjectProperty.homMk (Over.homMk ⟨g, hg⟩ (WideSubcategory.hom_ext _ hg₂))
  have hp : G.map d.p ≫ latchingLeg G a = latchingLeg G c := map_latchingLeg p
  have hq : G.map g ≫ latchingLeg G b = latchingLeg G c := map_latchingLeg q
  rw [← d.fac, ← hg₁, G.map_comp, G.map_comp, Category.assoc, Category.assoc, hp, hq]

variable (G) in
/-- The value of a diagram at the source of an arrow which factors through a latching
index maps to the latching object. -/
private noncomputable def toLatching {i j : J} (u : i ⟶ j) (h : R.FactorsThroughLatching u) :
    G.obj i ⟶ colimit (rightSieveDiagram G (R.latchingObjects j)) :=
  G.map h.choose_spec.choose ≫ latchingLeg G h.choose

private theorem toLatching_eq {i j : J} {u : i ⟶ j} (h : R.FactorsThroughLatching u)
    (a : (R.latchingObjects j).FullSubcategory) (k : i ⟶ a.obj.left.obj)
    (hk : k ≫ a.obj.hom.hom = u) :
    toLatching G u h = G.map k ≫ latchingLeg G a :=
  map_latchingLeg_eq _ _ _ _ (h.choose_spec.choose_spec.trans hk.symm)

private theorem map_toLatching {i i' j : J} (t : i ⟶ i') (u : i' ⟶ j)
    (h : R.FactorsThroughLatching u) :
    G.map t ≫ toLatching G u h = toLatching G (t ≫ u) (h.precomp t) := by
  have h₀ := h
  obtain ⟨a, k, hk⟩ := h₀
  rw [toLatching_eq h a k hk, toLatching_eq (h.precomp t) a (t ≫ k)
    (by rw [Category.assoc, hk]), G.map_comp, Category.assoc]

private theorem toLatching_latchingMap {i j : J} (u : i ⟶ j) (h : R.FactorsThroughLatching u) :
    toLatching G u h ≫ latchingMap G R j = G.map u := by
  have h₀ := h
  obtain ⟨a, k, hk⟩ := h₀
  rw [toLatching_eq h a k hk, Category.assoc, latchingLeg_latchingMap, ← G.map_comp, hk]

private theorem toLatching_colimitMap (f : F ⟶ G) {i j : J}
    (u : i ⟶ j) (h : R.FactorsThroughLatching u) :
    toLatching F u h ≫ rightSieveColimitMap f (R.latchingObjects j) =
      f.app i ≫ toLatching G u h := by
  have h₀ := h
  obtain ⟨a, k, hk⟩ := h₀
  rw [toLatching_eq h a k hk, toLatching_eq h a k hk, Category.assoc, latchingLeg_colimitMap,
    ← Category.assoc, f.naturality, Category.assoc]

end LatchingFactorizations

section TestDiagram

variable {A : Type w} [Category.{z} A] {X Y : A} (p : X ⟶ Y)

/-- The domain of `p` for the value `true`, its codomain for `false`. -/
private def switch (_ : X ⟶ Y) : Bool → A
  | true => X
  | false => Y

/-- The map between two values of `switch`: an identity or `p`. -/
private def switchMap : (s t : Bool) → (s = true → t = true) → (switch p t ⟶ switch p s)
  | true, true, _ => 𝟙 X
  | false, true, _ => p
  | false, false, _ => 𝟙 Y
  | true, false, h => absurd (h rfl) Bool.false_ne_true

private theorem switchMap_refl (s : Bool) (h : s = true → s = true) :
    switchMap p s s h = 𝟙 _ := by
  cases s <;> rfl

private theorem switchMap_trans (r s t : Bool) (h : r = true → s = true)
    (h' : s = true → t = true) :
    switchMap p s t h' ≫ switchMap p r s h = switchMap p r t (h' ∘ h) := by
  cases r <;> cases s <;> cases t <;>
    first
    | exact absurd (h rfl) Bool.false_ne_true
    | exact absurd (h' rfl) Bool.false_ne_true
    | exact Category.id_comp _
    | exact Category.comp_id _

private def switchFrom : (s : Bool) → (X ⟶ switch p s)
  | true => 𝟙 X
  | false => p

private def switchTo : (s : Bool) → (switch p s ⟶ Y)
  | true => p
  | false => 𝟙 Y

private theorem switchFrom_map (s t : Bool) (h : s = true → t = true) :
    switchFrom p t ≫ switchMap p s t h = switchFrom p s := by
  cases s <;> cases t
  · exact Category.comp_id _
  · exact Category.id_comp _
  · exact absurd (h rfl) Bool.false_ne_true
  · exact Category.id_comp _

private theorem switchFrom_to (s : Bool) : switchFrom p s ≫ switchTo p s = p := by
  cases s
  · exact Category.comp_id _
  · exact Category.id_comp _

/-- A map to a value of `switch` from a map to `Y` and a map to `X` in the case `true`. -/
private def toSwitch {Z : A} (n : Z ⟶ Y) : (s : Bool) → (s = true → (Z ⟶ X)) → (Z ⟶ switch p s)
  | true, m => m rfl
  | false, _ => n

private theorem toSwitch_to {Z : A} (n : Z ⟶ Y) (s : Bool) (m : s = true → (Z ⟶ X))
    (hm : ∀ h, m h ≫ p = n) : toSwitch p n s m ≫ switchTo p s = n := by
  cases s
  · exact Category.comp_id n
  · exact hm rfl

private theorem eq_of_comp_switchFrom {Z : A} (n : Z ⟶ Y) (s : Bool) (m : s = true → (Z ⟶ X))
    (hs : s = true) {g : Z ⟶ X} (h : g ≫ switchFrom p s = toSwitch p n s m) : g = m hs := by
  subst hs
  exact (Category.comp_id g).symm.trans h

private theorem comp_toSwitch_eq {Z W : A} (g : W ⟶ Z) (n : Z ⟶ Y) (s : Bool)
    (m : s = true → (Z ⟶ X)) (n' : W ⟶ X) (hn : g ≫ n = n' ≫ p) (hm : ∀ h, g ≫ m h = n') :
    g ≫ toSwitch p n s m = n' ≫ switchFrom p s := by
  cases s
  · exact hn
  · exact (hm rfl).trans (Category.comp_id _).symm

private theorem comp_toSwitch {Z W : A} (g : W ⟶ Z) (n : Z ⟶ Y) (s t : Bool)
    (h : s = true → t = true) (m : s = true → (Z ⟶ X)) (n' : W ⟶ Y) (m' : t = true → (W ⟶ X))
    (hn : g ≫ n = n') (hm : ∀ hs, g ≫ m hs = m' (h hs)) (hm' : ∀ ht, m' ht ≫ p = n') :
    g ≫ toSwitch p n s m = toSwitch p n' t m' ≫ switchMap p s t h := by
  cases s <;> cases t
  · exact hn.trans (Category.comp_id _).symm
  · exact hn.trans (hm' rfl).symm
  · exact absurd (h rfl) Bool.false_ne_true
  · exact (hm rfl).trans (Category.comp_id _).symm

variable [HasProducts.{v} A] {j : J} (S : ∀ ⦃i : J⦄, (i ⟶ j) → Bool)
  (hS : ∀ ⦃i i' : J⦄ (t : i ⟶ i') (u : i' ⟶ j), S u = true → S (t ≫ u) = true)

omit [HasProducts.{v} A] in
private theorem π_switchMap_congr {i : J} [HasProduct fun u : i ⟶ j ↦ switch p (S u)]
    {u u' : i ⟶ j} (e : u = u') (r : Bool) (h : r = true → S u = true)
    (h' : r = true → S u' = true) :
    Pi.π (fun u : i ⟶ j ↦ switch p (S u)) u ≫ switchMap p r (S u) h =
      Pi.π (fun u : i ⟶ j ↦ switch p (S u)) u' ≫ switchMap p r (S u') h' := by
  subst e
  rfl

/-- The diagram whose value at `i` is the product over the arrows `u : i ⟶ j` of `X` if
`u` belongs to the sieve `S`, and of `Y` otherwise. -/
private noncomputable def switchDiagram : J ⥤ A where
  obj i := ∏ᶜ fun u : i ⟶ j ↦ switch p (S u)
  map t := Pi.lift fun u ↦ Pi.π _ (t ≫ u) ≫ switchMap p (S u) (S (t ≫ u)) (hS t u)
  map_id i := by
    refine Pi.hom_ext _ _ fun u ↦ (Pi.lift_comp_π _ _).trans ?_
    refine (π_switchMap_congr p S (Category.id_comp u) _ _ id).trans ?_
    rw [switchMap_refl, Category.comp_id, Category.id_comp]
  map_comp t t' := by
    refine Pi.hom_ext _ _ fun u ↦ (Pi.lift_comp_π _ _).trans ?_
    refine (π_switchMap_congr p S (Category.assoc t t' u) _ _
      (hS t (t' ≫ u) ∘ hS t' u)).trans ?_
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.assoc, switchMap_trans]

private noncomputable def switchπ {i : J} (u : i ⟶ j) :
    (switchDiagram p S hS).obj i ⟶ switch p (S u) :=
  Pi.π (fun u : i ⟶ j ↦ switch p (S u)) u

private theorem switch_hom_ext {i : J} {Z : A} {g h : Z ⟶ (switchDiagram p S hS).obj i}
    (e : ∀ u : i ⟶ j, g ≫ switchπ p S hS u = h ≫ switchπ p S hS u) : g = h :=
  Pi.hom_ext _ _ e

private theorem switchDiagram_map_π {i i' : J} (t : i ⟶ i') (u : i' ⟶ j) :
    (switchDiagram p S hS).map t ≫ switchπ p S hS u =
      switchπ p S hS (t ≫ u) ≫ switchMap p (S u) (S (t ≫ u)) (hS t u) :=
  Pi.lift_comp_π _ _

private noncomputable def switchLift {i : J} {Z : A} (g : ∀ u : i ⟶ j, Z ⟶ switch p (S u)) :
    Z ⟶ (switchDiagram p S hS).obj i :=
  Pi.lift g

private theorem switchLift_π {i : J} {Z : A} (g : ∀ u : i ⟶ j, Z ⟶ switch p (S u))
    (u : i ⟶ j) : switchLift p S hS g ≫ switchπ p S hS u = g u :=
  Pi.lift_comp_π _ _

variable (X j) in
/-- The diagram whose value at `i` is the power of `X` by the arrows `i ⟶ j`. -/
private noncomputable def powerDiagram : J ⥤ A where
  obj i := ∏ᶜ fun _ : i ⟶ j ↦ X
  map t := Pi.lift fun u ↦ Pi.π _ (t ≫ u)
  map_id i := by
    refine Pi.hom_ext _ _ fun u ↦ (Pi.lift_comp_π _ _).trans ?_
    rw [Category.id_comp, Category.id_comp]
  map_comp t t' := by
    refine Pi.hom_ext _ _ fun u ↦ (Pi.lift_comp_π _ _).trans ?_
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]

variable (X) in
private noncomputable def powerπ {i : J} (u : i ⟶ j) : (powerDiagram X j).obj i ⟶ X :=
  Pi.π (fun _ : i ⟶ j ↦ X) u

private theorem power_hom_ext {i : J} {Z : A} {g h : Z ⟶ (powerDiagram X j).obj i}
    (e : ∀ u : i ⟶ j, g ≫ powerπ X u = h ≫ powerπ X u) : g = h :=
  Pi.hom_ext _ _ e

private theorem powerDiagram_map_π {i i' : J} (t : i ⟶ i') (u : i' ⟶ j) :
    (powerDiagram X j).map t ≫ powerπ X u = powerπ X (t ≫ u) :=
  Pi.lift_comp_π _ _

private noncomputable def powerLift {i : J} {Z : A} (g : (i ⟶ j) → (Z ⟶ X)) :
    Z ⟶ (powerDiagram X j).obj i :=
  Pi.lift g

private theorem powerLift_π {i : J} {Z : A} (g : (i ⟶ j) → (Z ⟶ X)) (u : i ⟶ j) :
    powerLift g ≫ powerπ X u = g u :=
  Pi.lift_comp_π _ _

private noncomputable def switchTestApp (i : J) :
    (powerDiagram X j).obj i ⟶ (switchDiagram p S hS).obj i :=
  Limits.Pi.map fun u ↦ switchFrom p (S u)

private theorem switchTestApp_π {i : J} (u : i ⟶ j) :
    switchTestApp p S hS i ≫ switchπ p S hS u =
      powerπ X u ≫ switchFrom p (S u) :=
  Pi.map_π _ _

/-- The test map: `p` on the factors outside `S`, the identity of `X` on the others. -/
private noncomputable def switchTest : powerDiagram X j ⟶ switchDiagram p S hS where
  app i := switchTestApp p S hS i
  naturality i i' t := by
    refine switch_hom_ext p S hS fun u ↦ ?_
    rw [Category.assoc, Category.assoc, switchTestApp_π, switchDiagram_map_π,
      ← Category.assoc, powerDiagram_map_π, ← Category.assoc, switchTestApp_π, Category.assoc,
      switchFrom_map]

/-- The test map lies objectwise in each class which contains `p` and the identities and
is stable under products. -/
private theorem switchTest_mem (P : MorphismProperty A) [P.ContainsIdentities]
    (hP : ∀ I : Type v, P.IsStableUnderProductsOfShape I) (hp : P p) :
    P.functorCategory J (switchTest p S hS) := by
  intro i
  have := hP (i ⟶ j)
  refine P.limMap _ fun ⟨u⟩ ↦ ?_
  change P (switchFrom p (S u))
  cases S u
  · exact hp
  · exact P.id_mem X

end TestDiagram

section ProjectiveToReedy

variable {A : Type w} [Category.{z} A] [HasColimitsOfSize.{v, max u v} A] [HasPushouts A]
  [HasProducts.{v} A] {F G : J ⥤ A}

open scoped Classical in
/-- A lifting problem for a relative latching map against `p` is a lifting problem for the
original transformation against a map of diagrams which is objectwise a product of copies of
`p` and of identities. This holds for the printed Reedy categories without any condition
on their distinguished endomorphisms. -/
theorem relativeLatchingMap_hasLiftingProperty_of_diagram (R : ReedyCategory J) (f : F ⟶ G)
    (j : J) {X Y : A} (p : X ⟶ Y) (P : MorphismProperty A) [P.ContainsIdentities]
    (hP : ∀ I : Type v, P.IsStableUnderProductsOfShape I) (hp : P p)
    (hf : (P.functorCategory J).llp f) :
    HasLiftingProperty (relativeLatchingMap f R j) p := by
  refine ⟨fun {α β} sq ↦ ?_⟩
  let α₀ : F.obj j ⟶ X := pushout.inl _ _ ≫ α
  let α₁ : colimit (rightSieveDiagram G (R.latchingObjects j)) ⟶ X := pushout.inr _ _ ≫ α
  have hα₀ : α₀ ≫ p = f.app j ≫ β := by
    simp only [α₀, Category.assoc, sq.w, relativeLatchingMap, pushout.inl_desc_assoc]
  have hα₁ : α₁ ≫ p = latchingMap G R j ≫ β := by
    simp only [α₁, Category.assoc, sq.w, relativeLatchingMap, pushout.inr_desc_assoc]
  have hα : latchingMap F R j ≫ α₀ = rightSieveColimitMap f (R.latchingObjects j) ≫ α₁ :=
    pushout.condition_assoc _
  let S ⦃i : J⦄ (u : i ⟶ j) : Bool := decide (R.FactorsThroughLatching u)
  have hS ⦃i i' : J⦄ (t : i ⟶ i') (u : i' ⟶ j) (h : S u = true) : S (t ≫ u) = true :=
    decide_eq_true ((of_decide_eq_true h).precomp t)
  have hm {i : J} (u : i ⟶ j) (h : S u = true) :
      (toLatching G u (of_decide_eq_true h) ≫ α₁) ≫ p = G.map u ≫ β := by
    rw [Category.assoc, hα₁, ← Category.assoc, toLatching_latchingMap]
  let top : F ⟶ powerDiagram X j :=
    { app i := powerLift fun u ↦ F.map u ≫ α₀
      naturality i i' t := by
        refine power_hom_ext fun u ↦ ?_
        rw [Category.assoc, Category.assoc, powerLift_π, powerDiagram_map_π, powerLift_π,
          F.map_comp, Category.assoc] }
  let bottomAt {i : J} (u : i ⟶ j) : G.obj i ⟶ switch p (S u) :=
    toSwitch p (G.map u ≫ β) (S u) fun h ↦ toLatching G u (of_decide_eq_true h) ≫ α₁
  let bottom : G ⟶ switchDiagram p S hS :=
    { app i := switchLift p S hS fun u ↦ bottomAt u
      naturality i i' t := by
        refine switch_hom_ext p S hS fun u ↦ ?_
        rw [Category.assoc, Category.assoc, switchLift_π, switchDiagram_map_π, ← Category.assoc,
          switchLift_π]
        refine comp_toSwitch p (G.map t) _ (S u) (S (t ≫ u)) (hS t u) _ _ _
          (by rw [G.map_comp, Category.assoc]) (fun h ↦ ?_) (fun h ↦ hm _ h)
        rw [← Category.assoc, map_toLatching] }
  have sq' : CommSq top f (switchTest p S hS) bottom := by
    refine ⟨?_⟩
    ext i : 2
    refine switch_hom_ext p S hS fun u ↦ ?_
    change (powerLift _ ≫ switchTestApp p S hS i) ≫ _ = (f.app i ≫ switchLift p S hS _) ≫ _
    rw [Category.assoc, Category.assoc, switchTestApp_π, switchLift_π, ← Category.assoc,
      powerLift_π]
    refine (comp_toSwitch_eq p (f.app i) _ (S u) _ (F.map u ≫ α₀) ?_ fun h ↦ ?_).symm
    · rw [Category.assoc, hα₀, ← Category.assoc, ← Category.assoc, f.naturality]
    · rw [← Category.assoc, ← toLatching_colimitMap, Category.assoc, ← hα, ← Category.assoc,
        toLatching_latchingMap]
  have := hf _ (switchTest_mem p S hS P hP hp)
  let l := sq'.lift
  have hl₁ : f.app j ≫ l.app j = powerLift fun u ↦ F.map u ≫ α₀ :=
    NatTrans.congr_app sq'.fac_left j
  have hl₂ {i : J} (u : i ⟶ j) :
      (l.app i ≫ powerπ X u) ≫ switchFrom p (S u) = bottomAt u := by
    have h : l.app i ≫ switchTestApp p S hS i = switchLift p S hS fun u ↦ bottomAt u :=
      NatTrans.congr_app sq'.fac_right i
    rw [Category.assoc, ← switchTestApp_π p S hS, ← Category.assoc, h, switchLift_π]
  refine ⟨⟨⟨l.app j ≫ powerπ X (𝟙 j), ?_, ?_⟩⟩⟩
  · apply pushout.hom_ext
    · rw [relativeLatchingMap, pushout.inl_desc_assoc, ← Category.assoc, hl₁, powerLift_π,
        F.map_id, Category.id_comp]
    · rw [relativeLatchingMap, pushout.inr_desc_assoc]
      apply colimit.hom_ext
      intro a
      change latchingLeg G a ≫ _ = latchingLeg G a ≫ α₁
      have ha : R.FactorsThroughLatching a.obj.hom.hom := ⟨a, 𝟙 _, Category.id_comp _⟩
      have h := eq_of_comp_switchFrom p _ _ _ (decide_eq_true ha) (hl₂ a.obj.hom.hom)
      rw [toLatching_eq ha a (𝟙 _) (Category.id_comp _), G.map_id, Category.id_comp] at h
      rw [← h, ← Category.assoc, latchingLeg_latchingMap, ← Category.assoc, l.naturality,
        Category.assoc, powerDiagram_map_π, Category.comp_id]
  · have h := hl₂ (𝟙 j) =≫ switchTo p (S (𝟙 j))
    rw [Category.assoc, switchFrom_to, toSwitch_to p _ _ _ (hm _), G.map_id,
      Category.id_comp] at h
    exact h

end ProjectiveToReedy

section Containments

variable {A : Type w} [Category.{z} A] [ModelCategory A] [HasColimitsOfSize.{v, max u v} A]
  {F G : J ⥤ A} {f : F ⟶ G}

/-- Every projective cofibration of diagrams on a Reedy category satisfies condition (C)
of HTT A.2.9.19: its relative latching maps are cofibrations. -/
theorem cofibration_relativeLatchingMap_of_projective [HasProducts.{v} A] (R : ReedyCategory J)
    (hf : projectiveCofibrations J A f) (j : J) : Cofibration (relativeLatchingMap f R j) := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro X Y p hp
  exact R.relativeLatchingMap_hasLiftingProperty_of_diagram f j p (trivialFibrations A)
    (fun _ ↦ inferInstance) hp fun _ _ q hq ↦ hf q ⟨fun i ↦ (hq i).1, fun i ↦ (hq i).2⟩

/-- A map of diagrams with the left lifting property against all projective fibrations
satisfies condition (WC) of HTT A.2.9.19. -/
theorem trivialCofibrations_relativeLatchingMap_of_projective [HasProducts.{v} A]
    (R : ReedyCategory J) (hf : (projectiveFibrations J A).llp f) (j : J) :
    trivialCofibrations A (relativeLatchingMap f R j) := by
  rw [← fibrations_llp]
  intro X Y p hp
  exact R.relativeLatchingMap_hasLiftingProperty_of_diagram f j p (fibrations A)
    (fun _ ↦ inferInstance) hp hf

variable {R : ReedyCategory J}

private theorem isRightSieve_latchingObjects (j : J) : IsRightSieve (R.latchingObjects j) :=
  fun _ b g hb ↦ R.latching_domain_ne b.hom.hom b.hom.property hb g.left.hom g.left.property

private theorem cofibration_latchingColimitMap (hEnd : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    (hf : ∀ j, Cofibration (relativeLatchingMap f R j)) (j : J) :
    Cofibration (rightSieveColimitMap f (R.latchingObjects j)) := by
  let I₀ : ObjectProperty (R.RightSlice j) := ⊥
  have hI₀ : ∀ a, I₀ a → R.latchingObjects j a := fun _ h ↦ h.elim
  have : IsEmpty I₀.FullSubcategory := ⟨fun a ↦ a.property⟩
  have hInit (D : J ⥤ A) : IsInitial (colimit (rightSieveDiagram D I₀)) :=
    (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
  have : IsIso (rightSieveColimitMap f I₀) := by
    rw [(hInit F).hom_ext (rightSieveColimitMap f I₀) ((hInit F).uniqueUpToIso (hInit G)).hom]
    infer_instance
  have h := cofibration_rightSieveComparison (fun _ _ _ hb ↦ hb.elim)
    (isRightSieve_latchingObjects j) hI₀ hEnd f fun a _ ↦ (cofibration_iff _).1 (hf _)
  have hfac : pushout.inl (rightSieveInclusionMap F hI₀) (rightSieveColimitMap f I₀) ≫
      rightSieveComparison f hI₀ = rightSieveColimitMap f (R.latchingObjects j) :=
    pushout.inl_desc _ _ _
  rw [← hfac]
  have : Cofibration (rightSieveComparison f hI₀) := (cofibration_iff _).2 h
  infer_instance

/-- If the distinguished right endomorphisms are identities, a map which satisfies
condition (C) of HTT A.2.9.19 is an objectwise cofibration. -/
theorem injectiveCofibrations_of_relativeLatchingMap
    (hEnd : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    (hf : ∀ j, Cofibration (relativeLatchingMap f R j)) : injectiveCofibrations J A f := by
  rw [injectiveCofibrations_iff]
  intro j
  have := cofibration_latchingColimitMap hEnd hf j
  have := hf j
  have hfac : pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j)) ≫
      relativeLatchingMap f R j = f.app j := pushout.inl_desc _ _ _
  rw [← hfac]
  infer_instance

end Containments

section Comparison

variable {A : Type w} [Category.{z} A] [ModelCategory A] [HasColimitsOfSize.{v, max u v} A]
  {R : ReedyCategory J}

/-- The first half of HTT Remark A.2.9.23. The identity is a left Quillen equivalence from
each projective model structure to each model structure with the Reedy cofibrations and the
objectwise weak equivalences. Neither structure has to be combinatorial. -/
theorem identity_quillenEquivalence_projective_reedy [HasProducts.{v} A]
    (P M : ModelCategory (J ⥤ A))
    (hP : letI := P
      cofibrations (J ⥤ A) = projectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hM : letI := M
      (∀ ⦃F G : J ⥤ A⦄ (f : F ⟶ G),
        Cofibration f ↔ ∀ j : J, Cofibration (relativeLatchingMap f R j)) ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A) :
    ∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ P M _ _ Adjunction.id,
      (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence := by
  refine identity_quillenEquivalence_of_cofibrations_le P M ?_ (hP.2.trans hM.2.symm)
  intro F G f hf
  rw [hP.1] at hf
  exact (letI := M; cofibration_iff f).1
    ((hM.1 f).2 (R.cofibration_relativeLatchingMap_of_projective hf))

/-- The second half of HTT Remark A.2.9.23, for a Reedy category whose distinguished right
endomorphisms are identities. The identity is a left Quillen equivalence from each model
structure with the Reedy cofibrations and the objectwise weak equivalences to each
injective model structure. -/
theorem identity_quillenEquivalence_reedy_injective
    (hEnd : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    (M N : ModelCategory (J ⥤ A))
    (hM : letI := M
      (∀ ⦃F G : J ⥤ A⦄ (f : F ⟶ G),
        Cofibration f ↔ ∀ j : J, Cofibration (relativeLatchingMap f R j)) ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hN : letI := N
      cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A) :
    ∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ M N _ _ Adjunction.id,
      (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence := by
  refine identity_quillenEquivalence_of_cofibrations_le M N ?_ (hM.2.trans hN.2.symm)
  intro F G f hf
  rw [hN.1]
  exact injectiveCofibrations_of_relativeLatchingMap hEnd
    ((hM.1 f).1 ((letI := M; cofibration_iff f).2 hf))

end Comparison

section Combinatorial

variable {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]
  [IsLocallyPresentable.{w} A]

/-- Corrected HTT Remark A.2.9.23 for a combinatorial model category `A`. The projective and
injective model structures `P` and `N` of HTT A.2.8.2 exist, and the identity of the diagram
category is a left Quillen equivalence from `P` to each model structure `M` with the Reedy
cofibrations and the objectwise weak equivalences, and from `M` to `N`. The existence of `M`
is the corrected HTT A.2.9.19 and is a hypothesis here. -/
theorem exists_projective_injective_reedyQuillenEquivalences (R : ReedyCategory J)
    (hEnd : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    (I K : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} K]
    (hI : I.rlp = trivialFibrations A) (hK : K.rlp = fibrations A) :
    ∃ P N : ModelCategory (J ⥤ A),
      (letI := P
       cofibrations (J ⥤ A) = projectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = projectiveFibrations J A) ∧
      (letI := N
       cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
       weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
       fibrations (J ⥤ A) = injectiveFibrations J A) ∧
      ∀ M : ModelCategory (J ⥤ A),
        (letI := M
         (∀ ⦃F G : J ⥤ A⦄ (f : F ⟶ G),
           Cofibration f ↔ ∀ j : J, Cofibration (relativeLatchingMap f R j)) ∧
         weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A) →
        (∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ P M _ _ Adjunction.id,
          (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence) ∧
        ∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ M N _ _ Adjunction.id,
          (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence := by
  let : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
  have : HasProducts.{w} A := fun _ ↦ inferInstance
  obtain ⟨P, N, _, _, _, _, _, ⟨hPc, hPw, hPf, _⟩, ⟨hNc, hNw, hNf, _⟩⟩ :=
    exists_diagramModelStructures J A I K hI hK
  exact ⟨P, N, ⟨hPc, hPw, hPf⟩, ⟨hNc, hNw, hNf⟩, fun M hM ↦
    ⟨identity_quillenEquivalence_projective_reedy P M ⟨hPc, hPw⟩ hM,
      identity_quillenEquivalence_reedy_injective hEnd M N hM ⟨hNc, hNw⟩⟩⟩

end Combinatorial

end HigherToposTheory.ReedyCategory
