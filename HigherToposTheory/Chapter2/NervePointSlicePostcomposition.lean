module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import LeanFormalizations.Quasicategories.SimplicialThickeningJoin

/-!
# Postcomposition in point slices of the simplicial nerve

The point overcategory in [HTT Proposition 1.2.9.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=60)
consists of coherent simplices with a prescribed final vertex. An arrow out
of that vertex keeps the entire prefix and postcomposes the hom maps from
prefix objects into the final vertex in the simplicial enrichment. This gives
the individual comparison maps for small products in the category of spaces
used in [HTT Proposition 5.3.3.3(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open EnrichedCategory SimplicialThickening
open LeanFormalizations.Quasicategories.EnrichedOver

section Thickening

variable {J : Type v} [LinearOrder J]
variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

private abbrev S := SimplicialThickening J

private theorem thickening_ext {a b : S (J := J)} (h : a.as = b.as) : a = b := by
  cases a
  cases b
  congr

@[implicit_reducible]
private def thickeningDecidableEq : DecidableEq (S (J := J)) := fun a b ↦
  decidable_of_iff (a.as = b.as) ⟨thickening_ext, congrArg SimplicialThickening.as⟩

attribute [local instance] thickeningDecidableEq

private def replaceObj (F : EnrichedFunctor SSet.{v} (S (J := J)) C)
    (t : S (J := J)) (Y : C) (a : S (J := J)) : C :=
  if a = t then Y else F.obj a

private def initialHom (a b : S (J := J)) (h : b.as < a.as) :
    IsInitial (a ⟶[SSet.{v}] b) :=
  SSet.isInitialOfNotNonempty fun ⟨p⟩ ↦ h.not_ge (Path.le (p.obj 0))

private def replaceMap (F : EnrichedFunctor SSet.{v} (S (J := J)) C)
    (t : S (J := J)) (ht : ∀ a : J, a ≤ t.as) {Y : C} (g : F.obj t ⟶ Y)
    (a b : S (J := J)) :
    (a ⟶[SSet.{v}] b) ⟶ (replaceObj F t Y a ⟶[SSet.{v}] replaceObj F t Y b) := by
  by_cases ha : a = t
  · by_cases hb : b = t
    · exact toUnit _ ≫ eId SSet.{v} Y ≫ eqToHom (by simp [replaceObj, ha, hb])
    · exact (initialHom a b (ha ▸ (ht b.as).lt_of_ne (fun h ↦ hb (thickening_ext h)))).to _
  · by_cases hb : b = t
    · exact F.map a b ≫ eHomWhiskerLeft SSet.{v} (F.obj a) (eqToHom (congrArg F.obj hb) ≫ g) ≫
        eqToHom (by simp [replaceObj, ha, hb])
    · exact F.map a b ≫ eqToHom (by simp [replaceObj, ha, hb])

private theorem tensorHom_constRight {A B : SSet.{v}} {X Y : C} (f : A ⟶ (X ⟶[SSet.{v}] Y)) :
    (f ⊗ₘ (toUnit B ≫ eId SSet.{v} Y)) ≫ eComp SSet.{v} X Y Y = fst A B ≫ f := by
  let H := X ⟶[SSet.{v}] Y
  have h : H ◁ eId SSet.{v} Y ≫ eComp SSet.{v} X Y Y = (ρ_ H).hom := by
    apply (cancel_epi (ρ_ H).inv).mp
    rw [e_comp_id, Iso.inv_hom_id]
  rw [← tensorHom_comp_whiskerLeft_assoc, h, CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.tensorHom_fst]

private theorem thickening_eComp_to_self (a t : S (J := J)) :
    eComp SSet.{v} a t t = fst _ _ := by
  have hu : toUnit (t ⟶[SSet.{v}] t) ≫ eId SSet.{v} t = 𝟙 _ :=
    SimplicialThickening.hom_ext_of_subsingleton _ _
  simpa [hu] using
    (tensorHom_constRight (C := S (J := J)) (B := t ⟶[SSet.{v}] t)
      (𝟙 (a ⟶[SSet.{v}] t)))

private theorem transport_map_comp {A B D A' B' D' : C}
    (hA : A = A') (hB : B = B') (hD : D = D')
    {U V W : SSet.{v}} {r : U ⊗ V ⟶ W}
    {f : U ⟶ (A ⟶[SSet.{v}] B)} {g : V ⟶ (B ⟶[SSet.{v}] D)}
    {k : W ⟶ (A ⟶[SSet.{v}] D)}
    (h : r ≫ k = (f ⊗ₘ g) ≫ eComp SSet.{v} A B D) :
    r ≫ k ≫ eqToHom (by rw [hA, hD]) =
      ((f ≫ eqToHom (by rw [hA, hB])) ⊗ₘ (g ≫ eqToHom (by rw [hB, hD]))) ≫
        eComp SSet.{v} A' B' D' := by
  subst A' B' D'
  simpa only [eqToHom_refl, Category.comp_id] using h

/-- Replace the label at the greatest object, using enriched postcomposition
for the homs from the prefix to that object. -/

private def replaceGreatest (F : EnrichedFunctor SSet.{v} (S (J := J)) C)
    (t : S (J := J)) (ht : ∀ a : J, a ≤ t.as) {Y : C} (g : F.obj t ⟶ Y) :
    EnrichedFunctor SSet.{v} (S (J := J)) C where
  obj := replaceObj F t Y
  map := replaceMap F t ht g
  map_id a := by
    by_cases ha : a = t
    · subst a
      simp [replaceMap, replaceObj]
    · simp [replaceMap, replaceObj, ha]
  map_comp a b c := by
    by_cases ha : a = t
    · subst a
      by_cases hb : b = t
      · subst b
        by_cases hc : c = t
        · subst c
          let hY : Y = replaceObj F t Y t := (ite_eq_left rfl).symm
          let m := toUnit (t ⟶[SSet.{v}] t) ≫ eId SSet.{v} Y
          simp only [replaceMap]
          refine transport_map_comp (r := eComp SSet.{v} t t t) (f := m) (g := m) (k := m)
            hY hY hY ?_
          rw [thickening_eComp_to_self, tensorHom_constRight]
        · exact (IsInitial.ofStrict (snd _ _)
            (initialHom t c ((ht c.as).lt_of_ne (fun h ↦ hc (thickening_ext h))))).hom_ext _ _
      · exact (IsInitial.ofStrict (fst _ _)
          (initialHom t b ((ht b.as).lt_of_ne (fun h ↦ hb (thickening_ext h))))).hom_ext _ _
    · by_cases hb : b = t
      · subst b
        by_cases hc : c = t
        · subst c
          let hY : Y = replaceObj F t Y t := (ite_eq_left rfl).symm
          let hA : F.obj a = replaceObj F t Y a := (ite_eq_right ha).symm
          simp only [replaceMap, dite_eq_right ha, eqToHom_refl, Category.id_comp]
          let m := F.map a t ≫ eHomWhiskerLeft SSet.{v} (F.obj a) g
          let n := toUnit (t ⟶[SSet.{v}] t) ≫ eId SSet.{v} Y
          refine transport_map_comp (r := eComp SSet.{v} a t t) (f := m) (g := n) (k := m)
            hA hY hY ?_
          rw [thickening_eComp_to_self]
          exact (tensorHom_constRight m).symm
        · exact (IsInitial.ofStrict (snd _ _)
            (initialHom t c ((ht c.as).lt_of_ne (fun h ↦ hc (thickening_ext h))))).hom_ext _ _
      · by_cases hc : c = t
        · subst c
          let hY : Y = replaceObj F t Y t := (ite_eq_left rfl).symm
          let hA : F.obj a = replaceObj F t Y a := (ite_eq_right ha).symm
          let hB : F.obj b = replaceObj F t Y b := (ite_eq_right hb).symm
          simp only [replaceMap, dite_eq_right ha, dite_eq_right hb, eqToHom_refl, Category.id_comp]
          refine transport_map_comp (r := eComp SSet.{v} a b t) (f := F.map a b)
            (g := F.map b t ≫ eHomWhiskerLeft SSet.{v} (F.obj b) g)
            (k := F.map a t ≫ eHomWhiskerLeft SSet.{v} (F.obj a) g) hA hB hY ?_
          rw [F.map_comp_assoc, eComp_eHomWhiskerLeft, tensorHom_comp_whiskerLeft_assoc]
        · let hA : F.obj a = replaceObj F t Y a := (ite_eq_right ha).symm
          let hB : F.obj b = replaceObj F t Y b := (ite_eq_right hb).symm
          let hD : F.obj c = replaceObj F t Y c := (ite_eq_right hc).symm
          simp only [replaceMap, dite_eq_right ha, dite_eq_right hb, dite_eq_right hc]
          exact transport_map_comp hA hB hD (F.map_comp a b c)

private theorem replaceGreatest_precomp {K : Type v} [LinearOrder K]
    (k : J →o K) (F : EnrichedFunctor SSet.{v} (SimplicialThickening K) C)
    (t : S (J := J)) (ht : ∀ a : J, a ≤ t.as) (hk : ∀ b : K, b ≤ ((SimplicialThickening.functor k).obj t).as)
    (reflectsLast : ∀ a : J, k a = k t.as → a = t.as)
    {Y : C} (g : F.obj (SimplicialThickening.functor k |>.obj t) ⟶ Y) :
    replaceGreatest ((SimplicialThickening.functor k).comp SSet.{v} F) t ht g =
      (SimplicialThickening.functor k).comp SSet.{v}
        (replaceGreatest F ((SimplicialThickening.functor k).obj t) hk g) := by
  have reflect (a : S (J := J)) (ha : a ≠ t) :
      (SimplicialThickening.functor k).obj a ≠ (SimplicialThickening.functor k).obj t :=
    fun h ↦ ha (thickening_ext (reflectsLast a.as (congrArg SimplicialThickening.as h)))
  refine EnrichedFunctor.ext SSet.{v} (fun a ↦ ?_) fun a b ↦ ?_
  · by_cases ha : a = t
    · subst a
      simp only [replaceGreatest, EnrichedFunctor.comp_obj, replaceObj, ite_true]
    · simp only [replaceGreatest, EnrichedFunctor.comp_obj, replaceObj, ite_eq_right ha,
        ite_eq_right (reflect a ha)]
  · by_cases ha : a = t
    · subst a
      by_cases hb : b = t
      · subst b
        simp only [replaceGreatest, EnrichedFunctor.comp_map, replaceMap, dite_true,
          Category.assoc, CartesianMonoidalCategory.comp_toUnit_assoc]
        erw [CategoryTheory.eqToHom_trans]
        rfl
      · exact (initialHom t b ((ht b.as).lt_of_ne (fun h ↦ hb (thickening_ext h)))).hom_ext _ _
    · by_cases hb : b = t
      · subst b
        simp only [replaceGreatest, EnrichedFunctor.comp_map, replaceMap, dite_eq_right ha,
          dite_eq_right (reflect a ha), dite_true, eqToHom_refl]
        have hg : 𝟙 (F.obj ((SimplicialThickening.functor k).obj t)) ≫ g = g := Category.id_comp g
        erw [hg, Category.assoc, Category.assoc, Category.assoc, CategoryTheory.eqToHom_trans]
        rfl
      · simp only [replaceGreatest, EnrichedFunctor.comp_map, replaceMap, dite_eq_right ha,
          dite_eq_right hb, dite_eq_right (reflect a ha), dite_eq_right (reflect b hb)]
        erw [Category.assoc, CategoryTheory.eqToHom_trans, Category.assoc]

private theorem precomp_replaceGreatest {K : Type v} [LinearOrder K]
    (k : K →o J) (F : EnrichedFunctor SSet.{v} (S (J := J)) C)
    (t : S (J := J)) (ht : ∀ a : J, a ≤ t.as) (avoidsLast : ∀ b : K, k b ≠ t.as)
    {Y : C} (g : F.obj t ⟶ Y) :
    (SimplicialThickening.functor k).comp SSet.{v} (replaceGreatest F t ht g) =
      (SimplicialThickening.functor k).comp SSet.{v} F := by
  have h (a : SimplicialThickening K) : (SimplicialThickening.functor k).obj a ≠ t :=
    fun e ↦ avoidsLast a.as (congrArg SimplicialThickening.as e)
  refine EnrichedFunctor.ext SSet.{v} (fun a ↦ ?_) fun a b ↦ ?_
  · simp only [replaceGreatest, EnrichedFunctor.comp_obj, replaceObj, ite_eq_right (h a)]
  · simp only [replaceGreatest, EnrichedFunctor.comp_map, replaceMap,
      dite_eq_right (h a), dite_eq_right (h b)]
    erw [Category.assoc, Category.assoc, CategoryTheory.eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl

/-- Postcompose the endpoint of an enriched functor on a linear order, leaving
all earlier objects unchanged. This is the enriched-functor form of the map on
Book point slices. -/
def postcomposeEnrichedFunctor {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) : EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  replaceGreatest F t ht g

/-- Precomposition leaves endpoint postcomposition unchanged when the order
map avoids the replaced endpoint. -/
theorem postcomposeEnrichedFunctor_precomp_of_avoids {J K : Type v} [LinearOrder J] [LinearOrder K]
    (k : K →o J) (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) (avoidsLast : ∀ b : K, k b ≠ t.as) :
    (SimplicialThickening.functor k).comp SSet.{v}
        (postcomposeEnrichedFunctor F t ht g) =
      (SimplicialThickening.functor k).comp SSet.{v} F :=
  precomp_replaceGreatest k F t ht avoidsLast g

/-- Endpoint postcomposition leaves a non-endpoint object unchanged. -/
@[simp]
theorem postcomposeEnrichedFunctor_obj_of_ne {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) (a : SimplicialThickening J) (ha : a ≠ t) :
    (postcomposeEnrichedFunctor F t ht g).obj a = F.obj a := by
  exact ite_eq_right ha

/-- Endpoint postcomposition has the prescribed object at the endpoint. -/
@[simp]
theorem postcomposeEnrichedFunctor_obj_eq {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) :
    (postcomposeEnrichedFunctor F t ht g).obj t = Y := by
  exact ite_eq_left rfl

private theorem thickening_map_transport {F G : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
    (h : F = G) (a b : SimplicialThickening J) {H : SSet.{v}}
    (hF : (F.obj a ⟶[SSet.{v}] F.obj b) = H) (hG : (G.obj a ⟶[SSet.{v}] G.obj b) = H) :
    F.map a b ≫ eqToHom hF = G.map a b ≫ eqToHom hG := by
  subst G
  rfl

/-- Maps within the unchanged prefix are the original enriched maps. -/
theorem postcomposeEnrichedFunctor_map_of_ne {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) (a b : SimplicialThickening J) (ha : a ≠ t) (hb : b ≠ t) :
    (postcomposeEnrichedFunctor F t ht g).map a b ≫
        eqToHom (by rw [postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha,
          postcomposeEnrichedFunctor_obj_of_ne F t ht g b hb]) = F.map a b := by
  let R := postcomposeEnrichedFunctor F t ht g
  let S := replaceGreatest F t ht g
  have hRS : R = S := rfl
  have hR : (R.obj a ⟶[SSet.{v}] R.obj b) = (F.obj a ⟶[SSet.{v}] F.obj b) := by
    dsimp only [R]
    rw [postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha,
      postcomposeEnrichedFunctor_obj_of_ne F t ht g b hb]
  have hS : (S.obj a ⟶[SSet.{v}] S.obj b) = (F.obj a ⟶[SSet.{v}] F.obj b) := by
    simp [S, replaceGreatest, replaceObj, ha, hb]
  refine (thickening_map_transport hRS a b hR hS).trans ?_
  change replaceMap F t ht g a b ≫ eqToHom hS = F.map a b
  simp only [replaceMap, dite_eq_right ha, dite_eq_right hb]
  erw [Category.assoc, CategoryTheory.eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The mixed map into the replaced endpoint is enriched postcomposition. -/
theorem postcomposeEnrichedFunctor_map_mixed {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) (a : SimplicialThickening J) (ha : a ≠ t) :
    let R := postcomposeEnrichedFunctor F t ht g
    R.map a t ≫ eqToHom (by rw [postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha,
      postcomposeEnrichedFunctor_obj_eq]) =
      F.map a t ≫ eHomWhiskerLeft SSet.{v} (F.obj a) g := by
  let R := postcomposeEnrichedFunctor F t ht g
  have hR : (R.obj a ⟶[SSet.{v}] R.obj t) = (F.obj a ⟶[SSet.{v}] Y) := by
    simp [R, postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha,
      postcomposeEnrichedFunctor_obj_eq]
  change R.map a t ≫ _ = _
  unfold R postcomposeEnrichedFunctor
  change replaceMap F t ht g a t ≫ eqToHom hR = _
  simp only [replaceMap, dite_eq_right ha, eqToHom_refl, Category.id_comp]
  erw [Category.assoc, Category.assoc, CategoryTheory.eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- The projection from the original object to the endpoint-postcomposed object. -/
@[expose] def postcomposeEnrichedFunctorProjection {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) (a : SimplicialThickening J) :
    F.obj a ⟶ (postcomposeEnrichedFunctor F t ht g).obj a := by
  classical
  exact if ha : a = t then
    eqToHom (congrArg F.obj ha) ≫ g ≫
      eqToHom (postcomposeEnrichedFunctor_obj_eq F t ht g).symm ≫
      eqToHom (congrArg (fun z => (postcomposeEnrichedFunctor F t ht g).obj z) ha.symm)
  else
    eqToHom (postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha).symm
@[simp]
theorem postcomposeEnrichedFunctorProjection_tip {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) :
    postcomposeEnrichedFunctorProjection F t ht g t =
      g ≫ eqToHom (postcomposeEnrichedFunctor_obj_eq F t ht g).symm := by
  simp [postcomposeEnrichedFunctorProjection]

@[simp]
theorem postcomposeEnrichedFunctorProjection_of_ne {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) (a : SimplicialThickening J) (ha : a ≠ t) :
    postcomposeEnrichedFunctorProjection F t ht g a =
      eqToHom (postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha).symm := by
  simp [postcomposeEnrichedFunctorProjection, ha]

private theorem eHomWhisker_eqToHom {A : SSet.{v}} {X X' Y Y' : C}
    (hX : X = X') (hY : Y = Y') (f : A ⟶ (X ⟶[SSet.{v}] Y)) :
    f ≫ eHomWhiskerLeft SSet.{v} X (eqToHom hY) =
      f ≫ eqToHom (show (X ⟶[SSet.{v}] Y) = (X' ⟶[SSet.{v}] Y') by rw [hX, hY]) ≫
        eHomWhiskerRight SSet.{v} (eqToHom hX) Y' := by
  subst X'
  subst Y'
  simp

private theorem eHomWhisker_transport {X X' Y Y' : C}
    (hX : X = X') (hY : Y = Y')
    (hHom : (X' ⟶[SSet.{v}] Y') = (X ⟶[SSet.{v}] Y)) :
    eqToHom hHom ≫ eHomWhiskerLeft SSet.{v} X (eqToHom hY) =
      eHomWhiskerRight SSet.{v} (eqToHom hX) Y' := by
  subst X'
  subst Y'
  simp

private theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{v} (f ≫ g) = eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, tensorHom_def_assoc, unitors_inv_equal,
    rightUnitor_inv_naturality_assoc]

private theorem eHomEquiv_comp_eHomWhiskerRight {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{v} (f ≫ g) = eHomEquiv SSet.{v} g ≫ eHomWhiskerRight SSet.{v} f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]

private theorem eId_eHomWhiskerLeft {X Y : C} (f : X ⟶ Y) :
    eId SSet.{v} X ≫ eHomWhiskerLeft SSet.{v} X f = eHomEquiv SSet.{v} f := by
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp]

private theorem eId_eHomWhiskerRight {X Y : C} (f : X ⟶ Y) :
    eId SSet.{v} Y ≫ eHomWhiskerRight SSet.{v} f Y = eHomEquiv SSet.{v} f := by
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]
private noncomputable def thickening_hom_self_terminal (t : S (J := J)) :
    IsTerminal (t ⟶[SSet.{v}] t) :=
  IsTerminal.ofIso SemiCartesianMonoidalCategory.isTerminalTensorUnit
    (asIso (eId SSet.{v} t))

/-- The endpoint projections are natural with respect to the enriched maps. -/
theorem postcomposeEnrichedFunctorProjection_naturality {J : Type v} [LinearOrder J]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as) {Y : C}
    (g : F.obj t ⟶ Y) (a b : SimplicialThickening J) :
    F.map a b ≫ eHomWhiskerLeft SSet.{v} (F.obj a)
        (postcomposeEnrichedFunctorProjection F t ht g b) =
      (postcomposeEnrichedFunctor F t ht g).map a b ≫
        eHomWhiskerRight SSet.{v} (postcomposeEnrichedFunctorProjection F t ht g a)
          ((postcomposeEnrichedFunctor F t ht g).obj b) := by
  classical
  by_cases ha : a = t
  · subst a
    by_cases hb : b = t
    · subst b
      rw [postcomposeEnrichedFunctorProjection_tip]
      apply (cancel_epi (eId SSet.{v} t)).mp
      simp only [← Category.assoc, F.map_id,
        (postcomposeEnrichedFunctor F t ht g).map_id]
      rw [eHomWhiskerLeft_comp, eHomWhiskerRight_comp]
      calc
        _ = (eId SSet.{v} (F.obj t) ≫ eHomWhiskerLeft SSet.{v} (F.obj t) g) ≫
            eHomWhiskerLeft SSet.{v} (F.obj t)
              (eqToHom (postcomposeEnrichedFunctor_obj_eq F t ht g).symm) :=
          (Category.assoc _ _ _).symm
        _ = eHomEquiv SSet.{v} g ≫ eHomWhiskerLeft SSet.{v} (F.obj t)
              (eqToHom (postcomposeEnrichedFunctor_obj_eq F t ht g).symm) := by
          rw [eId_eHomWhiskerLeft]
        _ = eHomEquiv SSet.{v} (g ≫
              eqToHom (postcomposeEnrichedFunctor_obj_eq F t ht g).symm) :=
          (eHomEquiv_comp_eHomWhiskerLeft g _).symm
        _ = eHomEquiv SSet.{v} (eqToHom (postcomposeEnrichedFunctor_obj_eq F t ht g).symm) ≫
            eHomWhiskerRight SSet.{v} g ((postcomposeEnrichedFunctor F t ht g).obj t) :=
          eHomEquiv_comp_eHomWhiskerRight g _
        _ = (eId SSet.{v} ((postcomposeEnrichedFunctor F t ht g).obj t) ≫
              eHomWhiskerRight SSet.{v}
                (eqToHom (postcomposeEnrichedFunctor_obj_eq F t ht g).symm)
                ((postcomposeEnrichedFunctor F t ht g).obj t)) ≫
            eHomWhiskerRight SSet.{v} g ((postcomposeEnrichedFunctor F t ht g).obj t) := by
          rw [eId_eHomWhiskerRight]
        _ = _ := Category.assoc _ _ _
    · rw [postcomposeEnrichedFunctorProjection_tip,
        postcomposeEnrichedFunctorProjection_of_ne F t ht g b hb]
      exact (initialHom t b ((ht b.as).lt_of_ne
        (fun h => hb (thickening_ext h)))).hom_ext _ _
  · by_cases hb : b = t
    · subst b
      rw [postcomposeEnrichedFunctorProjection_of_ne F t ht g a ha,
        postcomposeEnrichedFunctorProjection_tip, eHomWhiskerLeft_comp]
      let R := postcomposeEnrichedFunctor F t ht g
      let hA : F.obj a = R.obj a :=
        (postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha).symm
      let hY : Y = R.obj t := (postcomposeEnrichedFunctor_obj_eq F t ht g).symm
      let hR : (R.obj a ⟶[SSet.{v}] R.obj t) = (F.obj a ⟶[SSet.{v}] Y) := by
        rw [hA, hY]
      have hm := postcomposeEnrichedFunctor_map_mixed F t ht g a ha
      change R.map a t ≫ eqToHom hR = F.map a t ≫
        eHomWhiskerLeft SSet.{v} (F.obj a) g at hm
      change F.map a t ≫ eHomWhiskerLeft SSet.{v} (F.obj a) g ≫
          eHomWhiskerLeft SSet.{v} (F.obj a) (eqToHom hY) =
        R.map a t ≫ eHomWhiskerRight SSet.{v} (eqToHom hA) (R.obj t)
      calc
        _ = (R.map a t ≫ eqToHom hR) ≫
            eHomWhiskerLeft SSet.{v} (F.obj a) (eqToHom hY) := by rw [hm]; simp only [Category.assoc]
        _ = R.map a t ≫ (eqToHom hR ≫
            eHomWhiskerLeft SSet.{v} (F.obj a) (eqToHom hY)) := rfl
        _ = R.map a t ≫ eHomWhiskerRight SSet.{v} (eqToHom hA) (R.obj t) := by
          rw [eHomWhisker_transport hA hY hR]
    · rw [postcomposeEnrichedFunctorProjection_of_ne F t ht g a ha,
        postcomposeEnrichedFunctorProjection_of_ne F t ht g b hb]
      unfold postcomposeEnrichedFunctor replaceGreatest
      simp only [replaceMap, replaceObj, dite_eq_right ha, dite_eq_right hb]
      exact eHomWhisker_eqToHom
        (postcomposeEnrichedFunctor_obj_of_ne F t ht g a ha).symm
        (postcomposeEnrichedFunctor_obj_of_ne F t ht g b hb).symm (F.map a b)

/-- Precomposition commutes with endpoint postcomposition when the order map
preserves and reflects the selected greatest object. -/
theorem postcomposeEnrichedFunctor_precomp {J K : Type v} [LinearOrder J] [LinearOrder K]
    (k : J →o K) (F : EnrichedFunctor SSet.{v} (SimplicialThickening K) C)
    (t : SimplicialThickening J) (ht : ∀ a : J, a ≤ t.as)
    (hk : ∀ b : K, b ≤ ((SimplicialThickening.functor k).obj t).as)
    (reflectsLast : ∀ a : J, k a = k t.as → a = t.as)
    {Y : C} (g : F.obj ((SimplicialThickening.functor k).obj t) ⟶ Y) :
    postcomposeEnrichedFunctor ((SimplicialThickening.functor k).comp SSet.{v} F)
        t ht g =
      (SimplicialThickening.functor k).comp SSet.{v}
        (postcomposeEnrichedFunctor F ((SimplicialThickening.functor k).obj t) hk g) :=
  replaceGreatest_precomp k F t ht hk reflectsLast g

end Thickening

section PointSlice

open AugmentedSimplexCategory

variable {C : Type (max u v)} [Category.{v} C] [SimplicialCategory C]

/-- The Book overcategory of the coherent nerve at the vertex represented by `X`. -/
abbrev nervePointSlice (X : C) := simplicialOvercategory (nervePoint X)

private abbrev ordinal (n : ℕ) := SimplicialThickening (ULift.{v} (Fin (n + 2)))
private abbrev tip (n : ℕ) : ordinal.{v} n := ⟨⟨Fin.last (n + 1)⟩⟩

private theorem rightBlock_tip (n : ℕ) :
    (SimplicialThickening.functor (inr' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap).obj ⟨⟨0⟩⟩ =
      tip.{v} n := by
  apply thickening_ext
  apply ULift.down_injective
  apply Fin.ext
  exact congrArg Fin.val (inr'_eval ⦋n⦌ ⦋0⦌ 0)

private theorem leftBlock_avoids_tip (n : ℕ) (a : ULift.{v} (Fin (n + 1))) :
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap a ≠ (tip n).as := by
  intro h
  have he := congrArg (fun b ↦ b.down.val) h
  have hv := congrArg Fin.val (inl'_eval ⦋n⦌ ⦋0⦌ a.down)
  exact a.down.isLt.ne (hv.symm.trans he)

private theorem rightFace_iff (n : ℕ) (X : C)
    (F : EnrichedFunctor SSet.{v} (ordinal.{v} n) C) :
    simplicialJoinInr (Δ[n] : SSet.{max u v}) Δ[0] ≫
        ((simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm F) = nervePoint X ↔
      F.obj (tip n) = X := by
  rw [← Category.assoc, simplicialJoinStdIso_inr]
  rw [← SSet.yonedaEquiv.apply_eq_iff_eq, ← SSet.yonedaEquiv_naturality, yonedaEquiv_nervePoint]
  erw [Equiv.apply_symm_apply]
  let T := SimplicialThickening.functor (inr' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap
  change T.comp SSet.{v} F = constant SSet.{v} _ X ↔ _
  rw [← enrichedFunctor_pointThickening_eq_constant C (T.comp SSet.{v} F)]
  change constant SSet.{v} _ (F.obj (T.obj ⟨⟨0⟩⟩)) = constant SSet.{v} _ X ↔ _
  rw [show T.obj ⟨⟨0⟩⟩ = tip n from rightBlock_tip n]
  exact ⟨fun h ↦ congrArg (fun f ↦ f.obj ⟨⟨0⟩⟩) h, congrArg (constant SSet.{v} _)⟩

/-- A simplex of the Book point slice is an enriched functor from the ordinal
thickening with one extra vertex, with its final object specified. -/
def nervePointSliceSimplexEquiv (X : C) (n : ℕ) :
    (nervePointSlice X) _⦋n⦌ ≃
      { F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) C //
        F.obj ⟨⟨Fin.last (n + 1)⟩⟩ = X } := by
  let e := simplicialJoinStdIso.{max u v} n 0
  let φ : (simplicialJoin (Δ[n] : SSet.{max u v}) Δ[0] ⟶ SimplicialNerve C) ≃
      EnrichedFunctor SSet.{v} (ordinal.{v} n) C :=
    (Iso.homCongr e (Iso.refl _)).trans SSet.yonedaEquiv
  refine (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌).trans (φ.subtypeEquiv fun f ↦ ?_)
  have hf : e.hom ≫ SSet.yonedaEquiv.symm (φ f) = f := by
    change e.hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((e.inv ≫ f) ≫ 𝟙 _)) = f
    rw [Equiv.symm_apply_apply, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [← rightFace_iff, hf]

private abbrev appendPoint {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ULift.{v} (Fin (m + 2)) →o ULift.{v} (Fin (n + 2)) :=
  (tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom.uliftMap

private theorem appendPoint_tip {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (SimplicialThickening.functor (appendPoint.{v} f)).obj (tip m) = tip n :=
  thickening_ext (congrArg ULift.up (joinPointMap_last f))

private theorem appendPoint_reflects_tip {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ULift.{v} (Fin (m + 2))) (h : appendPoint f a = (tip n).as) : a = (tip m).as := by
  obtain ⟨a⟩ := a
  induction a using Fin.lastCases with
  | last => rfl
  | cast i =>
    have h' := congrArg ULift.down h
    change (tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i.castSucc = Fin.last (n + 1) at h'
    rw [joinPointMap_castSucc] at h'
    exact ((Fin.castSucc_lt_last _).ne h').elim

/-- Simplex operators act on the representing enriched functor by ordinal precomposition. -/
private theorem nervePointSliceSimplexEquiv_naturality (X : C) {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (nervePointSlice X) _⦋n⦌) :
    (nervePointSliceSimplexEquiv X m ((nervePointSlice X).map f.op x)).val =
      (SimplicialThickening.functor (appendPoint f)).comp SSet.{v}
        (nervePointSliceSimplexEquiv X n x).val := by
  let e := (simplicialJoinStdIso.{max u v} m 0)
  let e' := (simplicialJoinStdIso.{max u v} n 0)
  let φ := (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌ x).val
  let t := SSet.stdSimplex.map (tensorHomOf f (𝟙 ⦋0⦌))
  have ht : e.inv ≫ simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 _) =
      t ≫ e'.inv := by
    apply (e'.eq_comp_inv).2
    rw [Category.assoc]
    have h := simplicialJoinStdIso_naturality.{max u v} f (𝟙 ⦋0⦌)
    have hId : SSet.stdSimplex.{max u v}.map (𝟙 ⦋0⦌) = 𝟙 _ := SSet.stdSimplex.map_id _
    rw [hId] at h
    change _ ≫ e'.hom = e.hom ≫ t at h
    rw [h, Iso.inv_hom_id_assoc]
  change SSet.yonedaEquiv ((e.inv ≫ (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋m⦌
      ((nervePointSlice X).map f.op x)).val) ≫ 𝟙 _) =
    (SimplicialThickening.functor (appendPoint f)).comp SSet.{v} (SSet.yonedaEquiv ((e'.inv ≫ φ) ≫ 𝟙 _))
  rw [simplicialOvercategorySimplexEquiv_naturality]
  change SSet.yonedaEquiv ((e.inv ≫ _ ≫ φ) ≫ 𝟙 _) = _
  rw [Category.comp_id, Category.comp_id, ← Category.assoc, ht, Category.assoc]
  exact (SSet.yonedaEquiv_naturality _ _).symm

private def postcomposeSliceSimplex {X Y : C} (g : X ⟶ Y) (n : ℕ)
    (x : (nervePointSlice X) _⦋n⦌) : (nervePointSlice Y) _⦋n⦌ :=
  let F := nervePointSliceSimplexEquiv X n x
  (nervePointSliceSimplexEquiv Y n).symm
    ⟨replaceGreatest F.val (tip n) (fun a ↦ Fin.le_last a.down)
      (eqToHom F.property ≫ g), by simp [replaceGreatest, replaceObj]⟩

/-- An enriched arrow acts by postcomposition on the actual Book point slices. -/
def nervePointSlicePostcomp {X Y : C} (g : X ⟶ Y) : nervePointSlice X ⟶ nervePointSlice Y where
  app d := ↾postcomposeSliceSimplex g d.unop.len
  naturality {d e} f := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    apply ConcreteCategory.hom_ext
    intro x
    change postcomposeSliceSimplex g m ((nervePointSlice X).map f x) =
      (nervePointSlice Y).map f (postcomposeSliceSimplex g n x)
    apply (nervePointSliceSimplexEquiv Y m).injective
    apply Subtype.ext
    change ((nervePointSliceSimplexEquiv Y m)
      ((nervePointSliceSimplexEquiv Y m).symm _)).val =
      (nervePointSliceSimplexEquiv Y m
        ((nervePointSlice Y).map f.unop.op (postcomposeSliceSimplex g n x))).val
    rw [Equiv.apply_symm_apply, nervePointSliceSimplexEquiv_naturality]
    let F := nervePointSliceSimplexEquiv X n x
    let T := SimplicialThickening.functor (appendPoint.{v} f.unop)
    have hF := nervePointSliceSimplexEquiv_naturality X f.unop x
    have ht : T.obj (tip m) = tip n := appendPoint_tip f.unop
    have hg (a : _) : a ≤ (T.obj (tip m)).as := by rw [ht]; exact Fin.le_last a.down
    have htail (t t' : ordinal.{v} n) (h : t = t')
        (ht : ∀ a : ULift.{v} (Fin (n + 2)), a ≤ t.as)
        (ht' : ∀ a : ULift.{v} (Fin (n + 2)), a ≤ t'.as) (k : F.val.obj t' ⟶ Y) :
        replaceGreatest F.val t ht (eqToHom (congrArg F.val.obj h) ≫ k) =
          replaceGreatest F.val t' ht' k := by
      subst t'
      simp
    change replaceGreatest _ _ _ _ = T.comp SSet.{v}
      ((nervePointSliceSimplexEquiv Y n) ((nervePointSliceSimplexEquiv Y n).symm _)).val
    rw [Equiv.apply_symm_apply]
    -- Transport the proof of the fixed label along the ordinal restriction.
    let A := nervePointSliceSimplexEquiv X m ((nervePointSlice X).map f x)
    have hA : A = (⟨T.comp SSet.{v} F.val,
        (congrArg F.val.obj ht).trans F.property⟩ : { F : EnrichedFunctor SSet.{v} (ordinal.{v} m) C //
          F.obj (tip m) = X }) := Subtype.ext hF
    change replaceGreatest A.val _ _ (eqToHom A.property ≫ g) = _
    rw [hA]
    change replaceGreatest (T.comp SSet.{v} F.val) _ _
      (eqToHom ((congrArg F.val.obj ht).trans F.property) ≫ g) = _
    erw [← eqToHom_trans_assoc (congrArg F.val.obj ht) F.property]
    exact (replaceGreatest_precomp (appendPoint f.unop) F.val _ _ hg
      (fun a h ↦ appendPoint_reflects_tip f.unop a (h.trans (congrArg SimplicialThickening.as ht))) _).trans
      (congrArg (T.comp SSet.{v}) (htail _ _ ht hg _ (eqToHom F.property ≫ g)))

/-- The representing enriched functor of a postcomposition simplex is endpoint replacement. -/
theorem nervePointSlicePostcomp_simplex {X Y : C} (g : X ⟶ Y) (n : ℕ)
    (x : (nervePointSlice X) _⦋n⦌) :
    let F := nervePointSliceSimplexEquiv X n x
    (nervePointSliceSimplexEquiv Y n ((nervePointSlicePostcomp g).app (op ⦋n⦌) x)).val =
      postcomposeEnrichedFunctor F.val ⟨⟨Fin.last (n + 1)⟩⟩
        (fun a ↦ Fin.le_last a.down) (eqToHom F.property ≫ g) := by
  change ((nervePointSliceSimplexEquiv Y n) ((nervePointSliceSimplexEquiv Y n).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The ordinal objects of the free prefix retain their labels after postcomposition. -/
theorem nervePointSlicePostcomp_prefix_obj {X Y : C} (g : X ⟶ Y) (n : ℕ)
    (x : (nervePointSlice X) _⦋n⦌) (a : SimplicialThickening (ULift.{v} (Fin (n + 2))))
    (ha : a ≠ ⟨⟨Fin.last (n + 1)⟩⟩) :
    (nervePointSliceSimplexEquiv Y n ((nervePointSlicePostcomp g).app (op ⦋n⦌) x)).val.obj a =
      (nervePointSliceSimplexEquiv X n x).val.obj a := by
  rw [nervePointSlicePostcomp_simplex]
  exact ite_eq_right ha

private theorem map_transport {A : Type v} [EnrichedCategory SSet.{v} A]
    {F G : EnrichedFunctor SSet.{v} A C} (h : F = G) (a b : A) {H : SSet.{v}}
    (hF : (F.obj a ⟶[SSet.{v}] F.obj b) = H) (hG : (G.obj a ⟶[SSet.{v}] G.obj b) = H) :
    F.map a b ≫ eqToHom hF = G.map a b ≫ eqToHom hG := by
  subst G
  rfl

/-- The coherent hom into the final vertex changes by actual enriched postcomposition. -/
theorem nervePointSlicePostcomp_mixed {X Y : C} (g : X ⟶ Y) (n : ℕ)
    (x : (nervePointSlice X) _⦋n⦌) (a : SimplicialThickening (ULift.{v} (Fin (n + 2))))
    (ha : a ≠ ⟨⟨Fin.last (n + 1)⟩⟩) :
    let F := nervePointSliceSimplexEquiv X n x
    let G := nervePointSliceSimplexEquiv Y n ((nervePointSlicePostcomp g).app (op ⦋n⦌) x)
    G.val.map a ⟨⟨Fin.last (n + 1)⟩⟩ ≫
        eqToHom (by rw [nervePointSlicePostcomp_prefix_obj g n x a ha, G.property]) =
      F.val.map a ⟨⟨Fin.last (n + 1)⟩⟩ ≫
        eHomWhiskerLeft SSet.{v} (F.val.obj a) (eqToHom F.property ≫ g) := by
  let F := nervePointSliceSimplexEquiv X n x
  let G := nervePointSliceSimplexEquiv Y n ((nervePointSlicePostcomp g).app (op ⦋n⦌) x)
  let R := replaceGreatest F.val (tip n) (fun a ↦ Fin.le_last a.down) (eqToHom F.property ≫ g)
  have hR : (R.obj a ⟶[SSet.{v}] R.obj (tip n)) = (F.val.obj a ⟶[SSet.{v}] Y) := by
    simp [R, replaceGreatest, replaceObj, ha]
  change G.val.map a (tip n) ≫ _ = _
  refine (map_transport (nervePointSlicePostcomp_simplex g n x) a (tip n) _ hR).trans ?_
  change replaceMap F.val (tip n) (fun a ↦ Fin.le_last a.down) (eqToHom F.property ≫ g) a (tip n) ≫ eqToHom hR = _
  simp only [replaceMap, dite_eq_right ha, eqToHom_refl, Category.id_comp]
  erw [Category.assoc, Category.assoc, CategoryTheory.eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The join representing a point-slice simplex recovers the underlying ambient nerve simplex. -/
theorem nervePointSliceSimplexEquiv_join (X : C) (n : ℕ) (x : (nervePointSlice X) _⦋n⦌) :
    (simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm (nervePointSliceSimplexEquiv X n x).val =
      (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌ x).val := by
  let e := simplicialJoinStdIso.{max u v} n 0
  let φ := (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌ x).val
  change e.hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((e.inv ≫ φ) ≫ 𝟙 _)) = φ
  rw [Equiv.symm_apply_apply, Category.comp_id, Iso.hom_inv_id_assoc]

/-- The ambient projection of a point-slice simplex is precomposition to the free prefix. -/
theorem nervePointSliceProjection_app (X : C) (n : ℕ) (x : (nervePointSlice X) _⦋n⦌) :
    (simplicialOvercategoryProjection (nervePoint X)).app (op ⦋n⦌) x =
      (SimplicialThickening.functor (inl' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap).comp SSet.{v}
        (nervePointSliceSimplexEquiv X n x).val := by
  let p := nervePoint X
  have h := congrArg SSet.yonedaEquiv
    (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm x))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_stdSimplex] at h
  change _ = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫
    (simplicialOvercategorySimplexEquiv p ⦋n⦌ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))).val) at h
  rw [Equiv.apply_symm_apply, ← nervePointSliceSimplexEquiv_join X n x, ← Category.assoc,
    simplicialJoinStdIso_inl, ← SSet.yonedaEquiv_naturality] at h
  erw [Equiv.apply_symm_apply] at h
  exact h

/-- Postcomposition leaves the free simplex, hence the projection to the
ambient nerve, unchanged. -/
@[reassoc (attr := simp)]
theorem nervePointSlicePostcomp_projection {X Y : C} (g : X ⟶ Y) :
    nervePointSlicePostcomp g ≫ simplicialOvercategoryProjection (nervePoint Y) =
      simplicialOvercategoryProjection (nervePoint X) := by
  apply NatTrans.ext
  funext d
  obtain ⟨⟨n⟩⟩ := d
  apply ConcreteCategory.hom_ext
  intro x
  change (simplicialOvercategoryProjection (nervePoint Y)).app (op ⦋n⦌)
      (postcomposeSliceSimplex g n x) = (simplicialOvercategoryProjection (nervePoint X)).app (op ⦋n⦌) x
  rw [nervePointSliceProjection_app, nervePointSliceProjection_app]
  let F := nervePointSliceSimplexEquiv X n x
  change (SimplicialThickening.functor (inl' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap).comp SSet.{v}
      ((nervePointSliceSimplexEquiv Y n) ((nervePointSliceSimplexEquiv Y n).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  exact precomp_replaceGreatest _ F.val (tip n) _ (leftBlock_avoids_tip n) _

private abbrev arrowDiagram {Z X : C} (f : Z ⟶ X) :
    EnrichedFunctor SSet.{v} (ordinal.{v} 0) C :=
  SimplicialThickening.ofFunctor ((show Monotone (ULift.down : ULift.{v} (Fin 2) → Fin 2) from
    fun _ _ h ↦ h).functor ⋙ ComposableArrows.mk₁ f)

/-- The vertex of the point slice represented by an actual arrow into its endpoint. -/
def nervePointSliceArrowVertex {Z X : C} (f : Z ⟶ X) : (nervePointSlice X) _⦋0⦌ :=
  (nervePointSliceSimplexEquiv X 0).symm ⟨arrowDiagram f, rfl⟩

private theorem homEquiv_postcomp {Z X Y : C} (f : Z ⟶ X) (g : X ⟶ Y) :
    eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} Z g = eHomEquiv SSet.{v} (f ≫ g) := by
  have hunit : (ρ_ (𝟙_ SSet.{v})).inv = (λ_ (𝟙_ SSet.{v})).inv :=
    congrArg Iso.inv (Iso.ext (unitors_equal (C := SSet.{v})).symm)
  rw [eHomWhiskerLeft, eHomEquiv_comp, rightUnitor_inv_naturality_assoc, tensorHom_def, hunit,
    Category.assoc]

private theorem arrowDiagram_mixed {Z X : C} (f : Z ⟶ X) :
    (arrowDiagram f).map ⟨⟨0⟩⟩ (tip 0) = toUnit _ ≫ eHomEquiv SSet.{v} f := by
  exact SimplicialThickening.ofFunctor_map_eq _ (show
    (⟨0⟩ : ULift.{v} (Fin 2)) ≤ ⟨1⟩ from by decide)

set_option backward.isDefEq.respectTransparency false in
/-- The vertex represented by an actual arrow into a Kan complex is the vertex of
its edge in the ambient nerve. -/
theorem nervePointSliceArrowVertex_vertexEquiv {Z X : KanCat.{u}} (f : Z ⟶ X) :
    (simplicialOvercategoryVertexEquiv (nervePoint X)
      (@nervePointSliceArrowVertex.{u + 1, u} KanCat.{u} _ _ Z X f)).val =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge := by
  rw [simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryHomEquiv_stdSimplex]
  simp only [simplicialOvercategoryStdHomEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rw [← nervePointSliceSimplexEquiv_join]
  simp only [nervePointSliceArrowVertex, Equiv.apply_symm_apply]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (@arrowDiagram.{u + 1, u} KanCat.{u} _ _ Z X f) =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ f)
  rw [ordinaryToSimplicialNerve_app]
  let F : EnrichedFunctor SSet.{u} (ordinal.{u} 0) KanCat.{u} :=
    @arrowDiagram.{u + 1, u} KanCat.{u} _ _ Z X f
  have h : thickeningFunctorHom F thickenedIntervalPath = f := by
    apply (eHomEquiv SSet.{u}).injective
    rw [eHomEquiv_thickeningFunctorHom]
    dsimp only [F]
    change eHomEquiv SSet.{u} thickenedIntervalPath ≫
      (@arrowDiagram.{u + 1, u} KanCat.{u} _ _ Z X f).map ⟨⟨0⟩⟩ (tip 0) =
      eHomEquiv SSet.{u} f
    rw [@arrowDiagram_mixed.{u + 1, u} KanCat.{u} _ _ Z X f]
    have h : eHomEquiv SSet.{u} thickenedIntervalPath ≫
        toUnit ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] tip 0) =
        𝟙 (𝟙_ SSet.{u}) := Subsingleton.elim _ _
    calc
      (eHomEquiv SSet.{u} thickenedIntervalPath ≫
          toUnit ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] tip 0)) ≫
          eHomEquiv SSet.{u} f =
        (𝟙 (𝟙_ SSet.{u})) ≫ eHomEquiv SSet.{u} f := congrArg (· ≫ _) h
      _ = eHomEquiv SSet.{u} f := Category.id_comp _
  calc
    F = ordinaryChainSimplex (n := 1)
        (ComposableArrows.mk₁ (thickeningFunctorHom F thickenedIntervalPath)) :=
      (ordinaryChainSimplex_thickeningFunctorHom F).symm
    _ = ordinaryChainSimplex (ComposableArrows.mk₁ f) :=
      congrArg (fun g ↦ ordinaryChainSimplex (ComposableArrows.mk₁ g)) h

/-- On vertices represented by actual arrows, the map of point slices is ordinary
composition of the arrows in the enriched category. -/
@[simp]
theorem nervePointSlicePostcomp_arrowVertex {Z X Y : C} (f : Z ⟶ X) (g : X ⟶ Y) :
    (nervePointSlicePostcomp g).app (op ⦋0⦌) (nervePointSliceArrowVertex f) =
      nervePointSliceArrowVertex (f ≫ g) := by
  apply (nervePointSliceSimplexEquiv Y 0).injective
  apply Subtype.ext
  rw [nervePointSlicePostcomp_simplex]
  have hf := Equiv.apply_symm_apply (nervePointSliceSimplexEquiv X 0) ⟨arrowDiagram f, rfl⟩
  change (let F := (nervePointSliceSimplexEquiv X 0) ((nervePointSliceSimplexEquiv X 0).symm _)
    replaceGreatest F.val (tip 0) _ (eqToHom F.property ≫ g)) =
      ((nervePointSliceSimplexEquiv Y 0) ((nervePointSliceSimplexEquiv Y 0).symm _)).val
  rw [hf, Equiv.apply_symm_apply]
  simp only [eqToHom_refl, Category.id_comp]
  let a₀ : ordinal.{v} 0 := ⟨⟨0⟩⟩
  have hne : a₀ ≠ tip 0 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun a ↦ a.as.down) h)
  have casesObj (a : ordinal.{v} 0) : a = a₀ ∨ a = tip 0 := by
    obtain ⟨⟨a⟩⟩ := a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  let F := replaceGreatest (arrowDiagram f) (tip 0) (fun a ↦ Fin.le_last a.down) g
  let G := arrowDiagram (f ≫ g)
  have ho (a) : F.obj a = G.obj a := by
    rcases casesObj a with rfl | rfl
    · exact ite_eq_right hne
    · exact ite_eq_left rfl
  have diag (a) :
      F.map a a ≫ eqToHom (by rw [ho a]) = G.map a a := by
    apply (cancel_epi (eId SSet.{v} a)).mp
    rw [F.map_id_assoc, G.map_id]
    exact (fun (Z₁ Z₂ : C) (h : Z₁ = Z₂) ↦ by
      subst Z₂
      simp : ∀ (Z₁ Z₂ : C) (h : Z₁ = Z₂),
        eId SSet.{v} Z₁ ≫ eqToHom (by rw [h]) = eId SSet.{v} Z₂) _ _ (ho a)
  refine EnrichedFunctor.ext SSet.{v} ho fun a b ↦ ?_
  rcases casesObj a with rfl | rfl <;> rcases casesObj b with rfl | rfl
  · exact diag a₀
  · change replaceMap (arrowDiagram f) (tip 0) (fun a ↦ Fin.le_last a.down) g a₀ (tip 0) ≫
      _ = (arrowDiagram (f ≫ g)).map a₀ (tip 0)
    simp only [replaceMap, dite_eq_right hne, eqToHom_refl, Category.id_comp]
    erw [Category.assoc, Category.assoc, CategoryTheory.eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [arrowDiagram_mixed, arrowDiagram_mixed, Category.assoc]
    exact congrArg (toUnit _ ≫ ·) (homEquiv_postcomp f g)
  · exact (initialHom (tip 0) a₀ (by decide)).hom_ext _ _
  · exact diag (tip 0)

end PointSlice

end

end HigherToposTheory
