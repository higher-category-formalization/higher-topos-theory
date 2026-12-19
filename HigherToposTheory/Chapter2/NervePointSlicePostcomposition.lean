module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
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

private theorem nervePointSlicePostcomp_simplex {X Y : C} (g : X ⟶ Y) (n : ℕ)
    (x : (nervePointSlice X) _⦋n⦌) :
    let F := nervePointSliceSimplexEquiv X n x
    (nervePointSliceSimplexEquiv Y n ((nervePointSlicePostcomp g).app (op ⦋n⦌) x)).val =
      replaceGreatest F.val (tip n) (fun a ↦ Fin.le_last a.down) (eqToHom F.property ≫ g) := by
  change ((nervePointSliceSimplexEquiv Y n) ((nervePointSliceSimplexEquiv Y n).symm _)).val = _
  rw [Equiv.apply_symm_apply]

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

private theorem nervePointSliceSimplexEquiv_join (X : C) (n : ℕ) (x : (nervePointSlice X) _⦋n⦌) :
    (simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm (nervePointSliceSimplexEquiv X n x).val =
      (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌ x).val := by
  let e := simplicialJoinStdIso.{max u v} n 0
  let φ := (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌ x).val
  change e.hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((e.inv ≫ φ) ≫ 𝟙 _)) = φ
  rw [Equiv.symm_apply_apply, Category.comp_id, Iso.hom_inv_id_assoc]

private theorem nervePointSliceProjection_app (X : C) (n : ℕ) (x : (nervePointSlice X) _⦋n⦌) :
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
