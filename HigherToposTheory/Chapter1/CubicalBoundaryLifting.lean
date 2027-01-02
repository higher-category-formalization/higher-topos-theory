/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 in LICENSES/TauCeti-Apache-2.0.txt.

The coordinate-face description follows the cubical boundary in
LeanFormalizations/Quasicategories/SimplicialNerve/HornThickening/Basic.lean
at ef41125e018cd5ba13a5779955f73d09c939f747, originally from
https://github.com/TauCetiProject/TauCeti/blob/38562b7210f11a7569af0bf99309755482b1108c/TauCeti/AlgebraicTopology/SimplicialNerve/HornThickening/Basic.lean.

The function-space point equations follow
LeanFormalizations/Quasicategories/RightFibrationTrivialLiftingCancellation.lean
at the same commit. Copyright (c) 2026 The lean-formalizations contributors.
Released under Apache 2.0 in LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.RealizedKanComparison
public import LeanFormalizations.Quasicategories.KanPushoutGluing
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all LeanFormalizations.Quasicategories.KanSequentialGluing
import LeanFormalizations.Quasicategories.PullbackRelativeDeformation
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Data.Fintype.Lattice

/-!
# Cubical boundary lifting tests

The simplicial cube is the nerve of the Boolean lattice. Its boundary consists
of chains of subsets with a common present or absent coordinate. The initial
segment of present coordinates gives the comparison to the standard simplex
and its boundary. The comparison is in the ordinary Kan homotopy category.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The simplicial cube as the nerve of the Boolean lattice of coordinates. -/
abbrev simplicialCube (d : ℕ) : SSet.{u} := nerve (Set (ULift.{u} (Fin d)))

/-- The face where one coordinate is present throughout the chain. -/
def simplicialCubeUpperFace {d : ℕ} (i : Fin d) : (simplicialCube.{u} d).Subcomplex where
  obj _ := {x | ULift.up i ∈ x.obj 0}
  map _ x hx := leOfHom (x.map (homOfLE (Fin.zero_le _))) hx

/-- The face where one coordinate is absent throughout the chain. -/
def simplicialCubeLowerFace {d : ℕ} (i : Fin d) : (simplicialCube.{u} d).Subcomplex where
  obj _ := {x | ULift.up i ∉ x.obj (Fin.last _)}
  map _ x hx := fun h ↦ hx (leOfHom (x.map (homOfLE (Fin.le_last _))) h)

/-- The whole boundary is the union of the actual coordinate faces. -/
def simplicialCubeBoundary (d : ℕ) : (simplicialCube.{u} d).Subcomplex :=
  (⨆ i : Fin d, simplicialCubeUpperFace i) ⊔ (⨆ i : Fin d, simplicialCubeLowerFace i)

private def cubeBoundaryCover {d : ℕ} (i : Fin (d + 1)) : (simplicialCube.{u} d).Subcomplex :=
  if h : i.val < d then simplicialCubeUpperFace ⟨i.val, h⟩
  else ⨆ j : Fin d, simplicialCubeLowerFace j

private theorem iSup_cubeBoundaryCover (d : ℕ) :
    (⨆ i : Fin (d + 1), cubeBoundaryCover.{u} i) = simplicialCubeBoundary d := by
  apply le_antisymm
  · apply iSup_le
    intro i
    by_cases hi : i.val < d
    · rw [cubeBoundaryCover, dite_eq_left hi]
      exact le_sup_of_le_left (le_iSup (fun j : Fin d ↦ simplicialCubeUpperFace j) ⟨i.val, hi⟩)
    · rw [cubeBoundaryCover, dite_eq_right hi]
      exact le_sup_right
  · apply sup_le
    · apply iSup_le
      intro i
      have h := le_iSup (fun j : Fin (d + 1) ↦ cubeBoundaryCover.{u} j) i.castSucc
      simpa only [cubeBoundaryCover, Fin.val_castSucc, dite_eq_left i.isLt] using h
    · have h := le_iSup (fun j : Fin (d + 1) ↦ cubeBoundaryCover.{u} j) (Fin.last d)
      simpa [cubeBoundaryCover] using h

private def initialSegments {d : ℕ} (x : Set (ULift.{u} (Fin d))) : Finset (Fin (d + 1)) := by
  classical
  exact Finset.univ.filter (fun k ↦ ∀ i : Fin d, i.val < k.val → ULift.up i ∈ x)

private theorem initialSegments_nonempty {d : ℕ} (x : Set (ULift.{u} (Fin d))) :
    (initialSegments x).Nonempty := by
  classical
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩⟩

private def initialSegmentLength {d : ℕ} (x : Set (ULift.{u} (Fin d))) : Fin (d + 1) :=
  (initialSegments x).max' (initialSegments_nonempty x)

private theorem mem_of_lt_initialSegmentLength {d : ℕ} {x : Set (ULift.{u} (Fin d))} {i : Fin d}
    (h : i.val < (initialSegmentLength x).val) : ULift.up i ∈ x := by
  classical
  exact (Finset.mem_filter.mp ((initialSegments x).max'_mem (initialSegments_nonempty x))).2 i h

private theorem le_initialSegmentLength {d : ℕ} {x : Set (ULift.{u} (Fin d))} {k : Fin (d + 1)}
    (h : ∀ i : Fin d, i.val < k.val → ULift.up i ∈ x) : k ≤ initialSegmentLength x := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem initialSegmentLength_mono (d : ℕ) :
    Monotone (initialSegmentLength.{u} (d := d)) := by
  intro x y h
  apply le_initialSegmentLength
  exact fun i hi ↦ (show x ⊆ y from h) (mem_of_lt_initialSegmentLength hi)

private theorem initialSegmentLength_ne_of_mem {d : ℕ} {x : Set (ULift.{u} (Fin d))} {i : Fin d}
    (hi : ULift.up i ∈ x) : initialSegmentLength x ≠ i.castSucc := by
  intro he
  have h : i.succ ≤ initialSegmentLength x := by
    apply le_initialSegmentLength
    intro j hj
    have hj' : j.val < i.val + 1 := hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hj' | hj'
    · apply mem_of_lt_initialSegmentLength
      simpa only [he, Fin.val_castSucc] using hj'
    · obtain rfl : j = i := Fin.ext hj'
      exact hi
  rw [he] at h
  exact (Nat.not_succ_le_self i.val) h

private theorem initialSegmentLength_ne_last_of_notMem {d : ℕ} {x : Set (ULift.{u} (Fin d))}
    {i : Fin d} (hi : ULift.up i ∉ x) : initialSegmentLength x ≠ Fin.last d := by
  intro he
  apply hi
  apply mem_of_lt_initialSegmentLength
  simpa only [he, Fin.val_last] using i.isLt

/-- Send each vertex to the length of its initial segment of present coordinates. -/
def simplicialCubeToSimplex (d : ℕ) : simplicialCube.{u} d ⟶ Δ[d] :=
  nerveMap (Monotone.functor (f := fun x ↦ ULift.up (initialSegmentLength x))
    (fun _ _ h ↦ initialSegmentLength_mono d h)) ≫
    (SSet.stdSimplex.isoNerve d).inv

private theorem simplicialCubeToSimplex_app {d m : ℕ} (x : (simplicialCube.{u} d) _⦋m⦌)
    (j : Fin (m + 1)) : (simplicialCubeToSimplex d).app _ x j = initialSegmentLength (x.obj j) := by
  rfl

private theorem cubeBoundaryCover_le_preimage {d : ℕ} (i : Fin (d + 1)) :
    cubeBoundaryCover.{u} i ≤ (SSet.stdSimplex.face {i}ᶜ).preimage (simplicialCubeToSimplex d) := by
  intro m x hx
  obtain ⟨m⟩ := m
  obtain ⟨m⟩ := m
  show (simplicialCubeToSimplex d).app _ x ∈ (SSet.stdSimplex.face {i}ᶜ).obj _
  apply (SSet.stdSimplex.mem_face_iff _ _).mpr
  intro j
  rw [Finset.mem_compl, Finset.mem_singleton, simplicialCubeToSimplex_app]
  by_cases hi : i.val < d
  · let k : Fin d := ⟨i.val, hi⟩
    change x ∈ (cubeBoundaryCover i).obj _ at hx
    rw [cubeBoundaryCover, dite_eq_left hi] at hx
    have hk : k.castSucc = i := Fin.ext rfl
    rw [← hk]
    apply initialSegmentLength_ne_of_mem
    exact leOfHom (x.map (homOfLE (Fin.zero_le j))) hx
  · have hi' : i = Fin.last d := Fin.ext (by simp only [Fin.val_last]; have h := i.isLt; omega)
    change x ∈ (cubeBoundaryCover i).obj _ at hx
    rw [cubeBoundaryCover, dite_eq_right hi, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    rw [hi']
    exact initialSegmentLength_ne_last_of_notMem (fun h ↦ hk (leOfHom (x.map (homOfLE (Fin.le_last j))) h))

private theorem simplicialCubeBoundary_le_preimage (d : ℕ) :
    simplicialCubeBoundary.{u} d ≤ (SSet.boundary d).preimage (simplicialCubeToSimplex d) := by
  rw [← iSup_cubeBoundaryCover]
  apply iSup_le
  intro i
  exact (cubeBoundaryCover_le_preimage i).trans (by
    rw [SSet.boundary_eq_iSup]
    exact Subcomplex.preimage_monotone _ (le_iSup (fun j : Fin (d + 1) ↦ SSet.stdSimplex.face {j}ᶜ) i))

private def subcomplexComparison {X Y : SSet.{u}} (f : X ⟶ Y) {A : X.Subcomplex}
    {B : Y.Subcomplex} (h : A ≤ B.preimage f) : A.toSSet ⟶ B.toSSet :=
  Subcomplex.lift (A.ι ≫ f) (by
    rintro m _ ⟨x, rfl⟩
    exact h m x.property)

@[reassoc]
private theorem subcomplexComparison_ι {X Y : SSet.{u}} (f : X ⟶ Y) {A : X.Subcomplex}
    {B : Y.Subcomplex} (h : A ≤ B.preimage f) : subcomplexComparison f h ≫ B.ι = A.ι ≫ f :=
  Subcomplex.lift_ι _ _

/-- The original cube map carries the actual cubical boundary to the actual
boundary of the standard simplex. -/
def simplicialCubeBoundaryToSimplexBoundary (d : ℕ) :
    (simplicialCubeBoundary.{u} d).toSSet ⟶ (SSet.boundary d).toSSet :=
  subcomplexComparison (simplicialCubeToSimplex d) (simplicialCubeBoundary_le_preimage d)

@[reassoc]
theorem simplicialCubeBoundaryToSimplexBoundary_ι (d : ℕ) :
    simplicialCubeBoundaryToSimplexBoundary.{u} d ≫ (SSet.boundary d).ι =
      (simplicialCubeBoundary d).ι ≫ simplicialCubeToSimplex d :=
  subcomplexComparison_ι _ _

private theorem subcomplexComparison_homOfLE {X Y : SSet.{u}} (f : X ⟶ Y)
    {A A' : X.Subcomplex} {B B' : Y.Subcomplex} (a : A ≤ A') (b : B ≤ B')
    (h : A ≤ B.preimage f) (h' : A' ≤ B'.preimage f) :
    Subcomplex.homOfLE a ≫ subcomplexComparison f h' =
      subcomplexComparison f h ≫ Subcomplex.homOfLE b := by
  apply (cancel_mono B'.ι).mp
  simp only [Category.assoc, subcomplexComparison_ι, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι_assoc]

private theorem subcomplexComparison_isIso_of_eq {X Y : SSet.{u}} (f : X ⟶ Y)
    {A A' : X.Subcomplex} {B B' : Y.Subcomplex}
    {h : A ≤ B.preimage f} {h' : A' ≤ B'.preimage f}
    (hi : IsIso (toKanHomotopyCategory.map (subcomplexComparison f h)))
    (ha : A = A') (hb : B = B') : IsIso (toKanHomotopyCategory.map (subcomplexComparison f h')) := by
  subst A'
  subst B'
  exact hi

private theorem subcomplexComparison_sup_isIso {X Y : SSet.{u}} (f : X ⟶ Y)
    {A A' : X.Subcomplex} {B B' : Y.Subcomplex} (h : A ≤ B.preimage f) (h' : A' ≤ B'.preimage f)
    (hA : IsIso (toKanHomotopyCategory.map (subcomplexComparison f h)))
    (hA' : IsIso (toKanHomotopyCategory.map (subcomplexComparison f h')))
    (hInt : IsIso (toKanHomotopyCategory.map (subcomplexComparison f
      (show A ⊓ A' ≤ (B ⊓ B').preimage f by rw [Subcomplex.preimage_min]; exact inf_le_inf h h')))) :
    IsIso (toKanHomotopyCategory.map (subcomplexComparison f
      (show A ⊔ A' ≤ (B ⊔ B').preimage f by rw [Subcomplex.preimage_max]; exact sup_le_sup h h'))) := by
  let w : A ⊓ A' ≤ (B ⊓ B').preimage f := by rw [Subcomplex.preimage_min]; exact inf_le_inf h h'
  let v : A ⊔ A' ≤ (B ⊔ B').preimage f := by rw [Subcomplex.preimage_max]; exact sup_le_sup h h'
  have s : Subcomplex.BicartSq (A ⊓ A') A A' (A ⊔ A') := ⟨rfl, rfl⟩
  have s' : Subcomplex.BicartSq (B ⊓ B') B B' (B ⊔ B') := ⟨rfl, rfl⟩
  exact isIso_toKanHomotopyCategory_map_of_isPushout s.isPushout s'.isPushout
    (subcomplexComparison f w) (subcomplexComparison f h) (subcomplexComparison f h') (subcomplexComparison f v)
    (subcomplexComparison_homOfLE f _ _ _ _) (subcomplexComparison_homOfLE f _ _ _ _)
    (subcomplexComparison_homOfLE f _ _ _ _) (subcomplexComparison_homOfLE f _ _ _ _)
    hInt hA hA'

private theorem finsetInf_le_preimage {I : Type*} {X Y : SSet.{u}} (f : X ⟶ Y)
    (A : I → X.Subcomplex) (B : I → Y.Subcomplex) (h : ∀ i, A i ≤ (B i).preimage f) (J : Finset I) :
    J.inf A ≤ (J.inf B).preimage f := by
  classical
  induction J using Finset.induction_on with
  | empty => exact le_top
  | @insert i J hi ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Subcomplex.preimage_min]
    exact inf_le_inf (h i) ih

private theorem finsetSup_le_preimage {I : Type*} {X Y : SSet.{u}} (f : X ⟶ Y)
    (A : I → X.Subcomplex) (B : I → Y.Subcomplex) (h : ∀ i, A i ≤ (B i).preimage f) (J : Finset I) :
    J.sup A ≤ (J.sup B).preimage f := by
  classical
  induction J using Finset.induction_on with
  | empty => exact bot_le
  | @insert i J hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Subcomplex.preimage_max]
    exact sup_le_sup (h i) ih

private theorem finsetCover_le_preimage {I : Type*} {X Y : SSet.{u}} (f : X ⟶ Y)
    (A : I → X.Subcomplex) (B : I → Y.Subcomplex) (h : ∀ i, A i ≤ (B i).preimage f)
    (J K : Finset I) : J.sup A ⊓ K.inf A ≤ (J.sup B ⊓ K.inf B).preimage f := by
  rw [Subcomplex.preimage_min]
  exact inf_le_inf (finsetSup_le_preimage f A B h J) (finsetInf_le_preimage f A B h K)

private theorem inf_cover_intersection {L : Type*} [Lattice L] (a b c : L) :
    a ⊓ (b ⊓ c) = (b ⊓ c) ⊓ (a ⊓ c) :=
  le_antisymm (le_inf inf_le_right (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
    (le_inf (inf_le_right.trans inf_le_left) inf_le_left)

private theorem subcomplex_inf_sup_right {X : SSet.{u}} (A B C : X.Subcomplex) :
    A ⊓ C ⊔ B ⊓ C = (A ⊔ B) ⊓ C := by
  ext n x
  change (x ∈ A.obj n ∧ x ∈ C.obj n) ∨ (x ∈ B.obj n ∧ x ∈ C.obj n) ↔
    (x ∈ A.obj n ∨ x ∈ B.obj n) ∧ x ∈ C.obj n
  tauto

private theorem finsetCover_isIso_of_intersections {I : Type*} {X Y : SSet.{u}} (f : X ⟶ Y)
    (A : I → X.Subcomplex) (B : I → Y.Subcomplex) (h : ∀ i, A i ≤ (B i).preimage f)
    (hInt : ∀ J, IsIso (toKanHomotopyCategory.map (subcomplexComparison f (finsetInf_le_preimage f A B h J))))
    (J : Finset I) :
    IsIso (toKanHomotopyCategory.map (subcomplexComparison f (finsetSup_le_preimage f A B h J))) := by
  classical
  suffices ∀ K, IsIso (toKanHomotopyCategory.map (subcomplexComparison f (finsetCover_le_preimage f A B h J K))) by
    exact subcomplexComparison_isIso_of_eq f (this ∅) (by simp) (by simp)
  induction J using Finset.induction_on with
  | empty =>
    intro K
    let g := subcomplexComparison f (show (⊥ : X.Subcomplex) ≤ (⊥ : Y.Subcomplex).preimage f from bot_le)
    have : IsIso g := isIso_of_isInitial Subcomplex.isInitialBot Subcomplex.isInitialBot _
    have hi : IsIso (toKanHomotopyCategory.map g) := inferInstance
    exact subcomplexComparison_isIso_of_eq f hi (by simp) (by simp)
  | @insert i J hi ih =>
    intro K
    have hA : A i ⊓ K.inf A ≤ (B i ⊓ K.inf B).preimage f := by
      rw [Subcomplex.preimage_min]
      exact inf_le_inf (h i) (finsetInf_le_preimage f A B h K)
    have hA' := finsetCover_le_preimage f A B h J K
    have hNew : IsIso (toKanHomotopyCategory.map (subcomplexComparison f hA)) := by
      exact subcomplexComparison_isIso_of_eq f (hInt (insert i K)) (Finset.inf_insert) (Finset.inf_insert)
    have hOverlap : IsIso (toKanHomotopyCategory.map (subcomplexComparison f
        (show A i ⊓ K.inf A ⊓ (J.sup A ⊓ K.inf A) ≤
            (B i ⊓ K.inf B ⊓ (J.sup B ⊓ K.inf B)).preimage f by
          rw [Subcomplex.preimage_min]
          exact inf_le_inf hA hA'))) := by
      exact subcomplexComparison_isIso_of_eq f (ih (insert i K))
        (by rw [Finset.inf_insert]; exact inf_cover_intersection _ _ _)
        (by rw [Finset.inf_insert]; exact inf_cover_intersection _ _ _)
    exact subcomplexComparison_isIso_of_eq f (subcomplexComparison_sup_isIso f hA hA' hNew (ih K) hOverlap)
      (by rw [Finset.sup_insert]; exact subcomplex_inf_sup_right _ _ _)
      (by rw [Finset.sup_insert]; exact subcomplex_inf_sup_right _ _ _)

private def nerveTimedMap {A : Type u} [Preorder A] (s : A → A) (hs : Monotone s)
    (hle : ∀ a, s a ≤ a) : (nerve A ⊗ (Δ[1] : SSet.{u})) ⟶ nerve A where
  app _ := ↾fun x ↦
    let t := (SSet.stdSimplex.objEquiv x.2).toOrderHom
    Monotone.functor (f := fun i ↦ if t i = 0 then s (x.1.obj i) else x.1.obj i) (by
      intro i j h
      have hA := leOfHom (x.1.map (homOfLE h))
      have hT : t i ≤ t j := t.monotone h
      dsimp only
      by_cases hi : t i = 0
      · by_cases hj : t j = 0
        · simpa only [ite_eq_left hi, ite_eq_left hj] using hs hA
        · simpa only [ite_eq_left hi, ite_eq_right hj] using (hle _).trans hA
      · have hj : t j ≠ 0 := fun e ↦ hi (Fin.le_zero_iff.mp (e ▸ hT))
        simpa only [ite_eq_right hi, ite_eq_right hj] using hA)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    rfl

private theorem nerveTimedMap_obj {A : Type u} [Preorder A] (s : A → A) (hs : Monotone s)
    (hle : ∀ a, s a ≤ a) {n : ℕ} (x : (nerve A) _⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌)
    (j : Fin (n + 1)) : ((nerveTimedMap s hs hle).app _ (x, t)).obj j =
      if t j = 0 then s (x.obj j) else x.obj j := rfl

private theorem subcomplexTerminal_hasHomotopyInverse {A : Type u} [Preorder A]
    (T : (nerve A).Subcomplex) (c : A) (hc : nerveEquiv.symm c ∈ T.obj (op ⦋0⦌))
    (s : A → A) (hs : Monotone s) (hle : ∀ a, s a ≤ a)
    (hAt : ∀ {n : ℕ} (x : T.obj (op ⦋n⦌)) (j : Fin (n + 1)), s (x.val.obj j) = c)
    (hClosed : ∀ {n : ℕ} (x : T.obj (op ⦋n⦌)) (t : (Δ[1] : SSet.{u}) _⦋n⦌),
      (nerveTimedMap s hs hle).app _ (x.val, t) ∈ T.obj (op ⦋n⦌)) :
    HasSimplicialHomotopyInverse (terminal.from T.toSSet) := by
  let z : T.toSSet _⦋0⦌ := ⟨nerveEquiv.symm c, hc⟩
  let m := (T.ι ▷ (Δ[1] : SSet.{u})) ≫ nerveTimedMap s hs hle
  let H := Subcomplex.lift m (by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
    exact hClosed x t)
  have h₀ : (SSet.ι₀ : T.toSSet ⟶ T.toSSet ⊗ Δ[1]) ≫ H =
      terminal.from T.toSSet ≫ SSet.const z := by
    rw [SSet.comp_const]
    apply (cancel_mono T.ι).mp
    rw [Category.assoc, Subcomplex.lift_ι, SSet.const_comp]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    change (if (0 : Fin 2) = 0 then s (x.val.obj j) else x.val.obj j) = c
    exact hAt x j
  have h₁ : (SSet.ι₁ : T.toSSet ⟶ T.toSSet ⊗ Δ[1]) ≫ H = 𝟙 _ := by
    apply (cancel_mono T.ι).mp
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    change (if (1 : Fin 2) = 0 then s (x.val.obj j) else x.val.obj j) = x.val.obj j
    rw [ite_eq_right (by decide)]
  refine ⟨SSet.const z, ⟨⟨H, h₀, h₁, ?_⟩⟩, ?_⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim
  · rw [terminalIsTerminal.hom_ext (SSet.const z ≫ terminal.from T.toSSet) (𝟙 _)]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

private theorem mem_finsetInf_subcomplex_iff {I : Type*} {X : SSet.{u}} (A : I → X.Subcomplex)
    (J : Finset I) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    x ∈ (J.inf A).obj m ↔ ∀ i ∈ J, x ∈ (A i).obj m := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J _ ih =>
    rw [Finset.inf_insert]
    change (x ∈ (A i).obj m ∧ x ∈ (J.inf A).obj m) ↔ _
    rw [ih]
    simp only [Finset.forall_mem_insert]

private theorem cubeBoundaryCover_castSucc {d : ℕ} (i : Fin d) :
    cubeBoundaryCover.{u} i.castSucc = simplicialCubeUpperFace i := by
  simp only [cubeBoundaryCover, Fin.val_castSucc, dite_eq_left i.isLt]

private theorem cubeBoundaryCover_last (d : ℕ) :
    cubeBoundaryCover.{u} (Fin.last d) = ⨆ j : Fin d, simplicialCubeLowerFace j := by
  simp [cubeBoundaryCover]

private theorem mem_cubeBoundaryIntersection_iff {d n : ℕ} (J : Finset (Fin (d + 1)))
    (x : (simplicialCube.{u} d) _⦋n⦌) : x ∈ (J.inf cubeBoundaryCover).obj (op ⦋n⦌) ↔
      (∀ i : Fin d, i.castSucc ∈ J → ULift.up i ∈ x.obj 0) ∧
      (Fin.last d ∈ J → ∃ i : Fin d, ULift.up i ∉ x.obj (Fin.last n)) := by
  rw [mem_finsetInf_subcomplex_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun hi ↦ ?_⟩
    · have hx := h i.castSucc hi
      rw [cubeBoundaryCover_castSucc] at hx
      exact hx
    · have hx := h (Fin.last d) hi
      rw [cubeBoundaryCover_last, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
      exact hx
  · rintro ⟨hu, hl⟩ i
    induction i using Fin.lastCases with
    | last =>
      intro hi
      rw [cubeBoundaryCover_last, Subfunctor.iSup_obj, Set.mem_iUnion]
      exact hl hi
    | cast i =>
      intro hi
      rw [cubeBoundaryCover_castSucc]
      exact hu i hi

private theorem cubeBoundaryIntersection_univ (d : ℕ) :
    (Finset.univ : Finset (Fin (d + 1))).inf cubeBoundaryCover.{u} = ⊥ := by
  ext m x
  obtain ⟨⟨n⟩⟩ := m
  rw [mem_cubeBoundaryIntersection_iff]
  constructor
  · rintro ⟨hu, hl⟩
    obtain ⟨i, hi⟩ := hl (Finset.mem_univ _)
    exact (hi (leOfHom (x.map (homOfLE (Fin.zero_le (Fin.last n)))) (hu i (Finset.mem_univ _)))).elim
  · exact False.elim

private def requiredCubeCoordinates {d : ℕ} (J : Finset (Fin (d + 1))) :
    Set (ULift.{u} (Fin d)) := {i | i.down.castSucc ∈ J}

private theorem exists_unrequiredCoordinate {d : ℕ} {J : Finset (Fin (d + 1))}
    (hJ : J ≠ Finset.univ) (hl : Fin.last d ∈ J) : ∃ i : Fin d, i.castSucc ∉ J := by
  classical
  by_contra h
  push Not at h
  apply hJ
  rw [Finset.eq_univ_iff_forall]
  exact fun i ↦ Fin.lastCases hl h i

private theorem cubeBoundaryIntersection_hasHomotopyInverse {d : ℕ} (J : Finset (Fin (d + 1)))
    (hJ : J ≠ Finset.univ) :
    HasSimplicialHomotopyInverse (terminal.from ((J.inf cubeBoundaryCover.{u}).toSSet)) := by
  let c := requiredCubeCoordinates.{u} J
  let s : Set (ULift.{u} (Fin d)) → Set (ULift.{u} (Fin d)) := fun x ↦ x ∩ c
  let hs : Monotone s := fun _ _ h ↦ Set.inter_subset_inter_left c h
  let hle : ∀ x, s x ≤ x := fun _ ↦ Set.inter_subset_left
  refine subcomplexTerminal_hasHomotopyInverse _ c ?_ s hs hle ?_ ?_
  · apply (mem_cubeBoundaryIntersection_iff J (nerveEquiv.symm c)).mpr
    exact ⟨fun _ hi ↦ hi, fun hl ↦ exists_unrequiredCoordinate hJ hl⟩
  · intro n x j
    obtain ⟨hu, _⟩ := (mem_cubeBoundaryIntersection_iff J x.val).mp x.property
    apply Set.inter_eq_right.mpr
    intro i hi
    exact leOfHom (x.val.map (homOfLE (Fin.zero_le j))) (hu i.down hi)
  · intro n x t
    let y := (nerveTimedMap s hs hle).app _ (x.val, t)
    obtain ⟨hu, hl⟩ := (mem_cubeBoundaryIntersection_iff J x.val).mp x.property
    apply (mem_cubeBoundaryIntersection_iff J y).mpr
    constructor
    · intro i hi
      change ULift.up i ∈ ((nerveTimedMap s hs hle).app _ (x.val, t)).obj 0
      rw [nerveTimedMap_obj]
      split_ifs
      · exact ⟨hu i hi, hi⟩
      · exact hu i hi
    · intro hJlast
      obtain ⟨i, hi⟩ := hl hJlast
      refine ⟨i, ?_⟩
      change ULift.up i ∉ ((nerveTimedMap s hs hle).app _ (x.val, t)).obj (Fin.last n)
      rw [nerveTimedMap_obj]
      split_ifs
      · exact fun hx ↦ hi hx.1
      · exact hi

private def subcomplexPreimageIso {X Y : SSet.{u}} (e : X ≅ Y) (B : Y.Subcomplex) :
    (B.preimage e.hom).toSSet ≅ B.toSSet where
  hom := subcomplexComparison e.hom le_rfl
  inv := subcomplexComparison e.inv (by rw [← Subcomplex.preimage_comp, Iso.inv_hom_id, Subcomplex.preimage_id])
  hom_inv_id := by
    apply (cancel_mono (B.preimage e.hom).ι).mp
    simp only [Category.assoc, subcomplexComparison_ι, subcomplexComparison_ι_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono B.ι).mp
    simp only [Category.assoc, subcomplexComparison_ι, subcomplexComparison_ι_assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]

private def simplexBoundaryCover {d : ℕ} (i : Fin (d + 1)) : (Δ[d] : SSet.{u}).Subcomplex :=
  SSet.stdSimplex.face {i}ᶜ

private theorem simplexBoundaryIntersection_eq {d : ℕ} (J : Finset (Fin (d + 1))) :
    J.inf simplexBoundaryCover.{u} = SSet.stdSimplex.face Jᶜ := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J _ ih =>
    rw [Finset.inf_insert, ih, simplexBoundaryCover, SSet.stdSimplex.face_inter_face]
    congr 1
    ext j
    simp [Finset.mem_compl]

private theorem simplexBoundaryIntersection_univ (d : ℕ) :
    (Finset.univ : Finset (Fin (d + 1))).inf simplexBoundaryCover.{u} = ⊥ := by
  rw [simplexBoundaryIntersection_eq]
  simp

private theorem simplexFaceTerminal_isIso {d : ℕ} (J : Finset (Fin (d + 1))) (hJ : J.Nonempty) :
    IsIso (toKanHomotopyCategory.map (terminal.from ((SSet.stdSimplex.face.{u} J).toSSet))) := by
  let e := (SSet.stdSimplex.isoNerve.{u} d).symm
  let B := SSet.stdSimplex.face.{u} J
  let T := B.preimage e.hom
  let c := J.min' hJ
  let s : ULift.{u} (Fin (d + 1)) → ULift.{u} (Fin (d + 1)) := fun x ↦ min (ULift.up c) x
  let hs : Monotone s := fun _ _ h ↦ min_le_min_left _ h
  let hle : ∀ x, s x ≤ x := fun _ ↦ min_le_right _ _
  have hc : c ∈ J := J.min'_mem hJ
  have hmem {n : ℕ} (x : (nerve (ULift.{u} (Fin (d + 1)))) _⦋n⦌) :
      x ∈ T.obj (op ⦋n⦌) ↔ ∀ j : Fin (n + 1), (x.obj j).down ∈ J := by
    change (SSet.stdSimplex.isoNerve d).inv.app _ x ∈ B.obj _ ↔ _
    rw [SSet.stdSimplex.mem_face_iff]
    rfl
  have hT : HasSimplicialHomotopyInverse (terminal.from T.toSSet) := by
    refine subcomplexTerminal_hasHomotopyInverse T (ULift.up c) ?_ s hs hle ?_ ?_
    · exact (hmem _).mpr (fun _ ↦ hc)
    · intro n x j
      exact min_eq_left (J.min'_le _ ((hmem x.val).mp x.property j))
    · intro n x t
      apply (hmem _).mpr
      intro j
      rw [nerveTimedMap_obj]
      split_ifs
      · have h : s (x.val.obj j) = ULift.up c := min_eq_left (J.min'_le _ ((hmem x.val).mp x.property j))
        rw [h]
        exact hc
      · exact (hmem x.val).mp x.property j
  let i := (subcomplexPreimageIso e B).hom
  have hI : IsIso (toKanHomotopyCategory.map i) := inferInstance
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map i), ← Functor.map_comp]
  rw [terminalIsTerminal.hom_ext (i ≫ terminal.from B.toSSet) (terminal.from T.toSSet)]
  exact inverted_of_homotopyInverse hT

private theorem subcomplexComparison_isIso_of_terminal {X Y : SSet.{u}} (f : X ⟶ Y)
    {A : X.Subcomplex} {B : Y.Subcomplex} (h : A ≤ B.preimage f)
    (hA : IsIso (toKanHomotopyCategory.map (terminal.from A.toSSet)))
    (hB : IsIso (toKanHomotopyCategory.map (terminal.from B.toSSet))) :
    IsIso (toKanHomotopyCategory.map (subcomplexComparison f h)) := by
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (terminal.from B.toSSet)), ← Functor.map_comp]
  rwa [terminalIsTerminal.hom_ext (subcomplexComparison f h ≫ terminal.from B.toSSet) (terminal.from A.toSSet)]

private theorem cubeBoundaryIntersectionComparison_isIso {d : ℕ} (J : Finset (Fin (d + 1))) :
    IsIso (toKanHomotopyCategory.map (subcomplexComparison (simplicialCubeToSimplex.{u} d)
      (finsetInf_le_preimage _ cubeBoundaryCover simplexBoundaryCover cubeBoundaryCover_le_preimage J))) := by
  classical
  by_cases hJ : J = Finset.univ
  · subst J
    let g := subcomplexComparison (simplicialCubeToSimplex d)
      (show (⊥ : (simplicialCube.{u} d).Subcomplex) ≤ (⊥ : (Δ[d] : SSet.{u}).Subcomplex).preimage _ from bot_le)
    have : IsIso g := isIso_of_isInitial Subcomplex.isInitialBot Subcomplex.isInitialBot _
    have hi : IsIso (toKanHomotopyCategory.map g) := inferInstance
    exact subcomplexComparison_isIso_of_eq (simplicialCubeToSimplex.{u} d) hi (cubeBoundaryIntersection_univ d).symm
      (simplexBoundaryIntersection_univ d).symm
  · apply subcomplexComparison_isIso_of_terminal
    · exact inverted_of_homotopyInverse (cubeBoundaryIntersection_hasHomotopyInverse J hJ)
    · have hN : Jᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hJ ((Finset.compl_eq_empty_iff J).mp h))
      rw [simplexBoundaryIntersection_eq]
      exact simplexFaceTerminal_isIso Jᶜ hN

/-- The actual boundary map from the simplicial cube to the simplex is
inverted in the ordinary Kan homotopy category. -/
theorem simplicialCubeBoundaryToSimplexBoundary_isIso_kanClass (d : ℕ) :
    IsIso (toKanHomotopyCategory.map (simplicialCubeBoundaryToSimplexBoundary.{u} d)) := by
  classical
  change IsIso (toKanHomotopyCategory.map (subcomplexComparison (simplicialCubeToSimplex d)
    (simplicialCubeBoundary_le_preimage d)))
  have h := finsetCover_isIso_of_intersections (simplicialCubeToSimplex d)
    cubeBoundaryCover simplexBoundaryCover cubeBoundaryCover_le_preimage cubeBoundaryIntersectionComparison_isIso
    (Finset.univ : Finset (Fin (d + 1)))
  exact subcomplexComparison_isIso_of_eq _ h (by rw [Finset.sup_univ_eq_iSup, iSup_cubeBoundaryCover])
    (by rw [Finset.sup_univ_eq_iSup, SSet.boundary_eq_iSup]; rfl)

private theorem isIso_subcomplexTop_ι (X : SSet.{u}) : IsIso ((⊤ : X.Subcomplex).ι) := by
  let g := Subcomplex.lift (𝟙 X) (show Subcomplex.range (𝟙 X) ≤ ⊤ from le_top)
  refine ⟨⟨g, ?_, Subcomplex.lift_ι _ _⟩⟩
  apply (cancel_mono (⊤ : X.Subcomplex).ι).mp
  rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]

/-- The entire cube-to-simplex map is also inverted in the ordinary Kan
homotopy category. -/
theorem simplicialCubeToSimplex_isIso_kanClass (d : ℕ) :
    IsIso (toKanHomotopyCategory.map (simplicialCubeToSimplex.{u} d)) := by
  let f := simplicialCubeToSimplex.{u} d
  let A : (simplicialCube.{u} d).Subcomplex := ⊤
  let B : (Δ[d] : SSet.{u}).Subcomplex := ⊤
  have h : A ≤ B.preimage f := le_top
  have hTop := subcomplexComparison_isIso_of_eq f (h' := h) (cubeBoundaryIntersectionComparison_isIso (d := d) ∅)
    (show (∅ : Finset (Fin (d + 1))).inf cubeBoundaryCover = A by simp [A])
    (show (∅ : Finset (Fin (d + 1))).inf simplexBoundaryCover = B by simp [B])
  have := isIso_subcomplexTop_ι (simplicialCube.{u} d)
  have := isIso_subcomplexTop_ι (Δ[d] : SSet.{u})
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map A.ι), ← Functor.map_comp,
    ← subcomplexComparison_ι f h, Functor.map_comp, isIso_comp_right_iff]
  exact hTop

private theorem vertexLifting_iff_surjective {X Y : SSet.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (initial.to (Δ[0] : SSet.{u})) p ↔
      Function.Surjective (p.app (op ⦋0⦌)) := by
  constructor
  · intro h y
    let b := SSet.yonedaEquiv.symm y
    let sq : CommSq (initial.to X) (initial.to (Δ[0] : SSet.{u})) p b :=
      ⟨initialIsInitial.hom_ext _ _⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    refine ⟨SSet.yonedaEquiv l.l, ?_⟩
    rw [← SSet.yonedaEquiv_comp, l.fac_right, Equiv.apply_symm_apply]
  · intro h
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨x, hx⟩ := h (SSet.yonedaEquiv b)
    refine ⟨⟨SSet.yonedaEquiv.symm x, initialIsInitial.hom_ext _ _, ?_⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]

private theorem endpoint_isAnodyne (i : Fin 2) : anodyneExtensions (stdSimplex.δ.{u} i) := by
  fin_cases i
  · exact rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint
  · exact leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint

private theorem endpoint_lift_of_fibration {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (e : Y _⦋1⦌) (i j : Fin 2) (x : X _⦋0⦌) (h : p.app (op ⦋0⦌) x = Y.δ i e) :
    ∃ y : X _⦋0⦌, p.app (op ⦋0⦌) y = Y.δ j e := by
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  let b : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm e
  have hb (k : Fin 2) : SSet.yonedaEquiv (stdSimplex.δ k ≫ b) = Y.δ k e := by
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ k) ≫ b) = Y.δ k e
    rw [← SSet.yonedaEquiv_naturality]
    exact congrArg (Y.δ k) (SSet.yonedaEquiv.apply_symm_apply e)
  let sq : CommSq a (stdSimplex.δ i) p b := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp a p, Equiv.apply_symm_apply, h, hb]⟩
  have hl := endpoint_isAnodyne.{u} i p ((HomotopicalAlgebra.fibration_iff p).mp inferInstance)
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  refine ⟨SSet.yonedaEquiv (stdSimplex.δ j ≫ l.l), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, l.fac_right, hb]

/-- A Kan fibration lifts a vertex `y` of the base to any connected component of the total space
whose image is the component of `y`. -/
theorem exists_vertex_of_mapπ₀_eq {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    {y : Y _⦋0⦌} (x : π₀ X) (hx : mapπ₀ p x = π₀.mk y) :
    ∃ v : X _⦋0⦌, p.app (op ⦋0⦌) v = y := by
  let inImage : π₀ Y → Prop := π₀.lift (fun y ↦ ∃ x, p.app (op ⦋0⦌) x = y) (by
    intro a b e
    apply propext
    constructor
    · rintro ⟨x, hx⟩
      simpa only [e.tgt_eq] using endpoint_lift_of_fibration p e.edge 1 0 x (hx.trans e.src_eq.symm)
    · rintro ⟨x, hx⟩
      simpa only [e.src_eq] using endpoint_lift_of_fibration p e.edge 0 1 x (hx.trans e.tgt_eq.symm))
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rw [mapπ₀_mk] at hx
  change inImage (π₀.mk y)
  rw [← hx]
  exact ⟨v, rfl⟩

private theorem bijective_mapπ₀_of_homotopyInverse {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) : Function.Bijective (mapπ₀ f) :=
  (isIso_iff_bijective (π₀Functor.map f)).mp (simplicialGeometricWeakEquivalences_invertedBy_components f
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hf))

private abbrev liftingMatch {A C X Y : SSet.{u}} (i : A ⟶ C) (p : X ⟶ Y) :=
  Functor.PullbackObjObj.ofHasPullback internalHom i p

private def functionPointEquiv (A X : SSet.{u}) :
    (A ⟶ X) ≃ ((Δ[0] : SSet.{u}) ⟶ (ihom A).obj X) :=
  (functionSpaceVertexEquiv A X).trans SSet.yonedaEquiv.symm

private theorem functionPoint_pre {A C X : SSet.{u}} (i : A ⟶ C) (f : C ⟶ X) :
    functionPointEquiv C X f ≫ (pre i).app X = functionPointEquiv A X (i ≫ f) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionPointEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    using functionSpaceVertexEquiv_pre i f

private theorem functionPoint_post {A X Y : SSet.{u}} (f : A ⟶ X) (p : X ⟶ Y) :
    functionPointEquiv A X f ≫ (ihom A).map p = functionPointEquiv A Y (f ≫ p) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionPointEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    using functionSpaceVertexEquiv_post f p

private def matchingPoint {A C X Y : SSet.{u}} {i : A ⟶ C} {p : X ⟶ Y}
    {f : A ⟶ X} {g : C ⟶ Y} (sq : CommSq f i p g) :
    (Δ[0] : SSet.{u}) ⟶ (liftingMatch i p).pt :=
  (liftingMatch i p).isPullback.lift (functionPointEquiv A X f) (functionPointEquiv C Y g)
    ((functionPoint_post f p).trans ((congrArg _ sq.w).trans (functionPoint_pre i g).symm))

private theorem matchingPoint_fst {A C X Y : SSet.{u}} {i : A ⟶ C} {p : X ⟶ Y}
    {f : A ⟶ X} {g : C ⟶ Y} (sq : CommSq f i p g) :
    matchingPoint sq ≫ (liftingMatch i p).fst = functionPointEquiv A X f :=
  IsPullback.lift_fst _ _ _ _

private theorem matchingPoint_snd {A C X Y : SSet.{u}} {i : A ⟶ C} {p : X ⟶ Y}
    {f : A ⟶ X} {g : C ⟶ Y} (sq : CommSq f i p g) :
    matchingPoint sq ≫ (liftingMatch i p).snd = functionPointEquiv C Y g :=
  IsPullback.lift_snd _ _ _ _

private theorem matchingPoint_hasLift_iff {A C X Y : SSet.{u}} {i : A ⟶ C} {p : X ⟶ Y}
    {f : A ⟶ X} {g : C ⟶ Y} (sq : CommSq f i p g) :
    sq.HasLift ↔ ∃ x : ((ihom C).obj X) _⦋0⦌,
      (liftingMatch i p).π.app (op ⦋0⦌) x = SSet.yonedaEquiv (matchingPoint sq) := by
  let D := liftingMatch i p
  have hfst (k : C ⟶ X) : (functionPointEquiv C X k ≫ D.π) ≫ D.fst =
      functionPointEquiv A X (i ≫ k) :=
    (Category.assoc _ _ _).trans ((congrArg (functionPointEquiv C X k ≫ ·) D.π_fst).trans
      (functionPoint_pre i k))
  have hsnd (k : C ⟶ X) : (functionPointEquiv C X k ≫ D.π) ≫ D.snd =
      functionPointEquiv C Y (k ≫ p) :=
    (Category.assoc _ _ _).trans ((congrArg (functionPointEquiv C X k ≫ ·) D.π_snd).trans
      (functionPoint_post k p))
  constructor
  · intro hl
    obtain ⟨l⟩ := hl.exists_lift
    have he : functionPointEquiv C X l.l ≫ D.π = matchingPoint sq :=
      D.isPullback.hom_ext ((hfst l.l).trans ((congrArg _ l.fac_left).trans (matchingPoint_fst sq).symm))
        ((hsnd l.l).trans ((congrArg _ l.fac_right).trans (matchingPoint_snd sq).symm))
    refine ⟨SSet.yonedaEquiv (functionPointEquiv C X l.l), ?_⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv he)
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := (functionPointEquiv C X).surjective (SSet.yonedaEquiv.symm x)
    have he : functionPointEquiv C X k ≫ D.π = matchingPoint sq := by
      apply SSet.yonedaEquiv.injective
      exact (SSet.yonedaEquiv_comp _ _).trans
        ((congrArg (D.π.app (op ⦋0⦌)) ((congrArg SSet.yonedaEquiv hk).trans
          (Equiv.apply_symm_apply _ _))).trans hx)
    exact ⟨⟨⟨k, (functionPointEquiv A X).injective
      ((hfst k).symm.trans ((congrArg (· ≫ D.fst) he).trans (matchingPoint_fst sq))),
      (functionPointEquiv C Y).injective
        ((hsnd k).symm.trans ((congrArg (· ≫ D.snd) he).trans (matchingPoint_snd sq)))⟩⟩⟩

private theorem precompose_lift_square {A A' C C' X Y : SSet.{u}}
    {i : A ⟶ C} {i' : A' ⟶ C'} {p : X ⟶ Y} {f : A ⟶ X} {g : C ⟶ Y}
    (sq : CommSq f i p g) (s : A' ⟶ A) (t : C' ⟶ C) (w : i' ≫ t = s ≫ i) :
    CommSq (s ≫ f) i' p (t ≫ g) :=
  ⟨(Category.assoc _ _ _).trans ((congrArg (s ≫ ·) sq.w).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) w.symm).trans (Category.assoc _ _ _))))⟩

/-- A lift of an individual square after precomposing by a Kan-class
equivalence of pairs descends to a lift of the original square. -/
theorem hasLift_of_kanClass_pair {A A' C C' X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (i : A ⟶ C) [Mono i] (i' : A' ⟶ C') (p : X ⟶ Y) [Fibration p]
    (s : A' ⟶ A) (t : C' ⟶ C) (w : i' ≫ t = s ≫ i)
    (hs : IsIso (toKanHomotopyCategory.map s)) (ht : IsIso (toKanHomotopyCategory.map t))
    {f : A ⟶ X} {g : C ⟶ Y} (sq : CommSq f i p g)
    (hl : ∃ l : C' ⟶ X, i' ≫ l = s ≫ f ∧ l ≫ p = t ≫ g) :
    sq.HasLift := by
  let D := liftingMatch i p
  let D' := liftingMatch i' p
  let a : (ihom A).obj X ⟶ (ihom A').obj X := (pre s).app X
  let b : (ihom C).obj Y ⟶ (ihom C').obj Y := (pre t).app Y
  let z : (ihom A).obj Y ⟶ (ihom A').obj Y := (pre s).app Y
  let u : (ihom C).obj X ⟶ (ihom C').obj X := (pre t).app X
  have hw (K : SSet.{u}) : (pre i).app K ≫ (pre s).app K = (pre t).app K ≫ (pre i').app K := by
    simpa only [pre_map, NatTrans.comp_app] using congrArg (fun k ↦ (pre k).app K) w.symm
  have ha := (pre s).naturality p
  let ψ : D.pt ⟶ D'.pt := pullback.map ((ihom A).map p) ((pre i).app Y)
    ((ihom A').map p) ((pre i').app Y) a b z ha (hw Y)
  have hψ : HasSimplicialHomotopyInverse ψ :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (p := (ihom A).map p) (p' := (ihom A').map p)
      b a z (hw Y).symm ha.symm
      ((isIso_toKanHomotopyCategory_map_iff_pre t).mp ht Y)
      ((isIso_toKanHomotopyCategory_map_iff_pre s).mp hs X)
      ((isIso_toKanHomotopyCategory_map_iff_pre s).mp hs Y)
  have hψfst : ψ ≫ D'.fst = D.fst ≫ a := pullback.lift_fst _ _ _
  have hψsnd : ψ ≫ D'.snd = D.snd ≫ b := pullback.lift_snd _ _ _
  have hπ : D.π ≫ ψ = u ≫ D'.π := by
    apply pullback.hom_ext
    · change (D.π ≫ ψ) ≫ D'.fst = (u ≫ D'.π) ≫ D'.fst
      have hleft : (D.π ≫ ψ) ≫ D'.fst = (pre i).app X ≫ a :=
        (Category.assoc D.π ψ D'.fst).trans
          ((congrArg (D.π ≫ ·) hψfst).trans
            ((Category.assoc D.π D.fst a).symm.trans (congrArg (· ≫ a) D.π_fst)))
      have hright : (u ≫ D'.π) ≫ D'.fst = u ≫ (pre i').app X :=
        (Category.assoc u D'.π D'.fst).trans (congrArg (u ≫ ·) D'.π_fst)
      exact hleft.trans ((hw X).trans hright.symm)
    · change (D.π ≫ ψ) ≫ D'.snd = (u ≫ D'.π) ≫ D'.snd
      have hleft : (D.π ≫ ψ) ≫ D'.snd = (ihom C).map p ≫ b :=
        (Category.assoc D.π ψ D'.snd).trans
          ((congrArg (D.π ≫ ·) hψsnd).trans
            ((Category.assoc D.π D.snd b).symm.trans (congrArg (· ≫ b) D.π_snd)))
      have hright : (u ≫ D'.π) ≫ D'.snd = u ≫ (ihom C').map p :=
        (Category.assoc u D'.π D'.snd).trans (congrArg (u ≫ ·) D'.π_snd)
      exact hleft.trans (((pre t).naturality p).trans hright.symm)
  have hu : Function.Bijective (mapπ₀ u) :=
    bijective_mapπ₀_of_homotopyInverse ((isIso_toKanHomotopyCategory_map_iff_pre t).mp ht X)
  have hψ' := bijective_mapπ₀_of_homotopyInverse hψ
  let sq' := precompose_lift_square sq s t w
  have hpoint : matchingPoint sq ≫ ψ = matchingPoint sq' := by
    apply D'.isPullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (matchingPoint sq ≫ ·) hψfst).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ a) (matchingPoint_fst sq)).trans
            ((functionPoint_pre s f).trans (matchingPoint_fst sq').symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg (matchingPoint sq ≫ ·) hψsnd).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ b) (matchingPoint_snd sq)).trans
            ((functionPoint_pre t g).trans (matchingPoint_snd sq').symm))))
  let y := SSet.yonedaEquiv (matchingPoint sq)
  have hy : ψ.app (op ⦋0⦌) y = SSet.yonedaEquiv (matchingPoint sq') :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hpoint)
  obtain ⟨l, hleft, hright⟩ := hl
  have hl' : sq'.HasLift := ⟨⟨⟨l, hleft, hright⟩⟩⟩
  obtain ⟨x', hx'⟩ := (matchingPoint_hasLift_iff sq').mp hl'
  obtain ⟨x, hx⟩ := hu.surjective (π₀.mk x')
  let : Fibration D.π := SSet.fibration_pullbackObjObjπ D
  apply (matchingPoint_hasLift_iff sq).mpr
  apply exists_vertex_of_mapπ₀_eq D.π x
  apply hψ'.injective
  calc
    mapπ₀ ψ (mapπ₀ D.π x) = mapπ₀ (D.π ≫ ψ) x := (mapπ₀_comp_apply D.π ψ x).symm
    _ = mapπ₀ (u ≫ D'.π) x := congrArg (fun f ↦ mapπ₀ f x) hπ
    _ = mapπ₀ D'.π (mapπ₀ u x) := mapπ₀_comp_apply u D'.π x
    _ = mapπ₀ D'.π (π₀.mk x') := congrArg (mapπ₀ D'.π) hx
    _ = mapπ₀ ψ (π₀.mk y) :=
      (mapπ₀_mk D'.π x').trans
        ((congrArg π₀.mk (hx'.trans hy.symm)).trans (mapπ₀_mk ψ y).symm)

/-- A comparison of simplicial pairs that is inverted on both objects in the
Kan homotopy category transports lifting against an actual Kan fibration. -/
theorem hasLiftingProperty_of_kanClass_pair {A A' C C' X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (i : A ⟶ C) [Mono i] (i' : A' ⟶ C') (p : X ⟶ Y) [Fibration p]
    (s : A' ⟶ A) (t : C' ⟶ C) (w : i' ≫ t = s ≫ i)
    (hs : IsIso (toKanHomotopyCategory.map s)) (ht : IsIso (toKanHomotopyCategory.map t))
    (hl : HasLiftingProperty i' p) : HasLiftingProperty i p := by
  constructor
  intro f g sq
  obtain ⟨l⟩ := (hl.sq_hasLift (precompose_lift_square sq s t w)).exists_lift
  exact hasLift_of_kanClass_pair i i' p s t w hs ht sq ⟨l.l, l.fac_left, l.fac_right⟩

/-- For a Kan fibration between Kan complexes, the actual cubical boundary
tests are equivalent to lifting against all simplicial monomorphisms. -/
theorem cubicalBoundary_lifting_iff_rlp_monomorphisms {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) [Fibration p] : (∀ d, HasLiftingProperty (simplicialCubeBoundary d).ι p) ↔
      (monomorphisms SSet.{u}).rlp p := by
  constructor
  · intro h
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨d⟩
    exact hasLiftingProperty_of_kanClass_pair (SSet.boundary d).ι (simplicialCubeBoundary d).ι p
      (simplicialCubeBoundaryToSimplexBoundary d) (simplicialCubeToSimplex d)
      (simplicialCubeBoundaryToSimplexBoundary_ι d).symm
      (simplicialCubeBoundaryToSimplexBoundary_isIso_kanClass d) (simplicialCubeToSimplex_isIso_kanClass d) (h d)
  · intro h d
    exact h _ inferInstance

end

end HigherToposTheory
