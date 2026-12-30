module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.ConnectedObjects
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import LeanFormalizations.Quasicategories.NerveJoin
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Examples and negative controls for HTT Definition 7.2.2.1

Non-vacuous positive witnesses and negative controls for all three clauses of
[HTT Definition 7.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742):

1. **Pointed objects (`X_*`)**:
   - Positive witnesses: `id_2 : 2 ⟶ 2` in `nerve (Fin 3)` and the non-identity isomorphism
     `x₀ ⟶ x₁` (`x₀ ≠ x₁`) in `SSet.coherentIso.{0}` satisfy `IsPointedObject` and belong to
     `pointedObjects`.
   - Negative control: the arrow `0 ⟶ 2` in `nerve (Fin 3)` has final target `2` but non-final
     source `0`, so it does not satisfy `IsPointedObject` and is excluded from `pointedObjects`.
2. **Group objects (`Grp(X)`)**:
   - Positive witness: the constant simplicial object at `2` in `nerve (Fin 3)` is a group object
     and belongs to `groupObjects (nerve (Fin 3))` (and `groupObjectsInGroupoidObjects`).
   - Negative control 1 (groupoid object with non-final `U₀`): the constant simplicial object at
     `0` in `nerve (Fin 3)` is a groupoid object yet not a group object.
   - Negative control 2 (non-groupoid simplicial object with final `U₀`): the simplicial circle
     `S¹ = Δ¹ / ∂Δ¹` valued in the small category `FinCat` of finite ordinals has final `U₀ = 1`,
     yet fails the inner-horn `Λ[2, 1] ↪ Δ[2]` criterion for groupoid objects (and therefore is not
     a group object).
3. **Eilenberg–MacLane objects (`EM_n(X)`)** in the `∞`-topos `spaces.{0}`:
   - Positive witnesses: `B(ℤ/2)` with its basepoint is a non-final degree-`1` Eilenberg–MacLane
     object belonging to `eilenbergMacLaneObjectsInPointed spaces.{0} 1` (and admits a
     `0`-truncation with final codomain); the zero pointed object `1 ⟶ 1` is an Eilenberg–MacLane
     object of every degree `n : ℕ`.
   - Negative control 1 (non-truncated pointed object): `B(ℤ/2)` is `0`-connective and pointed, yet
     not `0`-truncated, hence not an Eilenberg–MacLane object of degree `0`.
   - Negative control 2 (truncated-only pointed object): the pointed discrete 2-point space is
     `1`-truncated and pointed, yet not `1`-connective, hence not an Eilenberg–MacLane object of
     degree `1`.
   - Negative control 3 (non-pointed morphism with `1`-truncated, `1`-connective target):
     `id : B(ℤ/2) ⟶ B(ℤ/2)` has `1`-truncated and `1`-connective target, yet non-final source,
     hence is neither a pointed object nor an Eilenberg–MacLane object of degree `1`.
-/

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.PointedGroupEMDefinition
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_endpoint_zero
    arrowVertexOfEdge_endpoint_one)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.PointedGroupEMDefinition

noncomputable section

/-! ### Part 1: Pointed objects (`X_*`) -/

private abbrev Chain3 : SSet.{0} := nerve (Fin 3)
private abbrev Walk : SSet.{0} := SSet.coherentIso.{0}

private theorem chain3_final_two : IsFinal Chain3 (nerveVertex (2 : Fin 3)) :=
  (isFinal_nerve_iff_nonempty_isTerminal (2 : Fin 3)).2
    ⟨IsTerminal.ofUniqueHom (fun i ↦ homOfLE (Fin.le_last i)) (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem chain3_not_final_zero : ¬ IsFinal Chain3 (nerveVertex (0 : Fin 3)) := by
  intro hFin
  obtain ⟨ht⟩ := (isFinal_nerve_iff_nonempty_isTerminal (0 : Fin 3)).1 hFin
  exact absurd (ht.from (2 : Fin 3)).le (by decide)

private theorem walk_x₀_ne_x₁ : SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁.{0} := fun h ↦
  Bool.false_ne_true (congrArg (fun v : Walk _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)

private theorem walk_final (x : Walk _⦋0⦌) : IsFinal Walk x := by
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective x
  exact (isFinal_nerve_iff_nonempty_isTerminal w).2
    ⟨IsTerminal.ofUniqueHom (fun _ ↦ default) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- The non-identity morphism `0 ⟶ 2` in `nerve (Fin 3)` as an `Edge`. -/
private def edgeZeroToTwo :
    Edge (nerveVertex (0 : Fin 3)) (nerveVertex (2 : Fin 3)) where
  edge := ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 2))
  src_eq := ComposableArrows.ext₀ rfl
  tgt_eq := ComposableArrows.ext₀ rfl

/-- The non-identity isomorphism `x₀ ⟶ x₁` in `SSet.coherentIso.{0}` as an `Edge`. -/
private def walkIsoEdge :
    Edge SSet.coherentIso.x₀.{0} SSet.coherentIso.x₁.{0} where
  edge := ComposableArrows.mk₁ (default : WalkingIso.zero ⟶ WalkingIso.one)
  src_eq := ComposableArrows.ext₀ rfl
  tgt_eq := ComposableArrows.ext₀ rfl

/-- Positive witnesses for Clause 1: `id_2` in `nerve (Fin 3)` and the non-identity isomorphism
`x₀ ⟶ x₁` in `SSet.coherentIso.{0}` are pointed objects and lie in `pointedObjects`. -/
example :
    IsPointedObject (arrowVertexOfEdge (Edge.id (nerveVertex (2 : Fin 3)))) ∧
    arrowVertexOfEdge (Edge.id (nerveVertex (2 : Fin 3))) ∈
      (pointedObjects Chain3).obj (op ⦋0⦌) ∧
    SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁.{0} ∧
    IsPointedObject (arrowVertexOfEdge walkIsoEdge) ∧
    arrowVertexOfEdge walkIsoEdge ∈ (pointedObjects Walk).obj (op ⦋0⦌) :=
  ⟨(isPointedObject_arrowVertexOfEdge_iff _).2 chain3_final_two,
    (mem_pointedObjects_arrowVertexOfEdge_iff _).2 chain3_final_two,
    walk_x₀_ne_x₁,
    (isPointedObject_arrowVertexOfEdge_iff _).2 (walk_final _),
    (mem_pointedObjects_arrowVertexOfEdge_iff _).2 (walk_final _)⟩

/-- Negative control for Clause 1: the morphism `0 ⟶ 2` in `nerve (Fin 3)` has final target `2`,
yet non-final source `0`, so it is NOT a pointed object and does NOT lie in `pointedObjects`. -/
example :
    IsFinal Chain3 ((arrowEndpoint Chain3 1).app (op ⦋0⦌) (arrowVertexOfEdge edgeZeroToTwo)) ∧
    ¬ IsPointedObject (arrowVertexOfEdge edgeZeroToTwo) ∧
    arrowVertexOfEdge edgeZeroToTwo ∉ (pointedObjects Chain3).obj (op ⦋0⦌) :=
  ⟨by rw [arrowVertexOfEdge_endpoint_one]; exact chain3_final_two,
    fun h ↦ chain3_not_final_zero ((isPointedObject_arrowVertexOfEdge_iff _).1 h),
    fun h ↦ chain3_not_final_zero ((mem_pointedObjects_arrowVertexOfEdge_iff _).1 h)⟩

/-! ### Part 2: Group objects (`Grp(X)`) -/

/-- Positive witness and groupoid-with-non-final-`U₀` negative control for Clause 2 in
`nerve (Fin 3)`. -/
example :
    IsGroupObject (SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn Chain3) ∧
    (simplicialObjectVertexEquiv Chain3).symm
        (SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn Chain3) ∈
      (groupObjects Chain3).obj (op ⦋0⦌) ∧
    IsGroupoidObject (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) ∧
    (simplicialObjectVertexEquiv Chain3).symm
        (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) ∈
      (groupoidObjects Chain3).obj (op ⦋0⦌) ∧
    ¬ IsGroupObject (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) ∧
    (simplicialObjectVertexEquiv Chain3).symm
        (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) ∉
      (groupObjects Chain3).obj (op ⦋0⦌) := by
  have h2 : IsGroupObject (SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn Chain3) :=
    (isGroupObject_const_iff (nerveVertex (2 : Fin 3))).2 chain3_final_two
  have h0_gpd :
      IsGroupoidObject (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) :=
    isGroupoidObject_const (nerveVertex (0 : Fin 3))
  have h0_not_grp :
      ¬ IsGroupObject (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) :=
    fun h ↦ chain3_not_final_zero ((isGroupObject_const_iff _).1 h)
  refine ⟨h2, (mem_groupObjects_symm_iff _).2 h2, h0_gpd, ?_, h0_not_grp,
    fun h ↦ h0_not_grp ((mem_groupObjects_symm_iff _).1 h)⟩
  rw [mem_groupoidObjects_obj_zero_iff, Equiv.apply_symm_apply]
  exact h0_gpd

/-! #### Negative control 2 for Clause 2: non-groupoid simplicial object with final `U₀` -/

/-- The small skeletal category of finite sets (`Obj = ℕ`, `Hom m n = Fin m → Fin n`). -/
private structure FinCat : Type where
  card : ℕ

private instance : SmallCategory FinCat where
  Hom m n := Fin m.card → Fin n.card
  id _ := id
  comp f g := g ∘ f

private abbrev finOne : FinCat := ⟨1⟩

private theorem finCat_final_one : IsFinal (nerve FinCat) (nerveVertex finOne) :=
  (isFinal_nerve_iff_nonempty_isTerminal finOne).2
    ⟨IsTerminal.ofUniqueHom (fun _ _ ↦ 0) (fun _ _ ↦ funext fun _ ↦ Subsingleton.elim _ _)⟩

/-- Indicator of a threshold `k : Fin (n + 1)`: constant `false` for `k = 0`, and `i ↦ (k ≤ i)` for
`1 ≤ k ≤ n`. -/
private def evalThresh (n : ℕ) (k i : Fin (n + 1)) : Bool :=
  decide (k.val ≠ 0 ∧ k.val ≤ i.val)

/-- Collapse a monotone predicate `g : Fin (m + 1) → Bool` to its threshold in `Fin (m + 1)`,
sending constant predicates to `0`. -/
private def toThresh (m : ℕ) (g : Fin (m + 1) → Bool) : Fin (m + 1) :=
  if h : g 0 = false ∧ ∃ j, g j = true then
    (Finset.univ.filter fun j ↦ g j = true).min'
      (let ⟨j, hj⟩ := h.2; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩)
  else 0

private theorem evalThresh_toThresh {m : ℕ} {g : Fin (m + 1) → Bool} (hmono : Monotone g)
    (h0 : g 0 = false) (h1 : ∃ j, g j = true) (i : Fin (m + 1)) :
    evalThresh m (toThresh m g) i = g i := by
  let S := Finset.univ.filter fun j : Fin (m + 1) ↦ g j = true
  have hne : S.Nonempty := let ⟨j, hj⟩ := h1; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have hk : toThresh m g = S.min' hne := dite_eq_left ⟨h0, h1⟩
  have hmem : S.min' hne ∈ S := Finset.min'_mem S hne
  have hgmin : g (S.min' hne) = true := (Finset.mem_filter.1 hmem).2
  have hne0 : (S.min' hne).val ≠ 0 := by
    intro hz
    have hEq : S.min' hne = 0 := Fin.ext hz
    rw [hEq, h0] at hgmin
    exact Bool.noConfusion hgmin
  rw [hk, evalThresh]
  cases hi : g i
  · rw [decide_eq_false_iff_not]
    rintro ⟨_, hle⟩
    have hle' : S.min' hne ≤ i := hle
    have htrue := hmono hle'
    rw [hgmin, hi] at htrue
    exact absurd htrue (by decide)
  · rw [decide_eq_true_iff]
    refine ⟨hne0, ?_⟩
    exact Finset.min'_le S i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

private theorem toThresh_const_false (m : ℕ) : toThresh m (fun _ ↦ false) = 0 :=
  dite_eq_right fun ⟨_, _, hj⟩ ↦ Bool.noConfusion hj

private theorem toThresh_const_true (m : ℕ) : toThresh m (fun _ ↦ true) = 0 :=
  dite_eq_right fun h ↦ Bool.noConfusion h.1

private theorem toThresh_evalThresh (n : ℕ) (k : Fin (n + 1)) :
    toThresh n (evalThresh n k) = k := by
  by_cases hk : k.val = 0
  · have hEq : k = 0 := Fin.ext hk
    subst hEq
    have hfun : evalThresh n 0 = fun _ ↦ false := by
      funext i
      simp [evalThresh]
    rw [hfun, toThresh_const_false]
  · have h0 : evalThresh n k 0 = false := by
      simp [evalThresh, hk]
    have hk_true : evalThresh n k k = true := by
      simp [evalThresh, hk]
    let S := Finset.univ.filter fun j : Fin (n + 1) ↦ evalThresh n k j = true
    have hne : S.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk_true⟩⟩
    rw [toThresh, dite_eq_left ⟨h0, ⟨k, hk_true⟩⟩]
    apply le_antisymm
    · exact Finset.min'_le S k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk_true⟩)
    · have hmem := (Finset.mem_filter.1 (Finset.min'_mem S hne)).2
      simp only [evalThresh, decide_eq_true_eq] at hmem
      exact hmem.2

private theorem evalThresh_monotone (n : ℕ) (k : Fin (n + 1)) : Monotone (evalThresh n k) := by
  intro a b hab
  by_cases ha : evalThresh n k a = true
  · have hb : evalThresh n k b = true := by
      simp only [evalThresh, decide_eq_true_eq] at ha ⊢
      exact ⟨ha.1, le_trans ha.2 hab⟩
    rw [ha, hb]
  · simp only [Bool.not_eq_true] at ha
    rw [ha]
    exact Bool.false_le _

/-- Action of a simplex map on the simplicial circle `S¹ = Δ¹ / ∂Δ¹` (`|S¹_n| = n + 1`). -/
private def s1Map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (n + 1)) : Fin (m + 1) :=
  toThresh m fun j ↦ evalThresh n k (α.toOrderHom j)

private theorem s1Map_id (n : ℕ) : s1Map (𝟙 ⦋n⦌) = id := by
  funext k
  exact toThresh_evalThresh n k

private theorem s1Map_comp {l m n : ℕ} (α : ⦋l⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) :
    s1Map (α ≫ β) = s1Map α ∘ s1Map β := by
  funext k
  simp only [Function.comp_apply, s1Map]
  let g : Fin (m + 1) → Bool := fun j ↦ evalThresh n k (β.toOrderHom j)
  have hg_mono : Monotone g := (evalThresh_monotone n k).comp β.toOrderHom.monotone
  by_cases h : g 0 = false ∧ ∃ j, g j = true
  · have hEq : (fun i : Fin (l + 1) ↦ evalThresh m (toThresh m g) (α.toOrderHom i)) =
        (fun i : Fin (l + 1) ↦ g (α.toOrderHom i)) :=
      funext fun i ↦ evalThresh_toThresh hg_mono h.1 h.2 (α.toOrderHom i)
    rw [hEq]
    rfl
  · have h0 : toThresh m g = 0 := dite_eq_right h
    rw [h0]
    have hRHS : toThresh l (fun i ↦ evalThresh m 0 (α.toOrderHom i)) = 0 := by
      have : (fun i : Fin (l + 1) ↦ evalThresh m 0 (α.toOrderHom i)) = fun _ ↦ false :=
        funext fun _ ↦ by simp [evalThresh]
      rw [this, toThresh_const_false]
    rw [hRHS]
    by_cases hg0 : g 0 = false
    · have hAllFalse : ∀ j, g j = false := by
        intro j
        cases hj : g j
        · rfl
        · exact False.elim (h ⟨hg0, j, hj⟩)
      have hfun : (fun i : Fin (l + 1) ↦ evalThresh n k ((α ≫ β).toOrderHom i)) =
          fun _ ↦ false :=
        funext fun i ↦ hAllFalse (α.toOrderHom i)
      rw [hfun, toThresh_const_false]
    · have hg0' : g 0 = true := Bool.eq_true_of_not_eq_false hg0
      have hAllTrue : ∀ j, g j = true := fun j ↦ by
        have hle := hg_mono (Fin.zero_le j)
        rw [hg0'] at hle
        exact Bool.eq_true_of_true_le hle
      have hfun : (fun i : Fin (l + 1) ↦ evalThresh n k ((α ≫ β).toOrderHom i)) =
          fun _ ↦ true :=
        funext fun i ↦ hAllTrue (α.toOrderHom i)
      rw [hfun, toThresh_const_true]

/-- The simplicial circle `S¹ = Δ¹ / ∂Δ¹` as a functor `(AsSmall SimplexCategory)ᵒᵖ ⥤ FinCat`. -/
private def s1Functor : (AsSmall.{0} SimplexCategory)ᵒᵖ ⥤ FinCat where
  obj x := ⟨(AsSmall.down.obj x.unop).len + 1⟩
  map f := s1Map (AsSmall.down.map f.unop)
  map_id x := s1Map_id (AsSmall.down.obj x.unop).len
  map_comp f g := s1Map_comp (AsSmall.down.map g.unop) (AsSmall.down.map f.unop)

/-- The simplicial circle `S¹` as a simplicial object in `nerve FinCat`. -/
private def s1Simplicial : SimplicialObjectIn (nerve FinCat) :=
  (nerveOpIso (AsSmall.{0} SimplexCategory)).inv ≫ nerveMap s1Functor

private theorem s1Simplicial_degree_zero_final :
    IsFinal (nerve FinCat) (SSet.yonedaEquiv (s1Simplicial.degree 0)) := by
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  have hval : s1Simplicial.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))) =
      nerveVertex finOne := by
    have hinv : (nerveOpIso (AsSmall.{0} SimplexCategory)).inv.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))) =
        nerveVertex (op (AsSmall.up.obj ⦋0⦌)) := by
      have hhom : (nerveOpIso (AsSmall.{0} SimplexCategory)).hom.app (op ⦋0⦌)
          (nerveVertex (op (AsSmall.up.obj ⦋0⦌))) =
          SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌)) := by
        apply SSet.opObjEquiv.injective
        apply ComposableArrows.ext₀
        exact nerveOpIso_hom_app_obj _ _ 0
      rw [← hhom]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (nerveOpIso (AsSmall.{0} SimplexCategory)).hom_inv_id (op ⦋0⦌)) _
    change (nerveMap s1Functor).app (op ⦋0⦌)
      ((nerveOpIso (AsSmall.{0} SimplexCategory)).inv.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌)))) = _
    rw [hinv]
    exact ComposableArrows.ext₀ rfl
  rw [hval]
  exact finCat_final_one

private abbrev horn21 : (Δ[2] : SSet.{0}).Subcomplex := SSet.horn 2 1

/-- For any simplex `σ` of `Λ[2, 1]`, its underlying monotone map `⦋k⦌ ⟶ ⦋2⦌` takes at most two
values, so `i ↦ decide (α i ≠ α 0)` defines a compatible simplicial map `Λ[2, 1] ⟶ S¹` sending both
edges `(0, 1)` and `(1, 2)` to the non-degenerate loop `1 : Fin 2`. -/
private def horn21SimplexMap (σ : CategoryOfSimplices (horn21 : SSet.{0})) : ⦋σ.dim⦌ ⟶ ⦋2⦌ :=
  SSet.stdSimplex.objEquiv (horn21.ι.app _ (SSet.yonedaEquiv σ.simplex))

private theorem horn21SimplexMap_avoids (σ : CategoryOfSimplices (horn21 : SSet.{0})) :
    (∀ i, (horn21SimplexMap σ).toOrderHom i ≠ 0) ∨
      (∀ i, (horn21SimplexMap σ).toOrderHom i ≠ 2) := by
  have hMem : (SSet.yonedaEquiv σ.simplex).val ∈ (SSet.horn.{0} 2 1).obj (op ⦋σ.dim⦌) :=
    (SSet.yonedaEquiv σ.simplex).property
  rw [SSet.horn_eq_iSup] at hMem
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hMem
  rcases hMem with ⟨⟨j, hj⟩, hFace⟩
  have hAvoid : ∀ i, (horn21SimplexMap σ).toOrderHom i ≠ j := fun i hi ↦
    (Finset.mem_compl.1 ((SSet.stdSimplex.mem_face_iff ({j}ᶜ : Finset (Fin 3)) _).1 hFace i))
      (Finset.mem_singleton.2 hi)
  have hj1 : j ≠ 1 := by simpa using hj
  fin_cases j
  · exact Or.inl hAvoid
  · exact absurd rfl hj1
  · exact Or.inr hAvoid

private def horn21LoopElem (σ : CategoryOfSimplices (horn21 : SSet.{0})) : Fin (σ.dim + 1) :=
  toThresh σ.dim fun i ↦ decide ((horn21SimplexMap σ).toOrderHom i ≠ (horn21SimplexMap σ).toOrderHom 0)

private theorem horn21LoopElem_natural {σ τ : CategoryOfSimplices (horn21 : SSet.{0})}
    (f : τ ⟶ σ) :
    s1Map ((CategoryOfSimplices.toComma (horn21 : SSet.{0})).map f).left (horn21LoopElem σ) =
      horn21LoopElem τ := by
  let α := ((CategoryOfSimplices.toComma (horn21 : SSet.{0})).map f).left
  have hComp : α ≫ horn21SimplexMap σ = horn21SimplexMap τ := by
    apply SSet.stdSimplex.fullyFaithful.map_injective
    rw [Functor.map_comp]
    have hId (a : ℕ) (φ : (Δ[a] : SSet.{0}) ⟶ Δ[2]) :
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ)) = φ := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      change 𝟙 ⦋a⦌ ≫ SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ) =
        SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ)
      exact Category.id_comp _
    change SSet.stdSimplex.map α ≫
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (σ.simplex ≫ horn21.ι))) =
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (τ.simplex ≫ horn21.ι)))
    rw [hId, hId, CategoryOfSimplices.stdSimplex_map_toComma_map_left, ← Category.assoc,
      CategoryOfSimplices.w f]
  have hτ_eq (i : Fin (τ.dim + 1)) :
      (horn21SimplexMap τ).toOrderHom i = (horn21SimplexMap σ).toOrderHom (α.toOrderHom i) := by
    rw [← hComp]; rfl
  let g : Fin (σ.dim + 1) → Bool :=
    fun i ↦ decide ((horn21SimplexMap σ).toOrderHom i ≠ (horn21SimplexMap σ).toOrderHom 0)
  have hg_mono : Monotone g := by
    intro a b hab
    by_cases ha : g a = true
    · have hne : (horn21SimplexMap σ).toOrderHom a ≠ (horn21SimplexMap σ).toOrderHom 0 := by
        simpa [g] using ha
      have h0le : (horn21SimplexMap σ).toOrderHom 0 ≤ (horn21SimplexMap σ).toOrderHom a :=
        (horn21SimplexMap σ).toOrderHom.monotone (Fin.zero_le a)
      have hlt : (horn21SimplexMap σ).toOrderHom 0 < (horn21SimplexMap σ).toOrderHom a :=
        lt_of_le_of_ne h0le hne.symm
      have hltb : (horn21SimplexMap σ).toOrderHom 0 < (horn21SimplexMap σ).toOrderHom b :=
        lt_of_lt_of_le hlt ((horn21SimplexMap σ).toOrderHom.monotone hab)
      have hb : g b = true := by simp [g, ne_of_gt hltb]
      rw [ha, hb]
    · simp only [Bool.not_eq_true] at ha
      rw [ha]
      exact Bool.false_le _
  change toThresh τ.dim (fun i ↦ evalThresh σ.dim (toThresh σ.dim g) (α.toOrderHom i)) =
    toThresh τ.dim fun i ↦ decide ((horn21SimplexMap τ).toOrderHom i ≠ (horn21SimplexMap τ).toOrderHom 0)
  by_cases hσ : g 0 = false ∧ ∃ j, g j = true
  · have hEval : (fun i ↦ evalThresh σ.dim (toThresh σ.dim g) (α.toOrderHom i)) =
        fun i ↦ g (α.toOrderHom i) :=
      funext fun i ↦ evalThresh_toThresh hg_mono hσ.1 hσ.2 (α.toOrderHom i)
    refine (congrArg (toThresh τ.dim) hEval).trans ?_
    by_cases hα0 : (horn21SimplexMap σ).toOrderHom (α.toOrderHom 0) =
        (horn21SimplexMap σ).toOrderHom 0
    · congr 1
      funext i
      rw [hτ_eq i, hτ_eq 0, hα0]
    · have hLHS : toThresh τ.dim (fun i ↦ g (α.toOrderHom i)) = 0 :=
        dite_eq_right fun hc ↦ by
          have hgα0 : g (α.toOrderHom 0) = true := by simp [g, hα0]
          have h0 : g (α.toOrderHom 0) = false := hc.1
          rw [hgα0] at h0
          exact Bool.noConfusion h0
      have hRHS : toThresh τ.dim
          (fun i ↦ decide ((horn21SimplexMap τ).toOrderHom i ≠ (horn21SimplexMap τ).toOrderHom 0)) =
          0 := by
        have hConst : ∀ i, (horn21SimplexMap τ).toOrderHom i = (horn21SimplexMap τ).toOrderHom 0 := by
          intro i
          rw [hτ_eq i, hτ_eq 0]
          have h0_lt : (horn21SimplexMap σ).toOrderHom 0 <
              (horn21SimplexMap σ).toOrderHom (α.toOrderHom 0) :=
            lt_of_le_of_ne ((horn21SimplexMap σ).toOrderHom.monotone (Fin.zero_le _)) (Ne.symm hα0)
          have hle_i : (horn21SimplexMap σ).toOrderHom (α.toOrderHom 0) ≤
              (horn21SimplexMap σ).toOrderHom (α.toOrderHom i) :=
            (horn21SimplexMap σ).toOrderHom.monotone (α.toOrderHom.monotone (Fin.zero_le i))
          rcases horn21SimplexMap_avoids σ with hAvoid0 | hAvoid2
          · have h0 : ((horn21SimplexMap σ).toOrderHom 0).val ≠ 0 := fun h ↦ hAvoid0 0 (Fin.ext h)
            have ha : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom 0)).val ≠ 0 :=
              fun h ↦ hAvoid0 (α.toOrderHom 0) (Fin.ext h)
            have hi : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom i)).val ≠ 0 :=
              fun h ↦ hAvoid0 (α.toOrderHom i) (Fin.ext h)
            have h0lt : ((horn21SimplexMap σ).toOrderHom 0).val < 3 :=
              ((horn21SimplexMap σ).toOrderHom 0).isLt
            have halt : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom 0)).val < 3 :=
              ((horn21SimplexMap σ).toOrderHom (α.toOrderHom 0)).isLt
            have hilt : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom i)).val < 3 :=
              ((horn21SimplexMap σ).toOrderHom (α.toOrderHom i)).isLt
            exact Fin.ext (by omega)
          · have h0 : ((horn21SimplexMap σ).toOrderHom 0).val ≠ 2 := fun h ↦ hAvoid2 0 (Fin.ext h)
            have ha : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom 0)).val ≠ 2 :=
              fun h ↦ hAvoid2 (α.toOrderHom 0) (Fin.ext h)
            have hi : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom i)).val ≠ 2 :=
              fun h ↦ hAvoid2 (α.toOrderHom i) (Fin.ext h)
            have h0lt : ((horn21SimplexMap σ).toOrderHom 0).val < 3 :=
              ((horn21SimplexMap σ).toOrderHom 0).isLt
            have halt : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom 0)).val < 3 :=
              ((horn21SimplexMap σ).toOrderHom (α.toOrderHom 0)).isLt
            have hilt : ((horn21SimplexMap σ).toOrderHom (α.toOrderHom i)).val < 3 :=
              ((horn21SimplexMap σ).toOrderHom (α.toOrderHom i)).isLt
            exact Fin.ext (by omega)
        have hfun : (fun i ↦ decide ((horn21SimplexMap τ).toOrderHom i ≠
            (horn21SimplexMap τ).toOrderHom 0)) = fun _ ↦ false :=
          funext fun i ↦ by simp [hConst i]
        rw [hfun, toThresh_const_false]
      exact hLHS.trans hRHS.symm
  · have hg0 : g 0 = false := by simp [g]
    have hAllEq : ∀ j, (horn21SimplexMap σ).toOrderHom j = (horn21SimplexMap σ).toOrderHom 0 := by
      intro j
      by_contra hne
      exact hσ ⟨hg0, j, by simp [g, hne]⟩
    have h0 : toThresh σ.dim g = 0 := dite_eq_right hσ
    rw [h0]
    have hLHS : toThresh τ.dim (fun i ↦ evalThresh σ.dim 0 (α.toOrderHom i)) = 0 := by
      have : (fun i : Fin (τ.dim + 1) ↦ evalThresh σ.dim 0 (α.toOrderHom i)) = fun _ ↦ false :=
        funext fun _ ↦ by simp [evalThresh]
      rw [this, toThresh_const_false]
    have hRHS : toThresh τ.dim
        (fun i ↦ decide ((horn21SimplexMap τ).toOrderHom i ≠ (horn21SimplexMap τ).toOrderHom 0)) =
        0 := by
      have hfun : (fun i ↦ decide ((horn21SimplexMap τ).toOrderHom i ≠
          (horn21SimplexMap τ).toOrderHom 0)) = fun _ ↦ false :=
        funext fun i ↦ by rw [hτ_eq i, hτ_eq 0, hAllEq (α.toOrderHom i), hAllEq (α.toOrderHom 0)]; simp
      rw [hfun, toThresh_const_false]
    rw [hLHS, hRHS]

/-- Cone over `diagram s1Simplicial Λ[2, 1]` with apex `1 : FinCat`, representing the horn
`(e, e) : Λ[2, 1] ⟶ S¹`. -/
private def horn21ConeFunctor :
    Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (horn21 : SSet.{0}))ᵒᵖ ⥤ FinCat where
  obj x :=
    match x with
    | .left _ => finOne
    | .right σ => ⟨σ.unop.dim + 1⟩
  map {x y} f := by
    cases x with
    | left _ =>
      cases y with
      | left _ => exact id
      | right σ => exact fun _ ↦ horn21LoopElem σ.unop
    | right σx =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right σy => exact s1Map ((CategoryOfSimplices.toComma (horn21 : SSet.{0})).map f.down.unop).left
  map_id x := by
    cases x with
    | left _ => rfl
    | right σ =>
      change s1Map ((CategoryOfSimplices.toComma (horn21 : SSet.{0})).map (𝟙 σ.unop)).left = id
      rw [CategoryTheory.Functor.map_id]
      exact s1Map_id σ.unop.dim
  map_comp {x y z} f g := by
    cases x with
    | left _ =>
      cases y with
      | left _ =>
        cases z with
        | left _ => rfl
        | right _ => rfl
      | right σy =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right σz =>
          funext _
          exact (horn21LoopElem_natural g.down.unop).symm
    | right σx =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right σy =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right σz =>
          change s1Map ((CategoryOfSimplices.toComma (horn21 : SSet.{0})).map
              (g.down.unop ≫ f.down.unop)).left =
            s1Map ((CategoryOfSimplices.toComma (horn21 : SSet.{0})).map g.down.unop).left ∘
            s1Map ((CategoryOfSimplices.toComma (horn21 : SSet.{0})).map f.down.unop).left
          rw [CategoryTheory.Functor.map_comp]
          exact s1Map_comp _ _

private theorem lift_vertex_of_trivialKan {X Y : SSet.{0}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, f.app (op ⦋0⦌) x = y := by
  have hLift : HasLiftingProperty (SSet.boundary.{0} 0).ι f :=
    (trivialKanFibrations_iff f).1 hf 0
  have hEmpty : IsEmpty ((SSet.boundary.{0} 0 : SSet.{0}) _⦋0⦌) := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x.val ∈ (⊥ : (Δ[0] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      rw [← SSet.boundary_zero]
      exact x.property
    exact hx
  let botMap : (SSet.boundary.{0} 0 : SSet.{0}) ⟶ X :=
    { app := fun ⟨⟨k⟩⟩ ↦ TypeCat.ofHom fun x ↦
        False.elim (hEmpty.false ((SSet.boundary.{0} 0 : SSet.{0}).map
          (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op x))
      naturality := fun _ _ _ ↦ by
        ext x
        exact False.elim (hEmpty.false ((SSet.boundary.{0} 0 : SSet.{0}).map
          (SimplexCategory.const ⦋0⦌ _ 0).op x)) }
  have hSq : CommSq botMap (SSet.boundary.{0} 0).ι f (SSet.yonedaEquiv.symm y) :=
    ⟨by
      apply NatTrans.ext; funext ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro x
      exact False.elim (hEmpty.false ((SSet.boundary.{0} 0 : SSet.{0}).map
        (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op x))⟩
  obtain ⟨⟨l, _, hl⟩⟩ := hLift.sq_hasLift hSq
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]

private theorem nerveMap_comp {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

private theorem toThresh_one_eq_one {g : Fin 2 → Bool} (h0 : g 0 = false) (h1 : g 1 = true) :
    toThresh 1 g = 1 := by
  have hmono : Monotone g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hev := evalThresh_toThresh hmono h0 ⟨1, h1⟩ 1
  rw [h1] at hev
  generalize hk : toThresh 1 g = k at hev
  fin_cases k
  · simp [evalThresh] at hev
  · rfl

private theorem toThresh_delta_zero :
    toThresh 1 (fun j ↦ decide ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j ≠
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0)) = 1 :=
  toThresh_one_eq_one (by decide) (by decide)

private theorem toThresh_delta_two :
    toThresh 1 (fun j ↦ decide ((SimplexCategory.δ (2 : Fin 3)).toOrderHom j ≠
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom 0)) = 1 :=
  toThresh_one_eq_one (by decide) (by decide)

private theorem s1Map_δ0_and_δ2_ne_one (x : Fin 3) :
    ¬ (s1Map (SimplexCategory.δ (0 : Fin 3)) x = 1 ∧
      s1Map (SimplexCategory.δ (2 : Fin 3)) x = 1) := by
  rintro ⟨h0, h2⟩
  rcases x with ⟨x, hx⟩
  match x, hx with
  | 0, _ =>
    have hf : (fun j : Fin 2 ↦ evalThresh 2 ⟨0, by decide⟩ ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j)) =
        fun _ ↦ false := funext fun _ ↦ rfl
    have heq : s1Map (SimplexCategory.δ (0 : Fin 3)) ⟨0, by decide⟩ = 0 :=
      (congrArg (toThresh 1) hf).trans (toThresh_const_false 1)
    rw [heq] at h0
    exact absurd h0 (by decide)
  | 1, _ =>
    have ht : (fun j : Fin 2 ↦ evalThresh 2 ⟨1, by decide⟩ ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j)) =
        fun _ ↦ true := funext fun j ↦ by fin_cases j <;> rfl
    have heq : s1Map (SimplexCategory.δ (0 : Fin 3)) ⟨1, by decide⟩ = 0 :=
      (congrArg (toThresh 1) ht).trans (toThresh_const_true 1)
    rw [heq] at h0
    exact absurd h0 (by decide)
  | 2, _ =>
    have hf : (fun j : Fin 2 ↦ evalThresh 2 ⟨2, by decide⟩ ((SimplexCategory.δ (2 : Fin 3)).toOrderHom j)) =
        fun _ ↦ false := funext fun j ↦ by fin_cases j <;> rfl
    have heq : s1Map (SimplexCategory.δ (2 : Fin 3)) ⟨2, by decide⟩ = 0 :=
      (congrArg (toThresh 1) hf).trans (toThresh_const_false 1)
    rw [heq] at h2
    exact absurd h2 (by decide)

-- Negative control 2 for Clause 2: the simplicial circle `S¹` in `nerve FinCat` has final `U₀`,
-- yet is NOT a groupoid object (its inner horn `(e, e) : Λ[2, 1] ⟶ S¹` admits no filler in `S¹_2`),
-- and therefore is NOT a group object.
set_option backward.isDefEq.respectTransparency false in
example :
    IsFinal (nerve FinCat) (SSet.yonedaEquiv (s1Simplicial.degree 0)) ∧
    ¬ IsGroupoidObject s1Simplicial ∧
    ¬ IsGroupObject s1Simplicial ∧
    (simplicialObjectVertexEquiv (nerve FinCat)).symm s1Simplicial ∉
      (groupObjects (nerve FinCat)).obj (op ⦋0⦌) := by
  have hNotGpd : ¬ IsGroupoidObject s1Simplicial := by
    intro hGpd
    have hTriv : trivialKanFibrations
        (SimplicialObjectRestriction.restrict s1Simplicial horn21.ι) :=
      (isGroupoidObject_iff_horn_trivialKan s1Simplicial).1 hGpd 0 1
    let pH := SimplicialObjectRestriction.diagram s1Simplicial (horn21 : SSet.{0})
    let pD := SimplicialObjectRestriction.diagram s1Simplicial (Δ[2] : SSet.{0})
    let eH : simplicialJoin (Δ[0] : SSet.{0})
        (SimplicialObjectRestriction.index.obj (horn21 : SSet.{0})) ≅
        nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (horn21 : SSet.{0}))ᵒᵖ) :=
      simplicialJoinBifunctor.mapIso
        ((stdSimplex.isoNerve.{0} 0).prod (nerveOpIso (CategoryOfSimplices (horn21 : SSet.{0}))).symm) ≪≫
        (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).symm
    let eD : simplicialJoin (Δ[0] : SSet.{0})
        (SimplicialObjectRestriction.index.obj (Δ[2] : SSet.{0})) ≅
        nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) :=
      simplicialJoinBifunctor.mapIso
        ((stdSimplex.isoNerve.{0} 0).prod (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).symm) ≪≫
        (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).symm
    let hornCone : simplicialJoin (Δ[0] : SSet.{0})
        (SimplicialObjectRestriction.index.obj (horn21 : SSet.{0})) ⟶ nerve FinCat :=
      eH.hom ≫ nerveMap horn21ConeFunctor
    have hHornCone_inr : simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ hornCone = pH := by
      dsimp only [hornCone, eH, pH, SimplicialObjectRestriction.diagram,
        SimplicialObjectRestriction.projection, s1Simplicial]
      rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
      change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((stdSimplex.isoNerve.{0} 0).hom ×ₘ
            (nerveOpIso (CategoryOfSimplices (horn21 : SSet.{0}))).inv)) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv) ≫
          nerveMap horn21ConeFunctor = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
        Category.assoc (nerveOpIso _).inv,
        ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
        LeanFormalizations.Quasicategories.nerveJoinIso_inr, nerveMap_comp]
      have hNatInv : SSet.opFunctor.map
            (nerveMap (SimplicialObjectRestriction.ordinalProjection (horn21 : SSet.{0}))) ≫
          (nerveOpIso (AsSmall.{0} SimplexCategory)).inv =
          (nerveOpIso (CategoryOfSimplices (horn21 : SSet.{0}))).inv ≫
          nerveMap (SimplicialObjectRestriction.ordinalProjection (horn21 : SSet.{0})).op := by
        rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
      rw [← Category.assoc _ (nerveOpIso _).inv, hNatInv, Category.assoc, nerveMap_comp]
      congr 1
    let v : (simplicialOvercategory pH) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv pH).symm ⟨hornCone, hHornCone_inr⟩
    obtain ⟨w, hw⟩ := lift_vertex_of_trivialKan hTriv v
    let W : simplicialJoin (Δ[0] : SSet.{0})
        (SimplicialObjectRestriction.index.obj (Δ[2] : SSet.{0})) ⟶ nerve FinCat :=
      (simplicialOvercategoryVertexEquiv pD w).val
    have hW_restrict : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{0}) ×ₘ SimplicialObjectRestriction.index.map horn21.ι) ≫ W =
        hornCone := by
      have hEq := congrArg (fun c ↦ (simplicialOvercategoryVertexEquiv pH c).val) hw
      dsimp only [v] at hEq
      rw [Equiv.apply_symm_apply] at hEq
      have hRestr : (simplicialOvercategoryVertexEquiv pH
          ((SimplicialObjectRestriction.restrict s1Simplicial horn21.ι).app (op ⦋0⦌) w)).val =
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{0}) ×ₘ SimplicialObjectRestriction.index.map horn21.ι) ≫ W := by
        have hY : SSet.yonedaEquiv.symm
            ((SimplicialObjectRestriction.restrict s1Simplicial horn21.ι).app (op ⦋0⦌) w) =
            SSet.yonedaEquiv.symm w ≫
              SimplicialObjectRestriction.restrict s1Simplicial horn21.ι := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [simplicialOvercategoryVertexEquiv_apply_val, hY]
        dsimp only [W]
        rw [simplicialOvercategoryVertexEquiv_apply_val]
        exact simplicialOvercategoryHomEquiv_restrict
          (SimplicialObjectRestriction.index.map horn21.ι)
          (SimplicialObjectRestriction.diagram_natural s1Simplicial horn21.ι)
          (SSet.yonedaEquiv.symm w)
      exact hRestr.symm.trans hEq
    let Ψ : nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) ⟶
        nerve FinCat :=
      eD.inv ≫ W
    let jIncl : Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (horn21 : SSet.{0}))ᵒᵖ ⥤
        Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ :=
      Join.mapPair (𝟭 (ULift.{0} (Fin 1))) (CategoryOfSimplices.map horn21.ι).op
    have hInclSq : eH.hom ≫ nerveMap jIncl =
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{0}) ×ₘ SimplicialObjectRestriction.index.map horn21.ι) ≫ eD.hom := by
      have hNatNerve : SimplicialObjectRestriction.index.map horn21.ι ≫
          (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv =
          (nerveOpIso (CategoryOfSimplices (horn21 : SSet.{0}))).inv ≫
          nerveMap (CategoryOfSimplices.map horn21.ι).op := by
        change SSet.opFunctor.map (nerveMap (CategoryOfSimplices.map horn21.ι)) ≫ _ = _
        rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
      dsimp only [eH, eD]
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc]
      have hJoinNat : simplicialJoinBifunctor.map
          (𝟙 (nerve (ULift.{0} (Fin 1))) ×ₘ nerveMap (CategoryOfSimplices.map horn21.ι).op) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv =
          (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv ≫ nerveMap jIncl := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
        have hNat := LeanFormalizations.Quasicategories.nerveJoinIso_naturality
          (𝟭 (ULift.{0} (Fin 1))) (CategoryOfSimplices.map horn21.ι).op
        change _ = (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫
          nerveMap (Join.mapPair (𝟭 (ULift.{0} (Fin 1))) (CategoryOfSimplices.map horn21.ι).op) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso _ _).hom
        rw [hNat, Iso.inv_hom_id_assoc]
        change simplicialJoinBifunctor.map _ = simplicialJoinBifunctor.map _
        congr 1
      rw [← hJoinNat, ← Category.assoc, ← Category.assoc]
      congr 1
      simp only [CategoryTheory.Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1
      exact Prod.ext (by simp) (by simpa using hNatNerve.symm)
    have hΨ_horn : nerveMap jIncl ≫ Ψ = nerveMap horn21ConeFunctor := by
      apply (cancel_epi eH.hom).1
      dsimp only [Ψ]
      rw [← Category.assoc, hInclSq, Category.assoc, Iso.hom_inv_id_assoc, hW_restrict]
    have hΨ_inr : nerveMap (Join.inclRight (ULift.{0} (Fin 1))
        (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) ≫ Ψ =
        nerveMap ((SimplicialObjectRestriction.ordinalProjection (Δ[2] : SSet.{0})).op ⋙ s1Functor) := by
      have hInr : simplicialJoinInr (Δ[0] : SSet.{0})
          (SimplicialObjectRestriction.index.obj (Δ[2] : SSet.{0})) ≫ eD.hom =
          (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv ≫
          nerveMap (Join.inclRight (ULift.{0} (Fin 1))
            (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ) := by
        dsimp only [eD]; rw [Iso.trans_hom, ← Category.assoc]
        change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            ((stdSimplex.isoNerve.{0} 0).hom ×ₘ
              (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv)) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso.{0, 0} _ _).inv = _
        rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
          LeanFormalizations.Quasicategories.nerveJoinIso_inr]
      apply (cancel_epi (nerveOpIso (CategoryOfSimplices (Δ[2] : SSet.{0}))).inv).1
      rw [← Category.assoc, ← hInr, Category.assoc]
      dsimp only [Ψ]
      rw [Iso.hom_inv_id_assoc, (simplicialOvercategoryVertexEquiv pD w).property]
      dsimp only [pD, SimplicialObjectRestriction.diagram, SimplicialObjectRestriction.projection,
        s1Simplicial]
      rw [← nerveMap_comp, ← Category.assoc _ (nerveOpIso _).inv, ← Category.assoc _ (nerveMap _)]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
    -- Restrict `Ψ` to the two 2-simplices `(apex, id_Δ², δ₂)` and `(apex, id_Δ², δ₀)`.
    let topSimp : CategoryOfSimplices (Δ[2] : SSet.{0}) := CategoryOfSimplices.mk (𝟙 (Δ[2] : SSet.{0}))
    let faceSimp (i : Fin 3) : CategoryOfSimplices (Δ[2] : SSet.{0}) :=
      CategoryOfSimplices.mk (SSet.stdSimplex.δ i)
    let faceToTop (i : Fin 3) : faceSimp i ⟶ topSimp :=
      CategoryOfSimplices.homMk (SSet.stdSimplex.δ i) (Category.comp_id _)
    let tri (i : Fin 3) :
        (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)) _⦋2⦌ :=
      ComposableArrows.mk₂
        (X₀ := Join.left (ULift.up (0 : Fin 1)))
        (X₁ := Join.right (op topSimp))
        (X₂ := Join.right (op (faceSimp i)))
        (Join.edge (ULift.up (0 : Fin 1)) (op topSimp))
        ((Join.inclRight _ _).map (faceToTop i).op)
    have hFaceMem (i : Fin 3) (hi : i ≠ 1) :
        Subcomplex.range (SSet.stdSimplex.δ i : (Δ[1] : SSet.{0}) ⟶ Δ[2]) ≤ horn21 := by
      rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
      dsimp only [horn21]
      rw [SSet.horn_eq_iSup]
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]
      intro a
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact Fin.succAbove_ne i ((SSet.stdSimplex.objEquiv x).toOrderHom a)
    let faceHorn (i : Fin 3) (hi : i ≠ 1) : CategoryOfSimplices (horn21 : SSet.{0}) :=
      CategoryOfSimplices.mk (horn21.lift (SSet.stdSimplex.δ i) (hFaceMem i hi))
    have hFaceIncl (i : Fin 3) (hi : i ≠ 1) :
        (CategoryOfSimplices.map horn21.ι).obj (faceHorn i hi) = faceSimp i :=
      congrArg CategoryOfSimplices.mk (Subcomplex.lift_ι _ (hFaceMem i hi))
    have hEdge02 (i : Fin 3) (hi : i ≠ 1) :
        (nerve FinCat).map (SimplexCategory.δ (1 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri i)) =
          (nerveMap horn21ConeFunctor).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (op (faceHorn i hi)))) := by
      have hPre : (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
          (SimplexCategory.δ (1 : Fin 3)).op (tri i) =
          (nerveMap jIncl).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (Join.edge (ULift.up (0 : Fin 1)) (op (faceHorn i hi)))) := by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun {a b} f ↦ ?_)
        · fin_cases k
          · rfl
          · exact congrArg (fun x ↦ Join.right (Opposite.op x)) (hFaceIncl i hi).symm
        · fin_cases a <;> fin_cases b
          · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
          · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
            subst hf
            exact Subsingleton.elim (α := Join.left _ ⟶ Join.right _) _ _
          · exact absurd (leOfHom f) (by decide)
          · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
      have hNat := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (1 : Fin 3)).op) (tri i)
      change Ψ.app (op ⦋1⦌) ((nerve _).map (SimplexCategory.δ (1 : Fin 3)).op (tri i)) =
        (nerve FinCat).map (SimplexCategory.δ (1 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri i)) at hNat
      rw [← hNat, hPre]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hΨ_horn (op ⦋1⦌)) _
    have hEdge12 (i : Fin 3) :
        (nerve FinCat).map (SimplexCategory.δ (0 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri i)) =
          (nerveMap ((SimplicialObjectRestriction.ordinalProjection (Δ[2] : SSet.{0})).op ⋙
            s1Functor)).app (op ⦋1⦌) (ComposableArrows.mk₁ (faceToTop i).op) := by
      have hPre : (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
          (SimplexCategory.δ (0 : Fin 3)).op (tri i) =
          (nerveMap (Join.inclRight _ _)).app (op ⦋1⦌) (ComposableArrows.mk₁ (faceToTop i).op) := by
        refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl) (fun {a b} f ↦ ?_)
        fin_cases a <;> fin_cases b
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
        · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf; rfl
        · exact absurd (leOfHom f) (by decide)
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
      have hNat := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (0 : Fin 3)).op) (tri i)
      change Ψ.app (op ⦋1⦌) ((nerve _).map (SimplexCategory.δ (0 : Fin 3)).op (tri i)) =
        (nerve FinCat).map (SimplexCategory.δ (0 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri i)) at hNat
      rw [← hNat, hPre]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hΨ_inr (op ⦋1⦌)) _
    have hSame01 :
        (nerve FinCat).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 0)) =
        (nerve FinCat).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 2)) := by
      have hPre : (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
          (SimplexCategory.δ (2 : Fin 3)).op (tri 0) =
          (nerve (Join (ULift.{0} (Fin 1)) (CategoryOfSimplices (Δ[2] : SSet.{0}))ᵒᵖ)).map
          (SimplexCategory.δ (2 : Fin 3)).op (tri 2) := by
        refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl) (fun {a b} f ↦ ?_)
        fin_cases a <;> fin_cases b
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
        · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
          subst hf
          exact Subsingleton.elim (α := Join.left _ ⟶ Join.right _) _ _
        · exact absurd (leOfHom f) (by decide)
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
      have hNat0 := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (2 : Fin 3)).op) (tri 0)
      have hNat2 := ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (2 : Fin 3)).op) (tri 2)
      change Ψ.app (op ⦋1⦌) ((nerve _).map (SimplexCategory.δ (2 : Fin 3)).op (tri 0)) =
        (nerve FinCat).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 0)) at hNat0
      change Ψ.app (op ⦋1⦌) ((nerve _).map (SimplexCategory.δ (2 : Fin 3)).op (tri 2)) =
        (nerve FinCat).map (SimplexCategory.δ (2 : Fin 3)).op (Ψ.app (op ⦋2⦌) (tri 2)) at hNat2
      rw [← hNat0, ← hNat2, hPre]
    have hObj0 (i : Fin 3) (hi : i ≠ 1) : (Ψ.app (op ⦋2⦌) (tri i)).obj 0 = finOne :=
      congrArg (fun a : ComposableArrows FinCat 1 ↦ a.obj 0) (hEdge02 i hi)
    have hObj1 (i : Fin 3) : (Ψ.app (op ⦋2⦌) (tri i)).obj 1 = ⟨3⟩ :=
      congrArg (fun a : ComposableArrows FinCat 1 ↦ a.obj 0) (hEdge12 i)
    have hObj2 (i : Fin 3) : (Ψ.app (op ⦋2⦌) (tri i)).obj 2 = ⟨2⟩ :=
      congrArg (fun a : ComposableArrows FinCat 1 ↦ a.obj 1) (hEdge12 i)
    have hExtract (a b : ComposableArrows FinCat 1) (hab : a = b)
        {X Y : FinCat} (ha0 : a.obj 0 = X) (ha1 : a.obj 1 = Y)
        (hb0 : b.obj 0 = X) (hb1 : b.obj 1 = Y) :
        eqToHom ha0.symm ≫ a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom ha1 =
        eqToHom hb0.symm ≫ b.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hb1 := by
      subst hab; rfl
    let xOf (i : Fin 3) (hi : i ≠ 1) : Fin 3 :=
      (eqToHom (hObj0 i hi).symm ≫
        (Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        eqToHom (hObj1 i) : finOne ⟶ ⟨3⟩) 0
    have hx02 : xOf 0 (by decide) = xOf 2 (by decide) := by
      dsimp only [xOf]
      exact congrFun
        (hExtract _ _ hSame01 (hObj0 0 (by decide)) (hObj1 0) (hObj0 2 (by decide)) (hObj1 2)) 0
    have hFaceEval (i : Fin 3) (hi : i ≠ 1) :
        s1Map (SimplexCategory.δ i) (xOf i hi) = horn21LoopElem (faceHorn i hi) := by
      have hComp : (Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
          (Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
          (Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
        rw [← (Ψ.app (op ⦋2⦌) (tri i)).map_comp]; rfl
      have h02 : eqToHom (hObj0 i hi).symm ≫
          (Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫
          eqToHom (hObj2 i) =
          (fun _ ↦ horn21LoopElem (faceHorn i hi) : finOne ⟶ FinCat.mk 2) := by
        have hRaw := hExtract _ _ (hEdge02 i hi) (hObj0 i hi) (hObj2 i) rfl rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hRaw
        exact hRaw
      have h12 : eqToHom (hObj1 i).symm ≫
          (Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
          eqToHom (hObj2 i) = (s1Map (SimplexCategory.δ i) : FinCat.mk 3 ⟶ FinCat.mk 2) := by
        have hRaw := hExtract _ _ (hEdge12 i) (hObj1 i) (hObj2 i) rfl rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hRaw
        exact hRaw
      have hEq : (eqToHom (hObj0 i hi).symm ≫
          (Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
          eqToHom (hObj1 i)) ≫ (s1Map (SimplexCategory.δ i) : FinCat.mk 3 ⟶ FinCat.mk 2) =
          (fun _ ↦ horn21LoopElem (faceHorn i hi) : finOne ⟶ FinCat.mk 2) := by
        rw [← h12, ← h02]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc ((Ψ.app (op ⦋2⦌) (tri i)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1))),
          hComp]
      exact congrFun hEq 0
    have hLoop (i : Fin 3) (hi : i ≠ 1) : horn21LoopElem (faceHorn i hi) = 1 := by
      have hMap : horn21SimplexMap (faceHorn i hi) = SimplexCategory.δ i := by
        dsimp only [horn21SimplexMap, faceHorn]
        rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι]
        change 𝟙 ⦋1⦌ ≫ SimplexCategory.δ i = SimplexCategory.δ i
        exact Category.id_comp _
      change toThresh 1
          (fun j ↦ decide ((horn21SimplexMap (faceHorn i hi)).toOrderHom j ≠
            (horn21SimplexMap (faceHorn i hi)).toOrderHom 0)) = 1
      rw [hMap]
      rcases i with ⟨i, hi'⟩
      match i, hi' with
      | 0, _ => exact toThresh_delta_zero
      | 1, _ => exact absurd rfl hi
      | 2, _ => exact toThresh_delta_two
    have hx_d0 : s1Map (SimplexCategory.δ (0 : Fin 3)) (xOf 0 (by decide)) = 1 :=
      (hFaceEval 0 (by decide)).trans (hLoop 0 (by decide))
    have hx_d2 : s1Map (SimplexCategory.δ (2 : Fin 3)) (xOf 0 (by decide)) = 1 := by
      rw [hx02]
      exact (hFaceEval 2 (by decide)).trans (hLoop 2 (by decide))
    exact s1Map_δ0_and_δ2_ne_one (xOf 0 (by decide)) ⟨hx_d0, hx_d2⟩
  have hNotGrp : ¬ IsGroupObject s1Simplicial := fun h ↦ hNotGpd h.1
  exact ⟨s1Simplicial_degree_zero_final, hNotGpd, hNotGrp,
    fun h ↦ hNotGrp ((mem_groupObjects_symm_iff _).1 h)⟩

/-! ### Part 3: Eilenberg–MacLane objects (`EM_n(X)`) in `spaces.{0}` -/

/-- `pointedB2` as a vertex of `pointedObjects spaces.{0}`. -/
private def pointedB2Vertex : (pointedObjects spaces.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨pointedB2, (mem_pointedObjects_arrowVertexOfEdge_iff _).2 isFinal_pt⟩

/-- The discrete two-point space equipped with its `false` basepoint, as an object of
`Fun(Δ¹, spaces.{0})`. -/
private def pointedBool : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌ :=
  arrowVertexOfEdge (spacesEdge inlBool)

/-- `pointedBool` as a vertex of `pointedObjects spaces.{0}`. -/
private def pointedBoolVertex : (pointedObjects spaces.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨pointedBool, (mem_pointedObjects_arrowVertexOfEdge_iff _).2 isFinal_pt⟩

/-- Positive witnesses for Clause 3 in the `∞`-topos `spaces.{0}`:
1. `B(ℤ/2)` is a non-final degree-`1` Eilenberg–MacLane object in `EM_1(spaces.{0})`, and admits a
   `0`-truncation with final codomain.
2. The zero pointed object `1 ⟶ 1` (`pointedZeroVertex isFinal_pt`) is an Eilenberg–MacLane object
   of every degree `n : ℕ`. -/
example (n : ℕ) :
    IsPointedEilenbergMacLaneObject 1 pointedB2Vertex ∧
    pointedB2Vertex ∈ (eilenbergMacLaneObjectsInPointed spaces.{0} 1).obj (op ⦋0⦌) ∧
    ¬ IsFinal spaces.{0} ((pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedB2Vertex) ∧
    (∃ (t : spaces.{0} _⦋0⦌) (τ : Edge ((pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedB2Vertex) t),
      IsLocalizationMorphism (truncatedObjectProperty ((1 : ℕ) - 1 : ℤ) spaces.{0})
        (SSet.yonedaEquiv.symm τ.edge) ∧ IsFinal spaces.{0} t) ∧
    IsPointedEilenbergMacLaneObject n (pointedZeroVertex isFinal_pt) := by
  have := spacesTopos.connectivityAmbient.quasicategory
  have hEM1 : IsPointedEilenbergMacLaneObject 1 pointedB2Vertex :=
    (isPointedEilenbergMacLaneObject_iff_val pointedB2Vertex).2 isEilenbergMacLaneObject_pointedB2
  have hTruncFinal :=
    ((isPointedEilenbergMacLaneObject_iff_exists_truncation_isFinal spacesTopos
      pointedB2Vertex).1 hEM1).2
  refine ⟨hEM1, (mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff pointedB2Vertex).2 hEM1, ?_,
    hTruncFinal, isPointedEilenbergMacLaneObject_pointedZeroVertex isFinal_pt n⟩
  rw [pointedObjectsTarget_app_zero]
  change ¬ IsFinal spaces.{0} ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) (arrowVertexOfEdge _))
  rw [arrowVertexOfEdge_endpoint_one]
  exact not_isFinal_xB2

/-- Negative control 1 for Clause 3 (non-truncated pointed object): `pointedB2Vertex` is `0`-connective
and pointed, yet not `0`-truncated, hence NOT an Eilenberg–MacLane object of degree `0`. -/
example :
    IsNConnectiveObject ((0 : WithTop ℕ) : WithBot (WithTop ℕ))
      ((pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedB2Vertex) ∧
    ¬ IsTruncatedObject (0 : ℤ)
      ((pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedB2Vertex) ∧
    ¬ IsPointedEilenbergMacLaneObject 0 pointedB2Vertex ∧
    pointedB2Vertex ∉ (eilenbergMacLaneObjectsInPointed spaces.{0} 0).obj (op ⦋0⦌) := by
  have hTarget : (pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedB2Vertex = xB2 :=
    arrowVertexOfEdge_endpoint_one (spacesEdge basepoint)
  have hConn0 : IsNConnectiveObject ((0 : WithTop ℕ) : WithBot (WithTop ℕ)) xB2 :=
    (isConnectedObject_iff.1 isConnectedObject_xB2).mono
      (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.zero_le 1)))
  refine ⟨hTarget ▸ hConn0, hTarget ▸ not_isTruncatedObject_zero_xB2,
    fun h ↦ not_isTruncatedObject_zero_xB2 (hTarget ▸ h.1),
    fun h ↦ not_isTruncatedObject_zero_xB2
      (hTarget ▸ ((mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff _).1 h).1)⟩

/-- Negative control 2 for Clause 3 (truncated-only pointed object): the pointed discrete 2-point
space `pointedBoolVertex` is `1`-truncated and pointed, yet not `1`-connective, hence NOT an
Eilenberg–MacLane object of degree `1`. -/
example :
    IsTruncatedObject (1 : ℤ)
      ((pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedBoolVertex) ∧
    ¬ IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ))
      ((pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedBoolVertex) ∧
    ¬ IsPointedEilenbergMacLaneObject 1 pointedBoolVertex ∧
    pointedBoolVertex ∉ (eilenbergMacLaneObjectsInPointed spaces.{0} 1).obj (op ⦋0⦌) := by
  have hTarget : (pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedBoolVertex = xBool :=
    arrowVertexOfEdge_endpoint_one (spacesEdge inlBool)
  have hTrunc1 : IsTruncatedObject (1 : ℤ) xBool :=
    (isTruncatedObject_ofKan_discreteKan Bool).mono (by omega)
  have hNotConn1 : ¬ IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) xBool :=
    fun h ↦ not_isConnectedObject_xBool (isConnectedObject_iff.2 h)
  refine ⟨hTarget ▸ hTrunc1, hTarget ▸ hNotConn1,
    fun h ↦ hNotConn1 (hTarget ▸ h.2),
    fun h ↦ hNotConn1 (hTarget ▸ ((mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff _).1 h).2)⟩

/-- Negative control 3 for Clause 3 (non-pointed morphism with `1`-truncated, `1`-connective
target): `id : B(ℤ/2) ⟶ B(ℤ/2)` has `1`-truncated and `1`-connective target, yet non-final source,
so it is neither a pointed object nor an Eilenberg–MacLane object of degree `1`. -/
example :
    IsTruncatedObject (1 : ℤ)
      ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) (arrowVertexOfEdge (Edge.id xB2))) ∧
    IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ))
      ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) (arrowVertexOfEdge (Edge.id xB2))) ∧
    ¬ IsPointedObject (arrowVertexOfEdge (Edge.id xB2)) ∧
    ¬ IsEilenbergMacLaneObject 1 (arrowVertexOfEdge (Edge.id xB2)) := by
  have hEM := (isEilenbergMacLaneObject_arrowVertexOfEdge_iff (spacesEdge basepoint)).1
    isEilenbergMacLaneObject_pointedB2
  refine ⟨by rw [arrowVertexOfEdge_endpoint_one]; exact hEM.2.1,
    by rw [arrowVertexOfEdge_endpoint_one]; exact hEM.2.2,
    fun h ↦ not_isFinal_xB2 ((isPointedObject_arrowVertexOfEdge_iff _).1 h),
    fun h ↦ not_isFinal_xB2 ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).1 h).1⟩

end

end HigherToposTheory.Examples.PointedGroupEMDefinition
