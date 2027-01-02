module

public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.Filtered

import HigherToposTheory.Chapter5.FilteredContractible
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Cofinal approximation of `Idem` by linearly ordered sets

HTT Proposition 4.4.5.17 and Remark 4.4.5.18 (April 9, 2017, printed pp. 308–309,
[PDF pp. 326–327](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=326)).

* **Unique nondegenerate-preserving map.** For any linearly ordered set `A : Type u`, the nerve
  `N(A)` admits a unique map `linearOrderToIdemMap A : N(A) ⟶ Idem` carrying nondegenerate
  simplices to nondegenerate simplices (`existsUnique_nonDegenerate_to_idem`). It is induced by the
  functor `linearOrderToIdem A : A ⥤ WalkingIdempotent.{u}` sending identities to `1` and strict
  inequalities `a < b` to `e`.
* **HTT Proposition 4.4.5.17.** Following the source, we introduce the poset `A' = A × Bool`
  (`LinearOrderIdemCommaPoset A`) ordered by `(α, i) < (α', j) ↔ j = true ∧ α < α'`, and prove
  that `N(A')` is isomorphic to the comma fiber product `N(A) ×_{Idem} Idem_{X/}`
  (`isIso_linearOrderIdemCommaComparison`). When `A` is nonempty and has no largest element, every
  finite subset of `A'` has an upper bound `(b, true)`, so `N(A')` is filtered by HTT Example
  5.3.1.8 (`isFiltered_nerve_linearOrderIdemCommaPoset`) and hence weakly contractible by
  `IsFiltered.isWeaklyContractible`. Quillen's Theorem A (HTT Theorem 4.1.3.1) then gives
  `isCofinal_linearOrderToIdemMap : IsCofinal (linearOrderToIdemMap A)`.
  Note that nonemptiness of `A` is necessary (and implicitly used in the source's filtered union
  `A = ⋃_{α ∈ A} A_{<α}`): for `A = PEmpty`, `N(PEmpty) = ∅ ⟶ Idem` is not cofinal (witnessed
  alongside the finite-maximum negative control `Fin 1` in `Examples/IdemCofinalApproximation.lean`).
* **HTT Remark 4.4.5.18.** Specializing to `A = ULift.{u} ℕ` gives
  `isCofinal_natToIdemMap : IsCofinal (natToIdemMap.{u})`. For any quasicategory `C` and any
  idempotent `F : Idem ⟶ C`, the sequential diagram `natToIdemMap ≫ F : N(ULift ℕ) ⟶ C` sends every
  vertex to `F(X)` and every strict edge `m < n` to `F(e)`, and by HTT Proposition 4.1.1.8
  restriction along `natToIdemMap` induces a categorical equivalence of undercategories
  `C_{F/} ⟶ C_{(natToIdemMap ≫ F)/}` that preserves and reflects both strong initial (`IsInitial`)
  and Book initial (`SimplicialMap.IsHInitial`) colimit cocones.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

/-! ### The unique nondegenerate-preserving map `N(A) ⟶ Idem` -/

/-- For a linearly ordered set `A`, the functor `A ⥤ WalkingIdempotent` sending identities to `1`
and every strict inequality `a < b` to `e`. -/
def linearOrderToIdem (A : Type u) [LinearOrder A] : A ⥤ WalkingIdempotent.{u} where
  obj _ := SingleObj.star _
  map {a b} _ := if a = b then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩
  map_id a := by simp; rfl
  map_comp {a b c} f g := by
    have hab : a ≤ b := leOfHom f
    have hbc : b ≤ c := leOfHom g
    change (if a = c then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) =
      (if b = c then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) *
        (if a = b then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩)
    by_cases h1 : a = b <;> by_cases h2 : b = c
    · subst h1 h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · have h3 : a ≠ c := fun hac ↦ h1 (le_antisymm hab (hac ▸ hbc))
      simp [h1, h2, h3]
      rfl

/-- The canonical map `p : N(A) ⟶ Idem` carrying every nondegenerate simplex of `N(A)` to the
unique nondegenerate simplex of `Idem` of the same dimension (HTT Proposition 4.4.5.17). -/
def linearOrderToIdemMap (A : Type u) [LinearOrder A] : nerve A ⟶ (Idem : SSet.{u}) where
  app d := ↾fun X ↦ ((linearOrderToIdem A).mapComposableArrows d.unop.len).obj X
  naturality _ _ _ := rfl

private theorem nerve_linearOrder_mem_nonDegenerate_iff {A : Type u} [LinearOrder A] {n : ℕ}
    (s : (nerve A) _⦋n⦌) :
    s ∈ (nerve A).nonDegenerate n ↔ StrictMono s.obj := by
  exact PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s

/-- `linearOrderToIdemMap A` carries every nondegenerate simplex of `N(A)` to the unique
nondegenerate simplex `idemChainE n` of `Idem`. -/
theorem linearOrderToIdemMap_app_nonDegenerate {A : Type u} [LinearOrder A] {n : ℕ}
    {s : (nerve A) _⦋n⦌} (hs : s ∈ (nerve A).nonDegenerate n) :
    (linearOrderToIdemMap A).app (op ⦋n⦌) s = idemChainE n := by
  have hmono : StrictMono s.obj := (nerve_linearOrder_mem_nonDegenerate_iff s).1 hs
  refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro k l f
  apply heq_of_eq
  change (if s.obj k = s.obj l then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) =
    if k = l then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩
  simp only [hmono.injective.eq_iff]

/-- `linearOrderToIdemMap A` sends nondegenerate simplices to nondegenerate simplices. -/
theorem linearOrderToIdemMap_nonDegenerate {A : Type u} [LinearOrder A] {n : ℕ}
    {s : (nerve A) _⦋n⦌} (hs : s ∈ (nerve A).nonDegenerate n) :
    (linearOrderToIdemMap A).app (op ⦋n⦌) s ∈ (Idem : SSet.{u}).nonDegenerate n := by
  rw [idem_mem_nonDegenerate_iff]
  exact linearOrderToIdemMap_app_nonDegenerate hs

/-- **Uniqueness clause of HTT Proposition 4.4.5.17.** There is a unique map `p : N(A) ⟶ Idem`
carrying nondegenerate simplices to nondegenerate simplices, namely `linearOrderToIdemMap A`. -/
theorem existsUnique_nonDegenerate_to_idem (A : Type u) [LinearOrder A] :
    ∃! p : nerve A ⟶ (Idem : SSet.{u}),
      ∀ (n : ℕ) (s : (nerve A) _⦋n⦌),
        s ∈ (nerve A).nonDegenerate n → p.app (op ⦋n⦌) s ∈ (Idem : SSet.{u}).nonDegenerate n := by
  refine ⟨linearOrderToIdemMap A, fun _ _ hs ↦ linearOrderToIdemMap_nonDegenerate hs, ?_⟩
  intro p hp
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  ext y
  obtain ⟨m, f, hf, ⟨z, hz⟩, rfl⟩ := (nerve A).exists_nonDegenerate y
  change p.app (op ⦋n⦌) ((nerve A).map f.op z) =
    (linearOrderToIdemMap A).app (op ⦋n⦌) ((nerve A).map f.op z)
  rw [NatTrans.naturality_apply p f.op z,
    NatTrans.naturality_apply (linearOrderToIdemMap A) f.op z]
  congr 1
  exact (existsUnique_idem_nonDegenerate m).unique (hp m z hz)
    (linearOrderToIdemMap_nonDegenerate hz)

/-! ### The comma poset `A'` of the proof of HTT Proposition 4.4.5.17 -/

/-- The poset `A' = A × {0, 1}` of the proof of HTT Proposition 4.4.5.17, ordered by
`(α, i) < (α', j) ↔ j = true ∧ α < α'`. -/
@[ext]
structure LinearOrderIdemCommaPoset (A : Type u) where
  fst : A
  snd : Bool

namespace LinearOrderIdemCommaPoset

instance instPartialOrder {A : Type u} [LinearOrder A] :
    PartialOrder (LinearOrderIdemCommaPoset A) where
  le a b := a = b ∨ (b.snd = true ∧ a.fst < b.fst)
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨hb, hab⟩
    · exact hbc
    · rcases hbc with rfl | ⟨hc, hbc⟩
      · exact Or.inr ⟨hb, hab⟩
      · exact Or.inr ⟨hc, hab.trans hbc⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨-, hab⟩
    · rfl
    · rcases hba with rfl | ⟨-, hba⟩
      · rfl
      · exact (lt_asymm hab hba).elim

theorem le_iff {A : Type u} [LinearOrder A] (a b : LinearOrderIdemCommaPoset A) :
    a ≤ b ↔ a = b ∨ (b.snd = true ∧ a.fst < b.fst) :=
  Iff.rfl

/-- The order-preserving projection `A' ⥤ A`. -/
def fstFunctor (A : Type u) [LinearOrder A] : LinearOrderIdemCommaPoset A ⥤ A where
  obj x := x.fst
  map {a b} f := homOfLE (by
    rcases leOfHom f with rfl | ⟨-, hlt⟩
    · exact le_rfl
    · exact le_of_lt hlt)
  map_id _ := rfl
  map_comp _ _ := rfl

end LinearOrderIdemCommaPoset

/-- When `A` is nonempty and has no largest element, `N(A')` is filtered (every finite subset of
`A'` admits an upper bound `(b, true)`), by HTT Example 5.3.1.8. -/
theorem isFiltered_nerve_linearOrderIdemCommaPoset (A : Type u) [LinearOrder A] [Nonempty A]
    [NoMaxOrder A] :
    IsFiltered (nerve (LinearOrderIdemCommaPoset A)) := by
  rw [IsFiltered, isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro S hS
  have hfin : S.Finite := Set.finite_coe_iff.1 ((hasCardinalLT_aleph0_iff (↥S)).1 hS)
  by_cases hne : S.Nonempty
  · let T : Finset A := hfin.toFinset.image LinearOrderIdemCommaPoset.fst
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.fst, Finset.mem_image.2 ⟨x, hfin.mem_toFinset.2 hx, rfl⟩⟩
    obtain ⟨b, hb⟩ := exists_gt (T.max' hTne)
    refine ⟨⟨b, true⟩, fun x hx ↦ Or.inr ⟨rfl, lt_of_le_of_lt ?_ hb⟩⟩
    exact Finset.le_max' T x.fst (Finset.mem_image.2 ⟨x, hfin.mem_toFinset.2 hx, rfl⟩)
  · obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨⟨a, true⟩, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

/-! ### Identification `N(A') ≅ N(A) ×_{Idem} Idem_{X/}` -/

/-- The functor `PUnit ⋆ A' ⥤ WalkingIdempotent` sending the cone point and arrows `(⊥ → (α, 0))`
to `1`, arrows `(⊥ → (α, 1))` to `e`, and arrows inside `A'` to `linearOrderToIdem ∘ fst`. -/
private def joinPointCommaToIdem (A : Type u) [LinearOrder A] :
    Join PUnit.{u + 1} (LinearOrderIdemCommaPoset A) ⥤ WalkingIdempotent.{u} where
  obj _ := SingleObj.star _
  map {x y} f :=
    match x, y, f with
    | .left _, .left _, _ => (1 : ULift.{u} WalkingIdempotentEnd)
    | .left _, .right b, _ =>
      if b.snd then ⟨.idempotent⟩ else (1 : ULift.{u} WalkingIdempotentEnd)
    | .right a, .right b, _ =>
      if a.fst = b.fst then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩
    | .right _, .left _, f => (f : PEmpty).elim
  map_id x := by
    cases x with
    | left _ => rfl
    | right a => simp; rfl
  map_comp {x y z} f g := by
    cases x with
    | left _ =>
      cases y with
      | left _ =>
        cases z with
        | left _ => rfl
        | right c =>
          change (if c.snd then _ else _) = (if c.snd then _ else _) * 1
          simp
      | right b =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right c =>
          have hle : b ≤ c := leOfHom g.down
          change (if c.snd then (⟨.idempotent⟩ : ULift.{u} WalkingIdempotentEnd) else 1) =
            (if b.fst = c.fst then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) *
              (if b.snd then ⟨.idempotent⟩ else 1)
          rcases hle with rfl | ⟨hc, hlt⟩
          · cases b.snd <;> simp
          · have hne : b.fst ≠ c.fst := ne_of_lt hlt
            cases b.snd
            · simp [hc, hne]
            · simp [hc, hne]; rfl
    | right a =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right b =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right c =>
          have hab : a.fst ≤ b.fst := by
            rcases leOfHom f.down with rfl | ⟨-, h⟩
            · exact le_rfl
            · exact le_of_lt h
          have hbc : b.fst ≤ c.fst := by
            rcases leOfHom g.down with rfl | ⟨-, h⟩
            · exact le_rfl
            · exact le_of_lt h
          change (if a.fst = c.fst then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) =
            (if b.fst = c.fst then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩) *
              (if a.fst = b.fst then (1 : ULift.{u} WalkingIdempotentEnd) else ⟨.idempotent⟩)
          by_cases h1 : a.fst = b.fst <;> by_cases h2 : b.fst = c.fst
          · rw [h1, h2]; simp
          · rw [h1]; simp [h2]
          · rw [← h2]; simp [h1]
          · have h3 : a.fst ≠ c.fst := fun h ↦ h1 (le_antisymm hab (h ▸ hbc))
            simp [h1, h2, h3]
            rfl

private def joinPointCommaToIdemMap (A : Type u) [LinearOrder A] :
    nerve (Join PUnit.{u + 1} (LinearOrderIdemCommaPoset A)) ⟶ (Idem : SSet.{u}) where
  app d := ↾fun X ↦ ((joinPointCommaToIdem A).mapComposableArrows d.unop.len).obj X
  naturality _ _ _ := rfl

private def stdZeroToNervePUnit : (Δ[0] : SSet.{u}) ⟶ nerve PUnit.{u + 1} :=
  SSet.const (nerveVertex PUnit.unit)

private def nervePUnitToStdZero : nerve PUnit.{u + 1} ⟶ (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀.from _

private def stdZeroIsoNervePUnit : (Δ[0] : SSet.{u}) ≅ nerve PUnit.{u + 1} where
  hom := stdZeroToNervePUnit
  inv := nervePUnitToStdZero
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    ext X

/-- The map `Δ⁰ ⋆ N(A') ⟶ Idem` induced by `joinPointCommaToIdem`. -/
private noncomputable def joinCommaToIdem (A : Type u) [LinearOrder A] :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (LinearOrderIdemCommaPoset A)) ⟶ (Idem : SSet.{u}) :=
  simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ 𝟙 _) ≫
    (nerveJoinIso PUnit.{u + 1} (LinearOrderIdemCommaPoset A)).inv ≫
    joinPointCommaToIdemMap A

private theorem joinCommaToIdem_inl (A : Type u) [LinearOrder A] :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (LinearOrderIdemCommaPoset A)) ≫
      joinCommaToIdem A = SSet.const idemVertex.{u} := by
  have hinl : simplicialJoinInl (nerve PUnit.{u + 1}) (nerve (LinearOrderIdemCommaPoset A)) ≫
      (nerveJoinIso PUnit.{u + 1} (LinearOrderIdemCommaPoset A)).inv =
      nerveMap (Join.inclLeft PUnit.{u + 1} (LinearOrderIdemCommaPoset A)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl PUnit.{u + 1} (LinearOrderIdemCommaPoset A)
  unfold joinCommaToIdem
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), hinl]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  ext _
  refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro _ _ _
  rfl

private theorem joinCommaToIdem_inr (A : Type u) [LinearOrder A] :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (LinearOrderIdemCommaPoset A)) ≫
      joinCommaToIdem A =
      nerveMap (LinearOrderIdemCommaPoset.fstFunctor A) ≫ linearOrderToIdemMap A := by
  have hinr : simplicialJoinInr (nerve PUnit.{u + 1}) (nerve (LinearOrderIdemCommaPoset A)) ≫
      (nerveJoinIso PUnit.{u + 1} (LinearOrderIdemCommaPoset A)).inv =
      nerveMap (Join.inclRight PUnit.{u + 1} (LinearOrderIdemCommaPoset A)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr PUnit.{u + 1} (LinearOrderIdemCommaPoset A)
  unfold joinCommaToIdem
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    ← Category.assoc (simplicialJoinInr _ _), hinr]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  ext σ
  refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro _ _ _
  rfl

/-- The second leg `N(A') ⟶ Idem_{X/}` of the comma comparison. -/
noncomputable def linearOrderIdemCommaSnd (A : Type u) [LinearOrder A] :
    nerve (LinearOrderIdemCommaPoset A) ⟶
      simplicialUndercategory (SSet.const idemVertex.{u} : Δ[0] ⟶ Idem) :=
  (simplicialUndercategoryHomEquiv (SSet.const idemVertex.{u} : Δ[0] ⟶ Idem)
    (nerve (LinearOrderIdemCommaPoset A))).symm ⟨joinCommaToIdem A, joinCommaToIdem_inl A⟩

theorem linearOrderIdemCommaSnd_projection (A : Type u) [LinearOrder A] :
    linearOrderIdemCommaSnd A ≫ simplicialUndercategoryProjection _ =
      nerveMap (LinearOrderIdemCommaPoset.fstFunctor A) ≫ linearOrderToIdemMap A := by
  rw [simplicialUndercategoryProjection_homEquiv, linearOrderIdemCommaSnd, Equiv.apply_symm_apply]
  exact joinCommaToIdem_inr A

/-- The canonical comparison `N(A') ⟶ N(A) ×_{Idem} Idem_{X/}` of HTT Proposition 4.4.5.17. -/
noncomputable def linearOrderIdemCommaComparison (A : Type u) [LinearOrder A] :
    nerve (LinearOrderIdemCommaPoset A) ⟶
      pullback (linearOrderToIdemMap A)
        (simplicialUndercategoryProjection (SSet.const idemVertex.{u} : Δ[0] ⟶ Idem)) :=
  pullback.lift (nerveMap (LinearOrderIdemCommaPoset.fstFunctor A)) (linearOrderIdemCommaSnd A)
    (linearOrderIdemCommaSnd_projection A).symm

@[reassoc (attr := simp)]
theorem linearOrderIdemCommaComparison_fst (A : Type u) [LinearOrder A] :
    linearOrderIdemCommaComparison A ≫ pullback.fst _ _ =
      nerveMap (LinearOrderIdemCommaPoset.fstFunctor A) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem linearOrderIdemCommaComparison_snd (A : Type u) [LinearOrder A] :
    linearOrderIdemCommaComparison A ≫ pullback.snd _ _ = linearOrderIdemCommaSnd A :=
  pullback.lift_snd _ _ _

private def liftedJoinChain {A : Type u} [LinearOrder A] {n : ℕ}
    (σ : ComposableArrows (LinearOrderIdemCommaPoset A) n) :
    ComposableArrows (Join PUnit.{u + 1} (LinearOrderIdemCommaPoset A)) (n + 1) where
  obj := Fin.cases (.left PUnit.unit) (fun k ↦ .right (σ.obj k))
  map {a b} hab := by
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact 𝟙 _
      | succ j => exact PUnit.unit
    | succ i =>
      induction b using Fin.cases with
      | zero => exact (Fin.succ_ne_zero i (Fin.le_zero_iff.1 (leOfHom hab))).elim
      | succ j => exact ULift.up (σ.map (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom hab))))
  map_id a := by
    induction a using Fin.cases with
    | zero => rfl
    | succ i =>
      change ULift.up (σ.map (𝟙 i)) = ULift.up (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
  map_comp {a b c} f g := by
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero =>
        induction c using Fin.cases with
        | zero => rfl
        | succ k => rfl
      | succ j =>
        induction c using Fin.cases with
        | zero => exact (Fin.succ_ne_zero j (Fin.le_zero_iff.1 (leOfHom g))).elim
        | succ k => rfl
    | succ i =>
      induction b using Fin.cases with
      | zero => exact (Fin.succ_ne_zero i (Fin.le_zero_iff.1 (leOfHom f))).elim
      | succ j =>
        induction c using Fin.cases with
        | zero => exact (Fin.succ_ne_zero j (Fin.le_zero_iff.1 (leOfHom g))).elim
        | succ k =>
          change ULift.up (σ.map (homOfLE _)) =
            ULift.up (σ.map (homOfLE _) ≫ σ.map (homOfLE _))
          rw [← CategoryTheory.Functor.map_comp]
          rfl

private theorem joinPointChainEquiv_joinComma {A : Type u} [LinearOrder A] (n : ℕ)
    (x : (Δ[n] : SSet.{u}) ⟶ nerve (LinearOrderIdemCommaPoset A)) :
    (nerveUndercategoryHomEquiv (C := WalkingIdempotent.{u}) (SingleObj.star _) n
      (x ≫ linearOrderIdemCommaSnd A)).val =
      ((joinPointCommaToIdem A).mapComposableArrows (n + 1)).obj
        (liftedJoinChain (SSet.yonedaEquiv x)) := by
  let σ : ComposableArrows (LinearOrderIdemCommaPoset A) n := SSet.yonedaEquiv x
  let G : (nerve (Join PUnit.{u + 1} (LinearOrderIdemCommaPoset A))) _⦋n + 1⦌ := liftedJoinChain σ
  have hinl : simplicialJoinInl (nerve PUnit.{u + 1}) (nerve (LinearOrderIdemCommaPoset A)) ≫
      (nerveJoinIso PUnit.{u + 1} (LinearOrderIdemCommaPoset A)).inv =
      nerveMap (Join.inclLeft PUnit.{u + 1} (LinearOrderIdemCommaPoset A)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl PUnit.{u + 1} (LinearOrderIdemCommaPoset A)
  have hinr : simplicialJoinInr (nerve PUnit.{u + 1}) (nerve (LinearOrderIdemCommaPoset A)) ≫
      (nerveJoinIso PUnit.{u + 1} (LinearOrderIdemCommaPoset A)).inv =
      nerveMap (Join.inclRight PUnit.{u + 1} (LinearOrderIdemCommaPoset A)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr PUnit.{u + 1} (LinearOrderIdemCommaPoset A)
  have huniq :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ x) ≫
        simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.{u}.hom ×ₘ 𝟙 _) ≫
        (nerveJoinIso PUnit.{u + 1} (LinearOrderIdemCommaPoset A)).inv =
      (joinPointStdIso.{u} n).hom ≫ SSet.yonedaEquiv.symm G := by
    have hmix : LeanFormalizations.Quasicategories.UniqueMixedSimplices
        (stdZeroIsoNervePUnit.{u}.hom ≫ nerveMap (Join.inclLeft PUnit.{u + 1} _))
        (x ≫ nerveMap (Join.inclRight PUnit.{u + 1} _)) := by
      intro p q a b
      simpa only [Category.assoc] using
        LeanFormalizations.Quasicategories.uniqueMixedSimplices_nerveJoin
          PUnit.{u + 1} (LinearOrderIdemCommaPoset A)
          (a ≫ stdZeroIsoNervePUnit.{u}.hom) (b ≫ x)
    refine hmix.existsUnique.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · change simplicialJoinInl _ _ ≫ _ = _
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
        ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hinl]
    · change simplicialJoinInr _ _ ≫ _ = _
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc _ (simplicialJoinBifunctor.map _), simplicialJoinInr_naturality,
        Category.id_comp, hinr]
    · change simplicialJoinInl _ _ ≫ _ = _
      rw [← Category.assoc, joinPointStdIso_inl]
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
        (fun a b _ ↦ by fin_cases a; fin_cases b; rfl)
    · change simplicialJoinInr _ _ ≫ _ = _
      rw [← Category.assoc, joinPointStdIso_inr]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      refine CategoryTheory.Functor.ext (fun k ↦ rfl) (fun a b _ ↦ ?_)
      apply ULift.ext
      exact Subsingleton.elim _ _
  have hchain :
      (nerveUndercategoryHomEquiv (C := WalkingIdempotent.{u}) (SingleObj.star _) n
        (x ≫ linearOrderIdemCommaSnd A)).val =
      joinPointChainEquiv n
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ x) ≫ joinCommaToIdem A) := by
    change joinPointChainEquiv n _ = _
    rw [simplicialUndercategoryHomEquiv_naturality, linearOrderIdemCommaSnd,
      Equiv.apply_symm_apply]
  rw [hchain, joinPointChainEquiv_apply]
  unfold joinCommaToIdem
  have hfac :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ x) ≫
        simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.{u}.hom ×ₘ 𝟙 _) ≫
        (nerveJoinIso PUnit.{u + 1} (LinearOrderIdemCommaPoset A)).inv ≫
        joinPointCommaToIdemMap A =
      (joinPointStdIso.{u} n).hom ≫ SSet.yonedaEquiv.symm G ≫ joinPointCommaToIdemMap A := by
    rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ x)),
      ← Category.assoc _ (nerveJoinIso _ _).inv,
      Category.assoc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ x)), huniq,
      Category.assoc]
  rw [hfac, Iso.inv_hom_id_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private def boolOfIdemEnd (e : WalkingIdempotentEnd) : Bool :=
  match e with
  | .identity => false
  | .idempotent => true

private theorem boolOfIdemEnd_idempotent_mul (e : WalkingIdempotentEnd) :
    boolOfIdemEnd (.idempotent * e) = true := by
  cases e <;> rfl

private theorem idemEnd_of_boolOfIdemEnd (e : WalkingIdempotentEnd) :
    (if boolOfIdemEnd e then WalkingIdempotentEnd.idempotent else .identity) = e := by
  cases e <;> rfl

/-- **HTT Proposition 4.4.5.17 (comma identification).** The fiber product `N(A) ×_{Idem} Idem_{X/}`
is isomorphic to `N(A')`. -/
instance isIso_linearOrderIdemCommaComparison (A : Type u) [LinearOrder A] :
    IsIso (linearOrderIdemCommaComparison A) := by
  apply isIso_of_bijective_comp
  intro n
  let E := nerveUndercategoryHomEquiv (C := WalkingIdempotent.{u}) (SingleObj.star _) n
  have hmap (x : (Δ[n] : SSet.{u}) ⟶ nerve (LinearOrderIdemCommaPoset A)) (k : Fin (n + 1)) :
      ((E (x ≫ linearOrderIdemCommaSnd A)).val.map
        (homOfLE (Fin.zero_le k.succ)) : ULift.{u} WalkingIdempotentEnd) =
      if ((SSet.yonedaEquiv x).obj k).snd then ⟨.idempotent⟩ else ⟨.identity⟩ := by
    rw [joinPointChainEquiv_joinComma n x]
    rfl
  constructor
  · intro x y hxy
    have hfst : x ≫ nerveMap (LinearOrderIdemCommaPoset.fstFunctor A) =
        y ≫ nerveMap (LinearOrderIdemCommaPoset.fstFunctor A) := by
      have h := congrArg (· ≫ pullback.fst _ _) hxy
      simpa only [Category.assoc, linearOrderIdemCommaComparison_fst] using h
    have hsnd : x ≫ linearOrderIdemCommaSnd A = y ≫ linearOrderIdemCommaSnd A := by
      have h := congrArg (· ≫ pullback.snd _ _) hxy
      simpa only [Category.assoc, linearOrderIdemCommaComparison_snd] using h
    apply SSet.yonedaEquiv.injective
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply LinearOrderIdemCommaPoset.ext
    · have h1 := congrArg SSet.yonedaEquiv hfst
      exact CategoryTheory.Functor.congr_obj h1 k
    · have h2 : (if ((SSet.yonedaEquiv x).obj k).snd then (⟨.idempotent⟩ : ULift.{u} WalkingIdempotentEnd) else ⟨.identity⟩) =
          (if ((SSet.yonedaEquiv y).obj k).snd then ⟨.idempotent⟩ else ⟨.identity⟩) := by
        rw [← hmap x k, ← hmap y k, hsnd]
      cases hx : ((SSet.yonedaEquiv x).obj k).snd <;> cases hy : ((SSet.yonedaEquiv y).obj k).snd
      · rfl
      · simp [hx, hy] at h2
      · simp [hx, hy] at h2
      · rfl
  · intro z
    let a := z ≫ pullback.fst _ _
    let b := z ≫ pullback.snd _ _
    have w : a ≫ linearOrderToIdemMap A = b ≫ simplicialUndercategoryProjection _ := by
      simp only [a, b, Category.assoc, pullback.condition]
    let α : ComposableArrows A n := SSet.yonedaEquiv a
    let F : ComposableArrows WalkingIdempotent.{u} (n + 1) := (E b).val
    have hδ : F.δ₀ = ((linearOrderToIdem A).mapComposableArrows n).obj α := by
      have h1 := nerveUndercategoryHomEquiv_projection (SingleObj.star _) n b
      rw [← h1, ← w]
      rfl
    let isIdem : Fin (n + 1) → Bool := fun k ↦
      boolOfIdemEnd (F.map (homOfLE (Fin.zero_le k.succ)) : ULift.{u} WalkingIdempotentEnd).down
    let σ : (nerve (LinearOrderIdemCommaPoset A)) _⦋n⦌ :=
      { obj := fun k ↦ ⟨α.obj k, isIdem k⟩
        map := fun {i j} hij ↦ homOfLE (by
          have hij' : i ≤ j := leOfHom hij
          have hα : α.obj i ≤ α.obj j := leOfHom (α.map hij)
          have hstep : (F.map (homOfLE (Fin.succ_le_succ_iff.2 hij')) : ULift.{u} WalkingIdempotentEnd) =
              if α.obj i = α.obj j then ⟨.identity⟩ else ⟨.idempotent⟩ := by
            have h := CategoryTheory.Functor.congr_hom hδ (homOfLE hij')
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
            exact h
          have hfac : homOfLE (Fin.zero_le j.succ) =
              homOfLE (Fin.zero_le i.succ) ≫ homOfLE (Fin.succ_le_succ_iff.2 hij') :=
            Subsingleton.elim _ _
          have hcomp : (F.map (homOfLE (Fin.zero_le j.succ)) : ULift.{u} WalkingIdempotentEnd).down =
              (F.map (homOfLE (Fin.succ_le_succ_iff.2 hij')) : ULift.{u} WalkingIdempotentEnd).down *
                (F.map (homOfLE (Fin.zero_le i.succ)) : ULift.{u} WalkingIdempotentEnd).down := by
            rw [hfac, F.map_comp]; rfl
          by_cases heq : α.obj i = α.obj j
          · left
            apply LinearOrderIdemCommaPoset.ext heq
            have h1 : (F.map (homOfLE (Fin.succ_le_succ_iff.2 hij')) : ULift.{u} WalkingIdempotentEnd).down = 1 := by
              rw [hstep, ite_eq_left heq]; rfl
            rw [h1, one_mul] at hcomp
            dsimp [isIdem]
            rw [hcomp]
          · right
            refine ⟨?_, lt_of_le_of_ne hα heq⟩
            have h1 : (F.map (homOfLE (Fin.succ_le_succ_iff.2 hij')) : ULift.{u} WalkingIdempotentEnd).down = .idempotent := by
              rw [hstep, ite_eq_right heq]
            rw [h1] at hcomp
            dsimp [isIdem]
            rw [hcomp]
            exact boolOfIdemEnd_idempotent_mul _)
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    refine ⟨SSet.yonedaEquiv.symm σ, ?_⟩
    apply pullback.hom_ext
    · simp only [Category.assoc, linearOrderIdemCommaComparison_fst]
      apply SSet.yonedaEquiv.injective
      change ((LinearOrderIdemCommaPoset.fstFunctor A).mapComposableArrows n).obj σ = α
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    · simp only [Category.assoc, linearOrderIdemCommaComparison_snd]
      apply E.injective
      apply Subtype.ext
      refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
      intro i j f
      apply heq_of_eq
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          have hf : f = 𝟙 0 := Subsingleton.elim _ _
          subst hf
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          rfl
        | succ k =>
          have hf : f = homOfLE (Fin.zero_le k.succ) := Subsingleton.elim _ _
          subst hf
          rw [hmap (SSet.yonedaEquiv.symm σ) k, Equiv.apply_symm_apply]
          change (if isIdem k then (⟨.idempotent⟩ : ULift.{u} WalkingIdempotentEnd) else ⟨.identity⟩) =
            (F.map (homOfLE (Fin.zero_le k.succ)) : ULift.{u} WalkingIdempotentEnd)
          dsimp [isIdem]
          apply ULift.ext
          rw [apply_ite ULift.down]
          exact idemEnd_of_boolOfIdemEnd _
      | succ p =>
        induction j using Fin.cases with
        | zero =>
          exact (Fin.succ_ne_zero p (Fin.le_zero_iff.1 (leOfHom f))).elim
        | succ q =>
          have hpq : p ≤ q := Fin.succ_le_succ_iff.1 (leOfHom f)
          have hf : f = homOfLE (Fin.succ_le_succ_iff.2 hpq) := Subsingleton.elim _ _
          subst hf
          have h1 := CategoryTheory.Functor.congr_hom hδ (homOfLE hpq)
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h1
          have h2 : ((E (SSet.yonedaEquiv.symm σ ≫ linearOrderIdemCommaSnd A)).val).δ₀ =
              ((linearOrderToIdem A).mapComposableArrows n).obj α := by
            rw [← nerveUndercategoryHomEquiv_projection, Category.assoc,
              linearOrderIdemCommaSnd_projection]
            rfl
          have h3 := CategoryTheory.Functor.congr_hom h2 (homOfLE hpq)
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h3
          exact h3.trans h1.symm

/-- **HTT Proposition 4.4.5.17.** Let `A` be a nonempty linearly ordered set with no largest
element, and let `p : N(A) ⟶ Idem` be the unique map carrying nondegenerate simplices to
nondegenerate simplices (`linearOrderToIdemMap A`). Then `p` is cofinal. -/
theorem isCofinal_linearOrderToIdemMap (A : Type u) [LinearOrder A] [Nonempty A] [NoMaxOrder A] :
    IsCofinal (linearOrderToIdemMap A) := by
  rw [isCofinal_iff_isWeaklyContractible_pullback]
  intro d
  obtain ⟨c, rfl⟩ := nerveVertex_surjective d
  obtain rfl : c = SingleObj.star _ := Subsingleton.elim _ _
  exact (isWeaklyContractible_iff_of_iso (asIso (linearOrderIdemCommaComparison A))).1
    (isFiltered_nerve_linearOrderIdemCommaPoset A).isWeaklyContractible

/-! ### HTT Remark 4.4.5.18: approximating `Idem` by `ℕ` -/

/-- The canonical map `N(ULift ℕ) ⟶ Idem` of HTT Remark 4.4.5.18. -/
abbrev natToIdemMap : nerve (ULift.{u} ℕ) ⟶ (Idem : SSet.{u}) :=
  linearOrderToIdemMap (ULift.{u} ℕ)

/-- **HTT Remark 4.4.5.18 (cofinality of `N(ℕ) ⟶ Idem`).** Specializing Proposition 4.4.5.17 to
the linearly ordered set `ℤ≥0` (`ULift ℕ`) shows that `natToIdemMap` is cofinal. -/
theorem isCofinal_natToIdemMap : IsCofinal natToIdemMap.{u} := by
  let : NoMaxOrder (ULift.{u} ℕ) := ⟨fun a ↦ ⟨ULift.up (a.down + 1), Nat.lt_succ_self a.down⟩⟩
  exact isCofinal_linearOrderToIdemMap (ULift.{u} ℕ)

/-- For any idempotent `F : Idem ⟶ C`, the sequential diagram `natToIdemMap ≫ F : N(ULift ℕ) ⟶ C`
sends every vertex `n` to `F(X)`. -/
theorem natToIdemMap_comp_app_zero {C : SSet.{u}} (F : (Idem : SSet.{u}) ⟶ C) (n : ULift.{u} ℕ) :
    (natToIdemMap.{u} ≫ F).app (op ⦋0⦌) (nerveVertex n) = F.app (op ⦋0⦌) (idemChainE 0) :=
  congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- For any idempotent `F : Idem ⟶ C`, the sequential diagram `natToIdemMap ≫ F : N(ULift ℕ) ⟶ C`
sends every strict edge `m < n` (in particular `n → n + 1`) to `F(e)`. -/
theorem natToIdemMap_comp_app_edge {C : SSet.{u}} (F : (Idem : SSet.{u}) ⟶ C)
    {m n : ULift.{u} ℕ} (hmn : m < n) :
    (natToIdemMap.{u} ≫ F).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (le_of_lt hmn))) =
      F.app (op ⦋1⦌) (idemChainE 1) := by
  let s : (nerve (ULift.{u} ℕ)) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (le_of_lt hmn))
  have hs : s ∈ (nerve (ULift.{u} ℕ)).nonDegenerate 1 := by
    rw [nerve_linearOrder_mem_nonDegenerate_iff]
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (lt_irrefl _ hab).elim
    · exact hmn
    · exact absurd hab (by decide)
    · exact (lt_irrefl _ hab).elim
  exact congrArg (F.app (op ⦋1⦌)) (linearOrderToIdemMap_app_nonDegenerate hs)

/-- **HTT Remark 4.4.5.18 (undercategory equivalence).** For any quasicategory `C` and any
idempotent `F : Idem ⟶ C`, restriction along `natToIdemMap` induces a categorical equivalence
`C_{F/} ⟶ C_{(natToIdemMap ≫ F)/}` between cocones under `F` and cocones under the sequential
diagram `X →^e X →^e X →^e ⋯`. -/
theorem isCategoricalEquivalence_simplicialUndercategoryRestrict_natToIdemMap
    {C : SSet.{u}} [C.Quasicategory] (F : (Idem : SSet.{u}) ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := natToIdemMap.{u} ≫ F) F natToIdemMap.{u} (𝟙 C)
        (by simp)) :=
  isCofinal_natToIdemMap.isCategoricalEquivalence_simplicialUndercategoryRestrict F

/-- **HTT Remark 4.4.5.18 (colimits in the strong initial sense).** A cocone under an idempotent
`F : Idem ⟶ C` in a quasicategory `C` is strongly initial (a colimit of `F`) if and only if its
restriction to `N(ULift ℕ)` is strongly initial (a colimit of `X →^e X →^e X →^e ⋯`). -/
theorem isInitial_simplicialUndercategoryRestrict_natToIdemMap_iff
    {C : SSet.{u}} [C.Quasicategory] (F : (Idem : SSet.{u}) ⟶ C)
    (c : (simplicialUndercategory F) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory F) c ↔
      LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory (natToIdemMap.{u} ≫ F))
        ((simplicialUndercategoryChange (r := natToIdemMap.{u} ≫ F) F natToIdemMap.{u} (𝟙 C)
          (by simp)).app _ c) :=
  isCofinal_natToIdemMap.isInitial_simplicialUndercategoryRestrict_iff F c

/-- **HTT Remark 4.4.5.18 (colimits in the Book initial sense of Definition 1.2.12.1).** A cocone
under an idempotent `F : Idem ⟶ C` in a quasicategory `C` is initial in `C_{F/}` if and only if
its restriction to `N(ULift ℕ)` is initial in `C_{(natToIdemMap ≫ F)/}`. -/
theorem isHInitial_simplicialUndercategoryRestrict_natToIdemMap_iff
    {C : SSet.{u}} [C.Quasicategory] (F : (Idem : SSet.{u}) ⟶ C)
    (c : (simplicialUndercategory F) _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryChange (r := natToIdemMap.{u} ≫ F) F natToIdemMap.{u} (𝟙 C)
          (by simp)).app _ c) :=
  isCofinal_natToIdemMap.isHInitial_simplicialUndercategoryRestrict_iff F c

end HigherToposTheory
