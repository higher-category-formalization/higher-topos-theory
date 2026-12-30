module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter6.SliceTautologicalArrow
public import HigherToposTheory.Chapter7.IndexedArrowPointComma

import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PullbackSquareFibres

/-!
# Moving fixture for `IndexedArrowPointComma` in `spaces`

We exercise `HigherToposTheory.Chapter7.IndexedArrowPointComma` on `Y = spaces.{0}` with:
* base `U` = two-point discrete space (`Fin 2`),
* slice apex `F` = three-point discrete space (`Fin 3`),
* nonterminal domain `A` = four-point discrete space (`Fin 4`),
* nonidentity arrow `aToU : A ⟶ U` (`0 ↦ 0`, `1, 2, 3 ↦ 1`) and `aToF : A ⟶ F`
  (`0 ↦ 0, 1 ↦ 1, 2, 3 ↦ 2`).

We show:
1. Transporting the comma vertex `(A ⟶ U, A ⟶ F)` along the point inclusion `pt0 : P ⟶ U`
   (`0 ↦ 0`, `P = Fin 1`) via a Cartesian edge of `indexedArrowPointCommaBase` yields a pullback
   square whose new domain `A₀` is equivalent to `P` (1 point), hence genuinely changes
   (`¬ Nonempty (HomotopyCategory.mk A₀ ≅ HomotopyCategory.mk A)` and `A₀ ≠ A`), while retaining
   the map to `F` (`homMk topEdge ≫ homMk aToFEdge = homMk a₀ToFEdge`).
2. The strict section and interval-min contraction act nontrivially on the visible nonidentity
   arrow `aToU` while fixing the slice arrow `A ⟶ F`, and the total-source colimit theorem
   returns a colimit cone whose apex is literally `F`.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.IndexedArrowPointComma

public section

noncomputable section

abbrev Y : SSet.{1} := spaces.{0}
abbrev L : Set ((Δ[1] : SSet.{1}) ⟶ Y) := Set.univ

abbrev ptKan : KanCat.{0} := discreteKan (Fin 1)
abbrev twoKan : KanCat.{0} := discreteKan (Fin 2)
abbrev threeKan : KanCat.{0} := discreteKan (Fin 3)
abbrev fourKan : KanCat.{0} := discreteKan (Fin 4)

abbrev P : Y _⦋0⦌ := spaces.ofKan ptKan
abbrev U : Y _⦋0⦌ := spaces.ofKan twoKan
abbrev F : Y _⦋0⦌ := spaces.ofKan threeKan
abbrev A : Y _⦋0⦌ := spaces.ofKan fourKan

def aToUFun : Fin 4 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
def aToFFun : Fin 4 → Fin 3 := fun i ↦ if h : i.val < 3 then ⟨i.val, h⟩ else 2
def pt0Fun : Fin 1 → Fin 2 := fun _ ↦ 0
private def inl0Fun : Fin 1 → Fin 4 := fun _ ↦ 0

private def idPtKan : ptKan ⟶ ptKan := discreteKanFunctor.map (TypeCat.ofHom (id : Fin 1 → Fin 1))
def aToUKan : fourKan ⟶ twoKan := discreteKanFunctor.map (TypeCat.ofHom aToUFun)
def aToFKan : fourKan ⟶ threeKan := discreteKanFunctor.map (TypeCat.ofHom aToFFun)
def pt0Kan : ptKan ⟶ twoKan := discreteKanFunctor.map (TypeCat.ofHom pt0Fun)
private def inl0Kan : ptKan ⟶ fourKan := discreteKanFunctor.map (TypeCat.ofHom inl0Fun)

def aToUEdge : Edge A U := spacesEdgeOfHom aToUKan
def aToFEdge : Edge A F := spacesEdgeOfHom aToFKan
def pt0Edge : Edge P U := spacesEdgeOfHom pt0Kan
private def inl0Edge : Edge P A := spacesEdgeOfHom inl0Kan

def aToU : (Δ[1] : SSet.{1}) ⟶ Y := SSet.yonedaEquiv.symm aToUEdge.edge
def pt0 : (Δ[1] : SSet.{1}) ⟶ Y := SSet.yonedaEquiv.symm pt0Edge.edge

private theorem not_nonempty_iso_of_card_ne {n m : ℕ} (h : n ≠ m) :
    ¬ Nonempty (HomotopyCategory.mk (spaces.ofKan (discreteKan (Fin n))) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan (Fin m)))) := by
  rintro ⟨e⟩
  have eπ := (spacesπ₀.mapIso e).toEquiv
  have eFin : Fin n ≃ Fin m :=
    (π₀DiscreteKanEquiv (Fin n)).symm.trans (eπ.trans (π₀DiscreteKanEquiv (Fin m)))
  exact h (by simpa using Fintype.card_congr eFin)

private theorem A_ne_U : A ≠ U := fun h ↦
  not_nonempty_iso_of_card_ne (n := 4) (m := 2) (by decide) ⟨eqToIso (congrArg HomotopyCategory.mk h)⟩

private theorem A_ne_P : A ≠ P := fun h ↦
  not_nonempty_iso_of_card_ne (n := 4) (m := 1) (by decide) ⟨eqToIso (congrArg HomotopyCategory.mk h)⟩

private theorem A_ne_F : A ≠ F := fun h ↦
  not_nonempty_iso_of_card_ne (n := 4) (m := 3) (by decide) ⟨eqToIso (congrArg HomotopyCategory.mk h)⟩

private theorem not_isIso_aToU : ¬ IsIso (homMk aToUEdge) := fun _ ↦
  not_nonempty_iso_of_card_ne (n := 4) (m := 2) (by decide) ⟨asIso (homMk aToUEdge)⟩

/-- Any map of constant (discrete) simplicial sets is a Kan fibration. -/
private theorem fibration_discreteKanMap {α β : Type 0} (f : α → β) :
    Fibration (discreteKanFunctor.map (TypeCat.ofHom f)).hom := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro X Y g hg
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  refine ⟨fun {d} {c} sq ↦ ?_⟩
  have hi_mem : stdSimplex.obj₀Equiv.symm i ∈ (horn (n + 1) i).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    have hlt : ({i} : Finset (Fin (n + 2))).card < Fintype.card (Fin (n + 2)) := by
      simp [Fintype.card_fin]
    obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨k, by simpa using hk, ?_⟩
    rintro ⟨t, ht⟩
    fin_cases t
    change i = k at ht
    exact hk.2 (by simpa using ht.symm)
  let a₀ : (discreteKanFunctor.obj α).obj _⦋0⦌ := d.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hi_mem⟩
  have hconst_vert (j : Fin (n + 2)) (hj : stdSimplex.obj₀Equiv.symm j ∈ (horn (n + 1) i).obj (op ⦋0⦌)) :
      d.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ = a₀ := by
    by_cases hji : j = i
    · subst hji; rfl
    · cases n with
      | zero =>
        exfalso
        obtain ⟨k, hki, hkj⟩ := (SSet.mem_horn_iff_notMem_range _ i).1 hj
        have hkj' : k ≠ j := fun h ↦ hkj ⟨0, h.symm⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      | succ m =>
        let edgeMap : ⦋1⦌ ⟶ ⦋m + 2⦌ :=
          SimplexCategory.Hom.mk
            { toFun := fun k ↦ if k = 0 then min i j else max i j
              monotone' := fun k l hkl ↦ by
                fin_cases k <;> fin_cases l
                · exact le_rfl
                · exact min_le_max
                · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hkl |>.elim
                · exact le_rfl }
        have hmem : stdSimplex.objEquiv.symm edgeMap ∈ (horn (m + 2) i).obj (op ⦋1⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          have hlt : ({i, j} : Finset (Fin (m + 3))).card < Fintype.card (Fin (m + 3)) := by
            calc ({i, j} : Finset (Fin (m + 3))).card ≤ 2 := Finset.card_le_two
              _ < m + 3 := by omega
              _ = Fintype.card (Fin (m + 3)) := (Fintype.card_fin _).symm
          obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          refine ⟨k, by simp_all, ?_⟩
          rintro ⟨t, ht⟩
          fin_cases t
          · change min i j = k at ht
            rcases min_choice i j with hmin | hmin
            · exact (by simp_all : k ≠ i) (ht.symm.trans hmin)
            · exact (by simp_all : k ≠ j) (ht.symm.trans hmin)
          · change max i j = k at ht
            rcases max_choice i j with hmax | hmax
            · exact (by simp_all : k ≠ i) (ht.symm.trans hmax)
            · exact (by simp_all : k ≠ j) (ht.symm.trans hmax)
        let e : (horn (m + 2) i : SSet.{0}) _⦋1⦌ := ⟨stdSimplex.objEquiv.symm edgeMap, hmem⟩
        have h0 := ConcreteCategory.congr_hom (d.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
        have h1 := ConcreteCategory.congr_hom (d.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
        have hmin_mem : stdSimplex.obj₀Equiv.symm (min i j) ∈ (horn (m + 2) i).obj (op ⦋0⦌) := by
          rw [horn_obj_zero]; trivial
        have hmax_mem : stdSimplex.obj₀Equiv.symm (max i j) ∈ (horn (m + 2) i).obj (op ⦋0⦌) := by
          rw [horn_obj_zero]; trivial
        have heq :
            d.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm (min i j), hmin_mem⟩ =
            d.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm (max i j), hmax_mem⟩ := by
          have hmin : (horn (m + 2) i).toSSet.map (SimplexCategory.δ (1 : Fin 2)).op e =
              ⟨stdSimplex.obj₀Equiv.symm (min i j), hmin_mem⟩ := by
            apply Subtype.ext; apply stdSimplex.ext; intro t; fin_cases t; rfl
          have hmax : (horn (m + 2) i).toSSet.map (SimplexCategory.δ (0 : Fin 2)).op e =
              ⟨stdSimplex.obj₀Equiv.symm (max i j), hmax_mem⟩ := by
            apply Subtype.ext; apply stdSimplex.ext; intro t; fin_cases t; rfl
          rw [← hmin, ← hmax]
          exact h0.trans h1.symm
        rcases le_total i j with hij | hji'
        · have hmin' : min i j = i := min_eq_left hij
          have hmax' : max i j = j := max_eq_right hij
          refine Eq.trans ?_ (heq.symm.trans ?_)
          · congr 1; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm hmax'.symm
          · congr 1; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm hmin'
        · have hmin' : min i j = j := min_eq_right hji'
          have hmax' : max i j = i := max_eq_left hji'
          refine Eq.trans ?_ (heq.trans ?_)
          · congr 1; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm hmin'.symm
          · congr 1; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm hmax'
  have hd_const : d = SSet.const a₀ := by
    ext k s
    have hnat := ConcreteCategory.congr_hom (d.naturality (SimplexCategory.const ⦋0⦌ k.unop 0).op) s
    change d.app (op ⦋0⦌) ((horn (n + 1) i).toSSet.map (SimplexCategory.const ⦋0⦌ k.unop 0).op s) =
      d.app k s at hnat
    change d.app k s = a₀
    rw [← hnat]
    let v := (horn (n + 1) i).toSSet.map (SimplexCategory.const ⦋0⦌ k.unop 0).op s
    let j : Fin (n + 2) := stdSimplex.obj₀Equiv v.1
    have hj : stdSimplex.obj₀Equiv.symm j ∈ (horn (n + 1) i).obj (op ⦋0⦌) := by
      dsimp only [j]
      rw [Equiv.symm_apply_apply]
      exact v.2
    have hsub : v = ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ := by
      apply Subtype.ext
      exact (Equiv.symm_apply_apply stdSimplex.obj₀Equiv v.1).symm
    change d.app (op ⦋0⦌) v = a₀
    rw [hsub]
    exact hconst_vert j hj
  have hc_const : c = SSet.const (X := Δ[n + 1]) (f a₀ : (discreteKanFunctor.obj β).obj _⦋0⦌) := by
    have hpt : c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = f a₀ :=
      (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌))
        ⟨stdSimplex.obj₀Equiv.symm i, hi_mem⟩).symm
    ext k s
    have hnat := ConcreteCategory.congr_hom (c.naturality (SimplexCategory.const ⦋0⦌ k.unop 0).op) s
    change c.app (op ⦋0⦌) _ = c.app k s at hnat
    have hnat_i := ConcreteCategory.congr_hom
      (c.naturality (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
    have hnat_v := ConcreteCategory.congr_hom
      (c.naturality (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌
        (stdSimplex.obj₀Equiv ((Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ k.unop 0).op s))).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
    change c.app (op ⦋0⦌) _ = c.app (op ⦋n + 1⦌) _ at hnat_i hnat_v
    have h1 : (Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = stdSimplex.obj₀Equiv.symm i := by
      apply stdSimplex.ext; intro t; fin_cases t; rfl
    have h2 : (Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌
        (stdSimplex.obj₀Equiv ((Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ k.unop 0).op s))).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
        (Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ k.unop 0).op s := by
      apply stdSimplex.ext; intro t; fin_cases t; rfl
    change (c.app k s : β) = f a₀
    have hnat' : (c.app (op ⦋0⦌) ((Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ k.unop 0).op s) : β) =
        c.app k s := hnat
    have hnat_i' : (c.app (op ⦋0⦌) ((Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) : β) =
        c.app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := hnat_i
    have hnat_v' : (c.app (op ⦋0⦌) ((Δ[n + 1] : SSet.{0}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌
          (stdSimplex.obj₀Equiv ((Δ[n + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ k.unop 0).op s))).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) : β) =
        c.app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := hnat_v
    exact hnat'.symm.trans ((congrArg (fun x ↦ (c.app (op ⦋0⦌) x : β)) h2.symm).trans
      (hnat_v'.trans (hnat_i'.symm.trans ((congrArg (fun x ↦ (c.app (op ⦋0⦌) x : β)) h1).trans hpt))))
  refine CommSq.HasLift.mk' ⟨SSet.const a₀, ?_, ?_⟩
  · rw [hd_const, SSet.comp_const]
  · rw [hc_const]; ext k s; rfl

/-- The strict pullback square in `SSet.{0}` computing the fiber of `aToU` over `0 : Fin 2` as
`Fin 1`. -/
private theorem isPullback_strictFiber :
    IsPullback idPtKan.hom inl0Kan.hom pt0Kan.hom aToUKan.hom := by
  have hw : idPtKan.hom ≫ pt0Kan.hom = inl0Kan.hom ≫ aToUKan.hom := by
    ext n x; rfl
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (0 : Fin 1), naturality := fun _ _ _ ↦ rfl })
    (fun s ↦ by
      ext n x
      let v : Fin 1 := s.fst.app n x
      exact Subsingleton.elim (0 : Fin 1) v)
    (fun s ↦ by
      ext n x
      have hcond := ConcreteCategory.congr_hom (congr_app s.condition n) x
      let v : Fin 4 := s.snd.app n x
      change (0 : Fin 2) = aToUFun v at hcond
      change (0 : Fin 4) = v
      have hval : v = 0 := by
        by_contra hne
        have : aToUFun v = 1 := ite_eq_right hne
        rw [this] at hcond
        exact Fin.zero_ne_one hcond
      exact hval.symm)
    (fun s m _ _ ↦ by
      ext n x
      let v : Fin 1 := m.app n x
      exact Subsingleton.elim v (0 : Fin 1)))

/-- The strict pullback square in `spaces.{0}` over `(pt0, aToU)` has left side `id_P`. -/
private def strictFiberSquare : (Δ[1] : SSet.{1}) ⊗ (Δ[1] : SSet.{1}) ⟶ Y :=
  strictKanSquareNerve idPtKan.hom inl0Kan.hom pt0Kan.hom aToUKan.hom (by ext n x; rfl)

private theorem isPullbackSquare_strictFiberSquare : IsPullbackSquare strictFiberSquare := by
  let : ptKan.obj.KanComplex := ptKan.property
  let : fourKan.obj.KanComplex := fourKan.property
  let : twoKan.obj.KanComplex := twoKan.property
  have : Fibration aToUKan.hom := fibration_discreteKanMap aToUFun
  exact isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ isPullback_strictFiber

private theorem isSquareWithSides_strictFiberSquare :
    IsSquareWithSides strictFiberSquare (spacesEdgeOfHom idPtKan) inl0Edge pt0Edge aToUEdge :=
  isSquareWithSides_strictKanSquareNerve idPtKan inl0Kan pt0Kan aToUKan (by ext n x; rfl)

/-- The identity square on `aToU` in `spaces.{0}`. -/
private def aToUIdSquare : (Δ[1] : SSet.{1}) ⊗ (Δ[1] : SSet.{1}) ⟶ Y :=
  fst (Δ[1] : SSet.{1}) Δ[1] ≫ aToU

private theorem isSquareWithSides_aToUIdSquare :
    IsSquareWithSides aToUIdSquare aToUEdge (Edge.id A) (Edge.id U) aToUEdge := by
  have hedge (x : Y _⦋0⦌) : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hconst0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{1}) ⟶ Δ[1]) ≫
      aToU = SSet.const A := by
    have h : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
      ext n x; apply stdSimplex.ext; intro k; rfl
    rw [h, Category.assoc, aToU, stdSimplex.δ_comp_yonedaEquiv_symm, aToUEdge.src_eq,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hconst1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{1}) ⟶ Δ[1]) ≫
      aToU = SSet.const U := by
    have h : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
      ext n x; apply stdSimplex.ext; intro k; rfl
    rw [h, Category.assoc, aToU, stdSimplex.δ_comp_yonedaEquiv_symm, aToUEdge.tgt_eq,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aToUIdSquare, lift_fst_assoc, Category.id_comp]; rfl
  · rw [aToUIdSquare, lift_fst_assoc, hconst0, hedge]
  · rw [aToUIdSquare, lift_fst_assoc, hconst1, hedge]
  · rw [aToUIdSquare, lift_fst_assoc, Category.id_comp]; rfl

/-- Evaluating `arrowVertexEquiv` at `SSet.yonedaEquiv f` for a point `f : Δ[0] ⟶ Fun(Δ¹, C)`. -/
private theorem arrowVertexEquiv_yonedaEquiv_eq {C : SSet.{u}}
    (f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowVertexEquiv C (SSet.yonedaEquiv f) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry f := by
  dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, MonoidalClosed.uncurry']
  have hunit : (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv f) =
      stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫ f := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv f = f.app (op ⦋0⦌) _
    exact congrArg (f.app (op ⦋0⦌)) (by apply stdSimplex.ext; intro k; fin_cases k; rfl)
  rw [hunit, uncurry_natural_left, ← Category.assoc]
  congr 1

/-- Reading the arrow at an endpoint of `G : Δ[1] ⟶ Fun(Δ¹, C)` from `uncurry G`. -/
private theorem arrowVertexEquiv_δ_comp {C : SSet.{u}}
    (G : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (j : Fin 2) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ j ≫ G)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j.rev)) ≫ uncurry G := by
  rw [arrowVertexEquiv_yonedaEquiv_eq, uncurry_natural_left, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
    ext n s; apply stdSimplex.ext; intro k; fin_cases j <;> rfl

/-- Reading `G ≫ arrowEndpoint C i` from `uncurry G`. -/
private theorem comp_arrowEndpoint_eq_uncurry {C : SSet.{u}}
    (G : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    G ≫ arrowEndpoint C i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry G := by
  have h := curry_arrowEndpoint i (uncurry G)
  rw [curry_uncurry] at h
  exact h

/-- The comma vertex `y = (aToU : A ⟶ U, aToF : A ⟶ F)` in `indexedArrowPointComma L F`. -/
private def yArrowVertex : (arrowClassFullSubcategory L : SSet.{1}) _⦋0⦌ :=
  ⟨(arrowVertexEquiv Y).symm aToU, (mem_fullSubcategory_obj_zero _ _).2 trivial⟩

private def yArrowPt : (Δ[0] : SSet.{1}) ⟶ arrowClassFullSubcategory L :=
  SSet.yonedaEquiv.symm yArrowVertex

private def ySlicePt : (Δ[0] : SSet.{1}) ⟶ sliceOver F :=
  SSet.yonedaEquiv.symm (overcategoryVertex aToFEdge)

private theorem yArrowPt_ι_eq_curry :
    yArrowPt ≫ (arrowClassFullSubcategory L).ι = curry (fst (Δ[1] : SSet.{1}) Δ[0] ≫ aToU) := by
  apply SSet.yonedaEquiv.injective
  apply (arrowVertexEquiv Y).injective
  rw [arrowVertexEquiv_yonedaEquiv_eq, arrowVertexEquiv_yonedaEquiv_eq]
  have h1 : arrowVertexEquiv Y (SSet.yonedaEquiv (yArrowPt ≫ (arrowClassFullSubcategory L).ι)) =
      aToU := by
    rw [SSet.yonedaEquiv_comp, yArrowPt, Equiv.apply_symm_apply]
    change arrowVertexEquiv Y ((arrowVertexEquiv Y).symm aToU) = aToU
    exact Equiv.apply_symm_apply _ _
  rw [← arrowVertexEquiv_yonedaEquiv_eq, h1, uncurry_curry, ← Category.assoc, lift_fst,
    Category.id_comp]

private theorem yArrowPt_source :
    yArrowPt ≫ (arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0 = SSet.const A := by
  rw [← Category.assoc, yArrowPt_ι_eq_curry, curry_arrowEndpoint, ← Category.assoc]
  have hl : LeanFormalizations.Quasicategories.leftCylinderEndpoint (0 : Fin 2) (Δ[0] : SSet.{1}) ≫
      fst Δ[1] Δ[0] = stdSimplex.δ (1 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  rw [hl, aToU, stdSimplex.δ_comp_yonedaEquiv_symm, aToUEdge.src_eq, SSet.yonedaEquiv_symm_zero]

private theorem yArrowPt_target :
    yArrowPt ≫ arrowClassTarget L = SSet.const U := by
  rw [arrowClassTarget, ← Category.assoc, yArrowPt_ι_eq_curry, curry_arrowEndpoint, ← Category.assoc]
  have hl : LeanFormalizations.Quasicategories.leftCylinderEndpoint (1 : Fin 2) (Δ[0] : SSet.{1}) ≫
      fst Δ[1] Δ[0] = stdSimplex.δ (0 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  rw [hl, aToU, stdSimplex.δ_comp_yonedaEquiv_symm, aToUEdge.tgt_eq, SSet.yonedaEquiv_symm_zero]

private theorem ySlicePt_proj :
    ySlicePt ≫ sliceProj F = SSet.const A := by
  rw [ySlicePt, simplicialOvercategoryProjection_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex, ← Category.assoc]
  have hinl : simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ (simplicialJoinStdIso.{1} 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  rw [hinl, stdSimplex.δ_comp_yonedaEquiv_symm, aToFEdge.src_eq, SSet.yonedaEquiv_symm_zero]

def yPt : (Δ[0] : SSet.{1}) ⟶ indexedArrowPointComma L F :=
  pullback.lift yArrowPt ySlicePt (yArrowPt_source.trans ySlicePt_proj.symm)

def yVertex : (indexedArrowPointComma L F) _⦋0⦌ :=
  SSet.yonedaEquiv yPt

/-- Helper: reading the four sides of `uncurry G` for any edge `G : Δ[1] ⟶ Fun(Δ¹, C)`. -/
private theorem isSquareWithSides_uncurry {C : SSet.{u}}
    (G : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    {x a b c : C _⦋0⦌}
    (xa : Edge x a) (xb : Edge x b) (ac : Edge a c) (bc : Edge b c)
    (hleft : SSet.yonedaEquiv.symm xa.edge =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G)))
    (hright : SSet.yonedaEquiv.symm bc.edge =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G)))
    (htop : SSet.yonedaEquiv.symm xb.edge = G ≫ arrowEndpoint C 0)
    (hbot : SSet.yonedaEquiv.symm ac.edge = G ≫ arrowEndpoint C 1) :
    IsSquareWithSides (uncurry G) xa xb ac bc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hleft, arrowVertexEquiv_δ_comp]; rfl
  · rw [htop, comp_arrowEndpoint_eq_uncurry]
  · rw [hbot, comp_arrowEndpoint_eq_uncurry]
  · rw [hright, arrowVertexEquiv_δ_comp]; rfl

/-- **Moving fixture (Part 1 — Cartesian transport changes the domain while retaining the map to `F`):**
Transporting the comma vertex `(aToU : A ⟶ U, aToF : A ⟶ F)` along the point inclusion
`pt0 : P ⟶ U` produces a Cartesian edge `e` of `indexedArrowPointCommaBase L F` whose evaluation
is a pullback square in `spaces.{0}` with new domain `A₀ ≅ P` (1 point), hence genuinely distinct
from `A` (4 points), while retaining the map to `F` as `A₀ ⟶ A ⟶ F`. -/
theorem moving_cartesian_transport_changes_domain_retains_slice :
    ∃ (e : (Δ[1] : SSet.{1}) ⟶ indexedArrowPointComma L F)
      (A₀ : Y _⦋0⦌) (lEdge : Edge A₀ P) (topEdge : Edge A₀ A) (a₀ToFEdge : Edge A₀ F),
      stdSimplex.δ (0 : Fin 2) ≫ e = yPt ∧
      e ≫ indexedArrowPointCommaBase L F = pt0 ∧
      IsCartesianEdge (indexedArrowPointCommaBase L F) e ∧
      IsPullbackSquare (uncurry (e ≫ indexedArrowPointCommaEval L F)) ∧
      IsIso (homMk lEdge) ∧
      ¬ Nonempty (HomotopyCategory.mk A₀ ≅ HomotopyCategory.mk A) ∧
      A₀ ≠ A ∧
      homMk topEdge ≫ homMk aToFEdge = homMk a₀ToFEdge := by
  have hYTopos := isInfinityTopos_spaces.{0}
  have hTarget : IsCartesianFibration (arrowEndpoint Y 1) :=
    EtaleSliceFibration.isCartesianFibration_targetEval hYTopos
  have hL : IsPullbackStableArrowClass L := fun _ _ _ ↦ trivial
  have hCart := isCartesianFibration_indexedArrowPointCommaBase_of_arrowTarget hL hTarget F
  have hyBase : yPt ≫ indexedArrowPointCommaBase L F = stdSimplex.δ (0 : Fin 2) ≫ pt0 := by
    rw [indexedArrowPointCommaBase, ← Category.assoc, yPt, pullback.lift_fst, yArrowPt_target,
      pt0, stdSimplex.δ_comp_yonedaEquiv_symm, pt0Edge.tgt_eq, SSet.yonedaEquiv_symm_zero]
  obtain ⟨e, heTgt, heBase, heCart⟩ := hCart.2 pt0 yPt hyBase
  have hPB : IsPullbackSquare (uncurry (e ≫ indexedArrowPointCommaEval L F)) :=
    isPullbackSquare_indexedArrowPointCommaEval_of_isCartesianEdge hL
      (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hTarget) F heCart
  let G := e ≫ indexedArrowPointCommaEval L F
  let v₀ : (indexedArrowPointComma L F) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)
  let A₀ : Y _⦋0⦌ := (indexedArrowPointCommaSource L F).app (op ⦋0⦌) v₀
  have hG0 : G ≫ arrowEndpoint Y 0 = e ≫ indexedArrowPointCommaSource L F := by
    rw [Category.assoc, indexedArrowPointCommaEval_arrowEndpoint_zero]
  have hG1 : G ≫ arrowEndpoint Y 1 = pt0 := by
    rw [Category.assoc, indexedArrowPointCommaEval_arrowEndpoint_one, heBase]
  have hG0_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G ≫ arrowEndpoint Y 0) = A₀ := by
    rw [hG0, ← Category.assoc, SSet.yonedaEquiv_comp]
  have hG0_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G ≫ arrowEndpoint Y 0) = A := by
    rw [hG0, ← Category.assoc, heTgt, indexedArrowPointCommaSource, ← Category.assoc,
      yPt, pullback.lift_snd, ySlicePt_proj, SSet.yonedaEquiv_const]
  let topEdge : Edge A₀ A :=
    Edge.mk (SSet.yonedaEquiv (G ≫ arrowEndpoint Y 0))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hG0_src])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hG0_tgt])
  let lMap : (Δ[1] : SSet.{1}) ⟶ Y :=
    arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G))
  have hlMap_eq : lMap = lift (𝟙 (Δ[1] : SSet.{1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry G := by
    exact arrowVertexEquiv_δ_comp G 1
  have hlMap_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ lMap) = A₀ := by
    rw [← hG0_src, hlMap_eq, comp_arrowEndpoint_eq_uncurry G 0, ← Category.assoc, ← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  have hlMap_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ lMap) = P := by
    have hpt0_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G ≫ arrowEndpoint Y 1) = P := by
      rw [hG1, pt0, stdSimplex.δ_comp_yonedaEquiv_symm, pt0Edge.src_eq, Equiv.apply_symm_apply]
    rw [← hpt0_src, hlMap_eq, comp_arrowEndpoint_eq_uncurry G 1, ← Category.assoc, ← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  let lEdge : Edge A₀ P :=
    Edge.mk (SSet.yonedaEquiv lMap)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hlMap_src])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hlMap_tgt])
  have hRightArr : SSet.yonedaEquiv.symm aToUEdge.edge =
      arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G)) := by
    have heq : stdSimplex.δ (0 : Fin 2) ≫ G =
        yArrowPt ≫ (arrowClassFullSubcategory L).ι := by
      rw [show G = e ≫ indexedArrowPointCommaEval L F from rfl, ← Category.assoc,
        indexedArrowPointCommaEval, ← Category.assoc, heTgt, yPt, pullback.lift_fst]
    rw [heq, SSet.yonedaEquiv_comp, yArrowPt, Equiv.apply_symm_apply]
    change aToU = arrowVertexEquiv Y ((arrowVertexEquiv Y).symm aToU)
    rw [Equiv.apply_symm_apply]
  have hSides : IsSquareWithSides (uncurry G) lEdge topEdge pt0Edge aToUEdge :=
    isSquareWithSides_uncurry G lEdge topEdge pt0Edge aToUEdge
      (Equiv.symm_apply_apply _ _) hRightArr
      (Equiv.symm_apply_apply _ _)
      (by rw [hG1]; rfl)
  have hIdP : IsIso (homMk (spacesEdgeOfHom idPtKan)) := by
    have hEq : spacesEdgeOfHom idPtKan = Edge.id P := by
      have hid : idPtKan = 𝟙 ptKan := ObjectProperty.hom_ext _ (by ext n x; rfl)
      rw [hid, ← spacesEdgeOfHom_spacesHom (Edge.id P)]
      congr 1
      apply ObjectProperty.hom_ext
      ext n x
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hEq, SSet.HomotopyCategory.homMk_id]
    infer_instance
  have hlIso : IsIso (homMk lEdge) :=
    (IsPullbackSquare.isIso_homMk_iff hPB isPullbackSquare_strictFiberSquare
      hSides isSquareWithSides_aToUIdSquare isSquareWithSides_strictFiberSquare
      (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
      (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
      (by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id])).2 hIdP
  have hA₀_not_iso_A : ¬ Nonempty (HomotopyCategory.mk A₀ ≅ HomotopyCategory.mk A) := by
    rintro ⟨iso⟩
    exact not_nonempty_iso_of_card_ne (n := 1) (m := 4) (by decide)
      ⟨(asIso (homMk lEdge)).symm ≪≫ iso⟩
  have hA₀_ne_A : A₀ ≠ A := fun h ↦
    hA₀_not_iso_A ⟨eqToIso (congrArg HomotopyCategory.mk h)⟩
  -- Extract the retained map `A₀ ⟶ F` and the homotopy-category triangle `topEdge ≫ aToF = a₀ToF`.
  let τ : (Δ[2] : SSet.{1}) ⟶ Y :=
    (simplicialJoinStdIso.{1} 1 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const F) Δ[1]
        (e ≫ indexedArrowPointCommaSlice L F)).val
  have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = G ≫ arrowEndpoint Y 0 := by
    have hjoin : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{1} 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{1}) Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{1} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [show τ = _ from rfl, ← Category.assoc, hjoin, ← simplicialOvercategoryProjection_homEquiv,
      Category.assoc, hG0]
  have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm aToFEdge.edge := by
    have hjoin : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{1} 1 0).inv =
        (simplicialJoinStdIso.{1} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{1})) := by
      apply (cancel_mono (simplicialJoinStdIso.{1} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{1} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      have hmap : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ×ₘ 𝟙 (Δ[0] : SSet.{1}) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ stdSimplex.map (𝟙 ⦋0⦌) := by
        rw [CategoryTheory.Functor.map_id]; rfl
      rw [hmap, hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [show τ = _ from rfl, ← Category.assoc, hjoin, Category.assoc,
      ← simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, heTgt, yPt,
      pullback.lift_snd, ySlicePt, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have hτ1_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ) = A₀ := by
    have hdd : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{1}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [← Category.assoc, hdd, Category.assoc, hτ2, hG0_src]
  have hτ1_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ) = F := by
    have hdd : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{1}) ⟶ Δ[2]) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [← Category.assoc, hdd, Category.assoc, hτ0, stdSimplex.δ_comp_yonedaEquiv_symm, aToFEdge.tgt_eq,
      Equiv.apply_symm_apply]
  let a₀ToFEdge : Edge A₀ F :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ1_src])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ1_tgt])
  have hComp : homMk topEdge ≫ homMk aToFEdge = homMk a₀ToFEdge := by
    let hcs : Edge.CompStruct topEdge aToFEdge a₀ToFEdge :=
      Edge.CompStruct.mk (SSet.yonedaEquiv τ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ2]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ0, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
    exact SSet.HomotopyCategory.homMk_comp_homMk hcs
  exact ⟨e, A₀, lEdge, topEdge, a₀ToFEdge, heTgt, heBase, heCart, hPB, hlIso, hA₀_not_iso_A,
    hA₀_ne_A, hComp⟩

/-- **Moving fixture (Part 2 — Source-colimit theorem on the visible nonidentity arrow `aToU`
returning the literal apex `F`):**
At the vertex `y = (aToU : A ⟶ U, aToF : A ⟶ F)`, the arrow is genuinely nonidentity (`A ≠ U`,
`¬ IsIso (homMk aToUEdge)`), the strict section sends `j(y)` to `(id_A, aToF)` (target `A ≠ U`),
and `exists_colimitDiagram_indexedArrowPointComma_source` produces a colimit cone whose diagram
takes `y` to `A` and whose apex is literally `F`. -/
theorem moving_source_colimit_returns_literal_F :
    let hId : ∀ V : Y _⦋0⦌, SSet.const (X := Δ[1]) V ∈ L := fun _ ↦ trivial
    A ≠ U ∧ A ≠ F ∧ A ≠ P ∧ ¬ IsIso (homMk aToUEdge) ∧
    (indexedArrowPointCommaBase L F).app (op ⦋0⦌) yVertex = U ∧
    (indexedArrowPointCommaBase L F).app (op ⦋0⦌)
      ((indexedArrowPointCommaSlice L F ≫
        indexedArrowPointCommaSection L hId F).app (op ⦋0⦌) yVertex) = A ∧
    ∃ c : simplicialRightCone (indexedArrowPointComma L F) ⟶ Y,
      simplicialRightConeDiagram.app _ ≫ c =
        indexedArrowPointCommaSlice L F ≫ sliceProj F ∧
      (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) yVertex = A ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex _) = F ∧
      IsColimitDiagram c := by
  intro hId
  have hyBase : (indexedArrowPointCommaBase L F).app (op ⦋0⦌) yVertex = U := by
    change SSet.yonedaEquiv (yPt ≫ indexedArrowPointCommaBase L F) = U
    rw [indexedArrowPointCommaBase, ← Category.assoc, yPt, pullback.lift_fst, yArrowPt_target,
      SSet.yonedaEquiv_const]
  have hySecBase : (indexedArrowPointCommaBase L F).app (op ⦋0⦌)
      ((indexedArrowPointCommaSlice L F ≫
        indexedArrowPointCommaSection L hId F).app (op ⦋0⦌) yVertex) = A := by
    change SSet.yonedaEquiv
      (yPt ≫ indexedArrowPointCommaSlice L F ≫
        indexedArrowPointCommaSection L hId F ≫
        indexedArrowPointCommaBase L F) = A
    rw [← indexedArrowPointCommaEval_arrowEndpoint_one,
      ← Category.assoc (indexedArrowPointCommaSection L hId F),
      indexedArrowPointCommaSection_eval, Category.assoc, constantArrowFunctor_arrowEndpoint,
      Category.comp_id, ← Category.assoc, yPt, pullback.lift_snd, ySlicePt_proj,
      SSet.yonedaEquiv_const]
  obtain ⟨c, hdiag, hapex, hcolim⟩ :=
    exists_colimitDiagram_indexedArrowPointComma_source L hId F
  have hyDiag : (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) yVertex = A := by
    rw [hdiag]
    change SSet.yonedaEquiv (yPt ≫ indexedArrowPointCommaSlice L F ≫ sliceProj F) = A
    rw [← Category.assoc, yPt, pullback.lift_snd, ySlicePt_proj, SSet.yonedaEquiv_const]
  exact ⟨A_ne_U, A_ne_F, A_ne_P, not_isIso_aToU, hyBase, hySecBase, c, hdiag, hyDiag, hapex, hcolim⟩

end

end

end HigherToposTheory.Examples.IndexedArrowPointComma
