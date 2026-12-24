module

import HigherToposTheory.Chapter5.KappaRightExactFilteredColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Concrete witnesses for `κ`-filtered colimits in `Cat_∞^{Rex(κ)}` (HTT Proposition 5.5.7.11)

1. **Positive witness (`ω`-filtered colimit of non-discrete poset nerves)**:
   The chain `finChain : ℕ ⥤ SSet.{0}` sending `n ↦ nerve (Fin (n + 1))` via the initial-segment
   order embeddings `Fin.castLE` has colimit `nerve ℕ` (`isColimit_natCocone`). Every stage
   `nerve (Fin (n + 1))` is a quasicategory admitting all finite colimits, and every transition
   map preserves all finite colimits. Applying `KappaRightExactFilteredColimits` yields:
   - `nerve ℕ` admits all finite colimits (`admitsKappaSmallColimits_of_isColimit`);
   - every inclusion `nerve (Fin (n + 1)) ⟶ nerve ℕ` preserves all finite colimits
     (`preservesKappaSmallColimits_cocone_app`);
   - a functor `nerve ℕ ⟶ D` preserves finite colimits iff every restriction to
     `nerve (Fin (n + 1))` does (`preservesKappaSmallColimits_from_colimit_iff`).
2. **Negative control (non-filtered colimit fails)**:
   The point `Δ[0]` admits all finite colimits, yet its binary coproduct `Δ[0] ⨿ Δ[0]` (a
   non-filtered colimit) does **not** have finite colimits (it fails already at the empty shape
   `⊥_ SSet.{0}`, which has no initial object in `Δ[0] ⨿ Δ[0]`), and the coproduct leg
   `coprod.inl : Δ[0] ⟶ Δ[0] ⨿ Δ[0]` does not preserve finite colimits.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.KappaRightExactFilteredColimits
open scoped Simplicial HigherToposTheory.KappaRightExactFilteredColimits

namespace HigherToposTheory.Examples.KappaRightExactFilteredColimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Positive witness: `colim_n nerve (Fin (n + 1)) ≅ nerve ℕ` -/

private def finEmbed {m n : ℕ} (h : m ≤ n) : Fin (m + 1) →o Fin (n + 1) where
  toFun := Fin.castLE (Nat.succ_le_succ h)
  monotone' _ _ hxy := hxy

private def finChain : ℕ ⥤ SSet.{0} where
  obj n := nerve (Fin (n + 1))
  map h := nerveMap (finEmbed (leOfHom h)).monotone.functor
  map_id n := by
    apply nerve_poset_hom_ext
    intro x
    apply nerveEquiv.injective
    apply Fin.ext
    rfl
  map_comp f g := by
    apply nerve_poset_hom_ext
    intro x
    apply nerveEquiv.injective
    apply Fin.ext
    rfl

private def finValEmbed (n : ℕ) : Fin (n + 1) →o ℕ where
  toFun x := x.val
  monotone' _ _ h := h

private def natCocone : Cocone finChain where
  pt := nerve ℕ
  ι :=
    { app n := nerveMap (finValEmbed n).monotone.functor
      naturality _ _ _ := by
        apply nerve_poset_hom_ext
        intro x
        apply nerveEquiv.injective
        rfl }

private def isColimit_natCocone : IsColimit natCocone where
  desc s :=
    { app d := ↾fun σ ↦
        let n : ℕ := σ.obj ⟨d.unop.len, Nat.lt_succ_self _⟩
        let σ' : (nerve (Fin (n + 1))).obj d :=
          { obj i := ⟨σ.obj i, Nat.lt_succ_of_le (leOfHom (σ.map (homOfLE (Fin.le_last i))))⟩
            map h := homOfLE (leOfHom (σ.map h)) }
        (s.ι.app n).app d σ'
      naturality {d₁ d₂} α := by
        ext σ
        let n₁ : ℕ := σ.obj ⟨d₁.unop.len, Nat.lt_succ_self _⟩
        let σ₁ : (nerve (Fin (n₁ + 1))).obj d₁ :=
          { obj i := ⟨σ.obj i, Nat.lt_succ_of_le (leOfHom (σ.map (homOfLE (Fin.le_last i))))⟩
            map h := homOfLE (leOfHom (σ.map h)) }
        let τ : (nerve ℕ).obj d₂ := (nerve ℕ).map α σ
        let n₂ : ℕ := τ.obj ⟨d₂.unop.len, Nat.lt_succ_self _⟩
        let σ₂ : (nerve (Fin (n₂ + 1))).obj d₂ :=
          { obj i := ⟨τ.obj i, Nat.lt_succ_of_le (leOfHom (τ.map (homOfLE (Fin.le_last i))))⟩
            map h := homOfLE (leOfHom (τ.map h)) }
        have hle : n₂ ≤ n₁ :=
          leOfHom (σ.map (homOfLE (Fin.le_last (α.unop.toOrderHom ⟨d₂.unop.len, Nat.lt_succ_self _⟩))))
        have hEq : (finChain.map (homOfLE hle)).app d₂ σ₂ = (nerve (Fin (n₁ + 1))).map α σ₁ := by
          apply CategoryTheory.Functor.ext
          · intro _ _ _; exact Subsingleton.elim _ _
          · intro i; apply Fin.ext; rfl
        change (s.ι.app n₂).app d₂ σ₂ = s.pt.map α ((s.ι.app n₁).app d₁ σ₁)
        have hw := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
          (NatTrans.congr_app (s.w (homOfLE hle)) d₂) σ₂
        have hnat := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
          ((s.ι.app n₁).naturality α) σ₁
        change (s.ι.app n₁).app d₂ ((finChain.map (homOfLE hle)).app d₂ σ₂) =
          (s.ι.app n₂).app d₂ σ₂ at hw
        rw [← hw, hEq]
        exact hnat }
  fac s n := by
    ext d σ
    let m : ℕ := (σ.obj ⟨d.unop.len, Nat.lt_succ_self _⟩).val
    have hle : m ≤ n := Nat.le_of_lt_succ (σ.obj ⟨d.unop.len, Nat.lt_succ_self _⟩).isLt
    let σ' : (nerve (Fin (m + 1))).obj d :=
      { obj i := ⟨(σ.obj i).val, Nat.lt_succ_of_le (leOfHom (σ.map (homOfLE (Fin.le_last i))))⟩
        map h := homOfLE (leOfHom (σ.map h)) }
    have hEq : (finChain.map (homOfLE hle)).app d σ' = σ := by
      apply CategoryTheory.Functor.ext
      · intro _ _ _; exact Subsingleton.elim _ _
      · intro i; apply Fin.ext; rfl
    have hw := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
      (NatTrans.congr_app (s.w (homOfLE hle)) d) σ'
    change (s.ι.app n).app d ((finChain.map (homOfLE hle)).app d σ') = (s.ι.app m).app d σ' at hw
    change (s.ι.app m).app d σ' = (s.ι.app n).app d σ
    rw [← hw, hEq]
  uniq s f hf := by
    ext d σ
    let n : ℕ := σ.obj ⟨d.unop.len, Nat.lt_succ_self _⟩
    let σ' : (nerve (Fin (n + 1))).obj d :=
      { obj i := ⟨σ.obj i, Nat.lt_succ_of_le (leOfHom (σ.map (homOfLE (Fin.le_last i))))⟩
        map h := homOfLE (leOfHom (σ.map h)) }
    have hImg : (natCocone.ι.app n).app d σ' = σ := by
      apply CategoryTheory.Functor.ext
      · intro _ _ _; exact Subsingleton.elim _ _
      · intro i; rfl
    have hfn := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T) (NatTrans.congr_app (hf n) d) σ'
    change f.app d ((natCocone.ι.app n).app d σ') = (s.ι.app n).app d σ' at hfn
    rw [hImg] at hfn
    exact hfn

private theorem admitsFiniteColimits_nerve_fin (n : ℕ) :
    AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (nerve (Fin (n + 1))) := by
  intro K hK d
  have hFin : Finite (K _⦋0⦌) :=
    let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
    inferInstance
  let S : Finset (Fin (n + 1)) := (Set.finite_range (posetNerveEval d)).toFinset
  let m : Fin (n + 1) := S.sup id
  have hLUB : IsLUB (Set.range (posetNerveEval d)) m := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩)
    · intro b hb
      refine Finset.sup_le fun a ha ↦ hb ((Set.Finite.mem_toFinset _).1 ha)
  let pt : (Δ[0] : SSet.{0}) ⟶ nerve (Fin (n + 1)) := SSet.const (nerveEquiv.symm m)
  have hp : ∀ k z, posetNerveEval d k ≤ posetNerveEval pt z := fun k _ ↦ by
    change posetNerveEval d k ≤ nerveEquiv (nerveEquiv.symm m)
    rw [Equiv.apply_symm_apply]
    exact hLUB.1 ⟨k, rfl⟩
  let e := nervePosetJoinHomEquiv K (Δ[0] : SSet.{0}) (Fin (n + 1))
  let q := e.symm ⟨(d, pt), hp⟩
  have hBase : simplicialRightConeDiagram.app K ≫ q = d := nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ q = pt := nervePosetJoinHomEquiv_symm_inr _
  refine ⟨q, hBase, (isColimitDiagram_nerve_iff q).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  change IsLUB (Set.range (posetNerveEval d)) (nerveEquiv (nerveEquiv.symm m))
  rw [Equiv.apply_symm_apply]
  exact hLUB

private theorem preservesFiniteColimits_finChain_map {m n : ℕ} (u : m ⟶ n) :
    PreservesColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (finChain.map u) := by
  intro K _ q hq
  have hLUB := (isColimitDiagram_nerve_iff q).1 hq
  apply (isColimitDiagram_nerve_iff _).2
  change IsLUB (Set.range (finEmbed (leOfHom u) ∘ posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (finEmbed (leOfHom u) (rightConeApex q))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (finEmbed (leOfHom u)).monotone (hLUB.1 ⟨k, rfl⟩)
  · intro y hy
    by_cases hlt : y.val < m + 1
    · let y' : Fin (m + 1) := ⟨y.val, hlt⟩
      have hUb : y' ∈ upperBounds (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q))) := by
        rintro _ ⟨k, rfl⟩
        exact hy ⟨k, rfl⟩
      exact hLUB.2 hUb
    · exact Fin.le_def.2 (le_of_lt (lt_of_lt_of_le (rightConeApex q).isLt (Nat.le_of_not_lt hlt)))

/-- Positive witness for HTT Proposition 5.5.7.11 at `κ = ℵ₀`: on the `ω`-filtered chain
`n ↦ nerve (Fin (n + 1))` with colimit `nerve ℕ`, `nerve ℕ` admits all finite colimits, every
inclusion `nerve (Fin (n + 1)) ⟶ nerve ℕ` preserves all finite colimits, and a functor
`nerve ℕ ⟶ D` into any quasicategory preserves finite colimits iff every stage restriction does. -/
example :
    AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (nerve ℕ) ∧
    (∀ n : ℕ, PreservesColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (natCocone.ι.app n)) ∧
    (∀ (D : SSet.{0}) [D.Quasicategory] (f : nerve ℕ ⟶ D),
      PreservesColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) f ↔
        ∀ n : ℕ, PreservesColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0})
          (natCocone.ι.app n ≫ f)) := by
  let : Fact (Cardinal.aleph0.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  exact ⟨admitsKappaSmallColimits_of_isColimit admitsFiniteColimits_nerve_fin
      (fun _ _ u ↦ preservesFiniteColimits_finChain_map u) isColimit_natCocone,
    fun n ↦ preservesKappaSmallColimits_cocone_app
      (fun _ _ u ↦ preservesFiniteColimits_finChain_map u) isColimit_natCocone n,
    fun D _ f ↦ preservesKappaSmallColimits_from_colimit_iff
      (fun n ↦ (inferInstance : (nerve (Fin (n + 1))).Quasicategory)) admitsFiniteColimits_nerve_fin
      (fun _ _ u ↦ preservesFiniteColimits_finChain_map u) isColimit_natCocone f⟩

/-! ### Negative control: non-filtered coproduct `Δ[0] ⨿ Δ[0]` fails finite colimits -/

private theorem admitsFiniteColimits_pt :
    AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (Δ[0] : SSet.{0}) := by
  intro K _ d
  let pt : IsTerminal (Δ[0] : SSet.{0}) :=
    IsTerminal.ofUniqueHom (fun _ ↦ SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (fun _ _ ↦ by ext)
  let q : simplicialRightCone K ⟶ Δ[0] := pt.from _
  refine ⟨q, pt.hom_ext _ _, ?_⟩
  rw [isColimitDiagram_iff_trivialKanFibrations_coneRestriction, trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B j _
  refine ⟨fun {a b} sq ↦ ?_⟩
  let l : simplicialJoin (simplicialRightCone K) B ⟶ Δ[0] := pt.from _
  let l' := (simplicialUndercategoryHomEquiv q B).symm ⟨l, pt.hom_ext _ _⟩
  refine ⟨⟨l', ?_, ?_⟩⟩
  · apply (simplicialUndercategoryHomEquiv q A).injective
    exact Subtype.ext (pt.hom_ext _ _)
  · apply (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ q) B).injective
    exact Subtype.ext (pt.hom_ext _ _)

private abbrev twoPoints : SSet.{0} := (Δ[0] : SSet.{0}) ⨿ Δ[0]

private theorem isKappaSmall_initial_aleph0 :
    IsKappaSmall (⊥_ SSet.{0}) Cardinal.aleph0.{0} := by
  let v : ⊥_ SSet.{0} ⟶ (Functor.const _).obj PEmpty.{1} := initial.to _
  have : IsEmpty (⊥_ SSet.{0}).N := ⟨fun s ↦ (v.app (op ⦋s.dim⦌) s.simplex).elim⟩
  exact hasCardinalLT_of_finite _ _ le_rfl

private theorem not_isColimitDiagram_empty_twoPoints
    (q : simplicialRightCone (⊥_ SSet.{0}) ⟶ twoPoints) : ¬ IsColimitDiagram q := by
  intro hq
  let c₀ : (Δ[0] : SSet.{0}) ⟶ nerve (Discrete Bool) := SSet.const (nerveEquiv.symm ⟨false⟩)
  let c₁ : (Δ[0] : SSet.{0}) ⟶ nerve (Discrete Bool) := SSet.const (nerveEquiv.symm ⟨true⟩)
  let χ : twoPoints ⟶ nerve (Discrete Bool) := coprod.desc c₀ c₁
  have hInit : LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ q))
      ((simplicialUndercategoryVertexEquiv _).symm ⟨q, rfl⟩) := hq
  let vL : twoPoints _⦋0⦌ :=
    (coprod.inl : (Δ[0] : SSet.{0}) ⟶ twoPoints).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let vR : twoPoints _⦋0⦌ :=
    (coprod.inr : (Δ[0] : SSet.{0}) ⟶ twoPoints).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let a : twoPoints _⦋0⦌ := q.app (op ⦋0⦌)
    ((simplicialJoinInr (⊥_ SSet.{0}) Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hEdgeTo (v : twoPoints _⦋0⦌) :
      ∃ e : twoPoints _⦋1⦌, twoPoints.δ 1 e = a ∧ twoPoints.δ 0 e = v := by
    let isoL := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{0})) (Δ[0] : SSet.{0})
    let qv : simplicialRightCone (⊥_ SSet.{0}) ⟶ twoPoints := isoL.inv ≫ SSet.const v
    let y := (simplicialUndercategoryVertexEquiv (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ q)).symm
      ⟨qv, initialIsInitial.hom_ext _ _⟩
    obtain ⟨e, he1, he0⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hInit y
    let e' := (simplicialUndercategoryProjection _).app (op ⦋1⦌) e
    refine ⟨e', ?_, ?_⟩
    · have hn := (ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        ((simplicialUndercategoryProjection _).naturality (SimplexCategory.δ (1 : Fin 2)).op) e).symm
      change twoPoints.δ 1 e' = (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((simplicialUndercategory _).δ 1 e) at hn
      rw [hn, he1, simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
        simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      change q.app (op ⦋0⦌) ((simplicialJoinInr (⊥_ SSet.{0}) Δ[0]).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = a
      have h0 : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
      rw [h0]
    · have hn := (ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        ((simplicialUndercategoryProjection _).naturality (SimplexCategory.δ (0 : Fin 2)).op) e).symm
      change twoPoints.δ 0 e' = (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((simplicialUndercategory _).δ 0 e) at hn
      rw [hn, he0]
      dsimp only [y]
      rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
        simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      change SSet.yonedaEquiv
        ((simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫ isoL.inv) ≫ SSet.const v) = v
      have hId : simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫ isoL.inv = 𝟙 (Δ[0] : SSet.{0}) := by ext
      rw [hId, Category.id_comp]
      change twoPoints.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext t; fin_cases t; rfl,
        op_id, CategoryTheory.Functor.map_id]
      rfl
  obtain ⟨eL, hL1, hL0⟩ := hEdgeTo vL
  obtain ⟨eR, hR1, hR0⟩ := hEdgeTo vR
  have hBool : (χ.app (op ⦋0⦌) a).obj 0 = ⟨false⟩ ∨ (χ.app (op ⦋0⦌) a).obj 0 = ⟨true⟩ := by
    cases h : ((χ.app (op ⦋0⦌) a).obj 0).as
    · exact Or.inl (Discrete.ext h)
    · exact Or.inr (Discrete.ext h)
  rcases hBool with hF | hT
  · let e : (nerve (Discrete Bool)) _⦋1⦌ := χ.app (op ⦋1⦌) eR
    have he1 : (nerve (Discrete Bool)).δ 1 e = χ.app (op ⦋0⦌) a := by
      have hn := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        (χ.naturality (SimplexCategory.δ (1 : Fin 2)).op) eR
      change χ.app (op ⦋0⦌) (twoPoints.δ 1 eR) = (nerve (Discrete Bool)).δ 1 e at hn
      rw [← hn, hR1]
    have he0 : (nerve (Discrete Bool)).δ 0 e = nerveEquiv.symm ⟨true⟩ := by
      have hn := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        (χ.naturality (SimplexCategory.δ (0 : Fin 2)).op) eR
      change χ.app (op ⦋0⦌) (twoPoints.δ 0 eR) = (nerve (Discrete Bool)).δ 0 e at hn
      have hr := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        (NatTrans.congr_app (coprod.inr_desc c₀ c₁) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
      change χ.app (op ⦋0⦌) vR = nerveEquiv.symm ⟨true⟩ at hr
      rw [← hn, hR0, hr]
    have h0 : e.obj 0 = ⟨false⟩ :=
      (congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ z.obj 0) he1).trans hF
    have h1 : e.obj 1 = ⟨true⟩ :=
      congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ z.obj 0) he0
    have hEq := Discrete.eq_of_hom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    rw [h0, h1] at hEq
    exact Bool.false_ne_true hEq
  · let e : (nerve (Discrete Bool)) _⦋1⦌ := χ.app (op ⦋1⦌) eL
    have he1 : (nerve (Discrete Bool)).δ 1 e = χ.app (op ⦋0⦌) a := by
      have hn := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        (χ.naturality (SimplexCategory.δ (1 : Fin 2)).op) eL
      change χ.app (op ⦋0⦌) (twoPoints.δ 1 eL) = (nerve (Discrete Bool)).δ 1 e at hn
      rw [← hn, hL1]
    have he0 : (nerve (Discrete Bool)).δ 0 e = nerveEquiv.symm ⟨false⟩ := by
      have hn := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        (χ.naturality (SimplexCategory.δ (0 : Fin 2)).op) eL
      change χ.app (op ⦋0⦌) (twoPoints.δ 0 eL) = (nerve (Discrete Bool)).δ 0 e at hn
      have hl := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        (NatTrans.congr_app (coprod.inl_desc c₀ c₁) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
      change χ.app (op ⦋0⦌) vL = nerveEquiv.symm ⟨false⟩ at hl
      rw [← hn, hL0, hl]
    have h0 : e.obj 0 = ⟨true⟩ :=
      (congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ z.obj 0) he1).trans hT
    have h1 : e.obj 1 = ⟨false⟩ :=
      congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ z.obj 0) he0
    have hEq := Discrete.eq_of_hom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    rw [h0, h1] at hEq
    exact Bool.false_ne_true hEq.symm

/-- Negative control: `Δ[0]` admits all finite colimits, yet its non-filtered coproduct
`Δ[0] ⨿ Δ[0]` fails to have finite colimits and `coprod.inl : Δ[0] ⟶ Δ[0] ⨿ Δ[0]` fails to
preserve finite colimits. -/
example :
    AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (Δ[0] : SSet.{0}) ∧
    ¬ AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) twoPoints ∧
    ¬ PreservesColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0})
      (coprod.inl : (Δ[0] : SSet.{0}) ⟶ twoPoints) := by
  refine ⟨admitsFiniteColimits_pt, fun hAdmit ↦ ?_, fun hPres ↦ ?_⟩
  · obtain ⟨q, _, hq⟩ := hAdmit isKappaSmall_initial_aleph0 (initial.to twoPoints)
    exact not_isColimitDiagram_empty_twoPoints q hq
  · obtain ⟨q, _, hq⟩ := admitsFiniteColimits_pt isKappaSmall_initial_aleph0 (initial.to Δ[0])
    exact not_isColimitDiagram_empty_twoPoints (q ≫ coprod.inl)
      (hPres isKappaSmall_initial_aleph0 q hq)

end

end HigherToposTheory.Examples.KappaRightExactFilteredColimits
