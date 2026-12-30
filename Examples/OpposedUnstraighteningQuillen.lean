module

import HigherToposTheory.Chapter3.RelativeNerveStraighteningEquivalence

/-!
# Moving example for HTT Remark 3.2.5.1 (opposed unstraightening)

Consider the walking arrow `Fin 2` (`0 → 1`) and the arrow-indexed marked diagram
`diagram : Fin 2 ⥤ MarkedSSet.{0}` sending `0` to the point `(Δ[0])♭` and `1` to the minimally
marked nerve `(N(WalkingFork))♭` of the walking fork `0 → 1 ⇉ 2`, via the vertex `0`.

We verify through ordinary public imports:
1. `WalkingFork` is acyclic with no non-identity isomorphisms, so `diagram` is projectively fibrant
   (every value is a quasicategory whose equivalences are precisely its degenerate edges).
2. Before unstraightening, `ordinaryOppositeMarkedPresheafFunctor (Fin 2)` opposes the value at `1`
   from `N(WalkingFork)` to `N(WalkingFork)ᵒᵖ`. Because `N(WalkingFork)` has no cofork
   `a ⇉ b → c` whereas `N(WalkingFork)ᵒᵖ` does (`2 ⇉ 1 → 0`), the opposed value is genuinely not
   isomorphic to the original value.
3. The opposed unstraightening functor `unstraighteningDiagram` (`F ↦ (Un⁺_φ(Fᵒᵖ))ᵒᵖ`) returns to
   the original walking arrow base `N(Fin 2)`, with its opposite over `N(Fin 2)` canonically
   isomorphic to `Un⁺_φ(diagramᵒᵖ)` over `N(Fin 2)ᵒᵖ` (`unstraighteningDiagramOppositeIso`) and its
   total marked simplicial set canonically isomorphic to `(Un⁺_φ(diagramᵒᵖ))ᵒᵖ`
   (`unstraighteningDiagramLeftIso`).
4. By `exists_straighteningDiagramQuillenAdjunction (Fin 2)`, `unstraighteningDiagram` is right
   Quillen from the projective model structure on `Fin 2 ⥤ MarkedSSet.{0}` to the coCartesian model
   structure on `MarkedSSetOver (nerve (Fin 2))`.
5. The natural comparison `relativeNerveToUnstraighteningDiagram.app diagram` from the marked
   relative nerve to `unstraighteningDiagram.obj diagram` is a coCartesian equivalence over the
   original walking arrow `N(Fin 2)`, carrying a marked moving edge over `0 → 1` to a marked edge
   over `0 → 1` in `unstraighteningDiagram.obj diagram`.
-/

open CategoryTheory HomotopicalAlgebra Opposite SSet
open scoped Simplicial

namespace OpposedUnstraighteningQuillenExamples

/-- The objects of the walking fork `0 → 1 ⇉ 2`. -/
private inductive WalkingFork : Type where
  | zero
  | one
  | two
  deriving DecidableEq

/-- The morphisms of the walking fork `0 → 1 ⇉ 2` (with `stem ≫ top = stem ≫ bot = comp`). -/
private inductive WalkingForkHom : WalkingFork → WalkingFork → Type where
| id (x : WalkingFork) : WalkingForkHom x x
| stem : WalkingForkHom .zero .one
| top : WalkingForkHom .one .two
| bot : WalkingForkHom .one .two
| comp : WalkingForkHom .zero .two

private def WalkingForkHom.compose :
    {x y z : WalkingFork} → WalkingForkHom x y → WalkingForkHom y z → WalkingForkHom x z
| _, _, _, .id _, g => g
| _, _, _, f, .id _ => f
| _, _, _, .stem, .top => .comp
| _, _, _, .stem, .bot => .comp

private instance : SmallCategory WalkingFork where
  Hom := WalkingForkHom
  id := WalkingForkHom.id
  comp := WalkingForkHom.compose
  id_comp {_ _} f := by cases f <;> rfl
  comp_id {_ _} f := by cases f <;> rfl
  assoc {_ _ _ _} f g h := by cases f <;> cases g <;> cases h <;> rfl

open HigherToposTheory HigherToposTheory.RelativeNerve

noncomputable section

/-- The walking arrow `0 → 1` as a 1-simplex of `N(Fin 2)`. -/
private abbrev baseArrow : (nerve (Fin 2)) _⦋1⦌ :=
  𝟭 (Fin 2)

/-- The vertex `zero` of `N(WalkingFork)` as a simplicial map from `Δ[0]`. -/
private def forkZeroMap : (Δ[0] : SSet.{0}) ⟶ nerve WalkingFork :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ WalkingFork.zero)

/-- The arrow-indexed marked diagram `(Δ[0])♭ ⟶ (N(WalkingFork))♭` picking out `zero`. -/
private def diagram : Fin 2 ⥤ MarkedSSet.{0} :=
  ComposableArrows.mk₁ (MarkedSSet.flat.map forkZeroMap)

private theorem diagram_obj_quasicategory (i : Fin 2) : (diagram.obj i).obj.Quasicategory := by
  fin_cases i
  · exact inferInstanceAs (Δ[0] : SSet.{0}).Quasicategory
  · exact inferInstanceAs (nerve WalkingFork).Quasicategory

private theorem invStruct_of_const {X : SSet.{0}} (x : X _⦋0⦌) :
    Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{0}) ⟶ X))).InvStruct :=
  ⟨(SSet.Edge.InvStruct.invStructId x).ofEq (by
    rw [SSet.Edge.id_edge, SSet.Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const])⟩

private theorem walkingFork_eq_id_of_hom_symm {x y : WalkingFork}
    (f : WalkingForkHom x y) (g : WalkingForkHom y x) :
    ∃ h : x = y, f = eqToHom h := by
  cases f <;> cases g
  exact ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem diagram_marked_iff_invStruct (i : Fin 2)
    (e : (Δ[1] : SSet.{0}) ⟶ (diagram.obj i).obj) :
    e ∈ (diagram.obj i).marked ↔
      Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  fin_cases i
  · have hconst : e = SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    subst hconst
    exact ⟨fun _ ↦ invStruct_of_const _, fun _ ↦ ⟨_, rfl⟩⟩
  · constructor
    · rintro ⟨x, rfl⟩
      exact invStruct_of_const x
    · rintro ⟨inv⟩
      let σ : ComposableArrows WalkingFork 1 := SSet.yonedaEquiv e
      let τ : ComposableArrows WalkingFork 1 := inv.inv.edge
      have hsrc : τ.obj 0 = σ.obj 1 :=
        congrArg (fun v : ComposableArrows WalkingFork 0 ↦ v.obj 0) inv.inv.src_eq
      have htgt : τ.obj 1 = σ.obj 0 :=
        congrArg (fun v : ComposableArrows WalkingFork 0 ↦ v.obj 0) inv.inv.tgt_eq
      let f : σ.obj 0 ⟶ σ.obj 1 := σ.hom
      let g : σ.obj 1 ⟶ σ.obj 0 := eqToHom hsrc.symm ≫ τ.hom ≫ eqToHom htgt
      obtain ⟨hxy, hf⟩ := walkingFork_eq_id_of_hom_symm f g
      let v : (nerve WalkingFork) _⦋0⦌ := ComposableArrows.mk₀ (σ.obj 0)
      refine ⟨v, ?_⟩
      apply SSet.yonedaEquiv.injective
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
      change ((nerve WalkingFork).σ 0 v : ComposableArrows WalkingFork 1) = σ
      apply ComposableArrows.ext₁
        (show ((nerve WalkingFork).σ 0 v : ComposableArrows WalkingFork 1).left = σ.left from rfl)
        hxy
      change 𝟙 (σ.obj 0) = eqToHom rfl ≫ σ.hom ≫ eqToHom hxy.symm
      rw [show σ.hom = eqToHom hxy from hf]
      simp
      rfl

/-- A simplicial set contains a cofork `a ⇉ b → c` with `a ≠ b`, `b ≠ c`, and two distinct edges
from `a` to `b`. -/
private def HasCofork (X : SSet.{0}) : Prop :=
  ∃ (a b c : X _⦋0⦌) (e₁ e₂ h : (Δ[1] : SSet.{0}) ⟶ X),
    a ≠ b ∧ b ≠ c ∧ e₁ ≠ e₂ ∧
    stdSimplex.δ 1 ≫ e₁ = SSet.yonedaEquiv.symm a ∧
    stdSimplex.δ 0 ≫ e₁ = SSet.yonedaEquiv.symm b ∧
    stdSimplex.δ 1 ≫ e₂ = SSet.yonedaEquiv.symm a ∧
    stdSimplex.δ 0 ≫ e₂ = SSet.yonedaEquiv.symm b ∧
    stdSimplex.δ 1 ≫ h = SSet.yonedaEquiv.symm b ∧
    stdSimplex.δ 0 ≫ h = SSet.yonedaEquiv.symm c

private theorem HasCofork.of_iso {X Y : SSet.{0}} (e : X ≅ Y) (hX : HasCofork X) :
    HasCofork Y := by
  obtain ⟨a, b, c, e₁, e₂, h, hab, hbc, he, ha₁, hb₁, ha₂, hb₂, hb₃, hc₃⟩ := hX
  refine ⟨e.hom.app (op ⦋0⦌) a, e.hom.app (op ⦋0⦌) b, e.hom.app (op ⦋0⦌) c,
    e₁ ≫ e.hom, e₂ ≫ e.hom, h ≫ e.hom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq
    exact hab (by
      have := congrArg (e.inv.app (op ⦋0⦌)) hEq
      simpa using this)
  · intro hEq
    exact hbc (by
      have := congrArg (e.inv.app (op ⦋0⦌)) hEq
      simpa using this)
  · intro hEq
    exact he ((cancel_mono e.hom).1 hEq)
  · rw [← Category.assoc, ha₁, ← SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, hb₁, ← SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, ha₂, ← SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, hb₂, ← SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, hb₃, ← SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, hc₃, ← SSet.yonedaEquiv_symm_comp]

private theorem nerve_edge_endpoints (e : (Δ[1] : SSet.{0}) ⟶ nerve WalkingFork)
    (v : (nerve WalkingFork) _⦋0⦌) :
    (stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm v →
      (SSet.yonedaEquiv e : ComposableArrows WalkingFork 1).obj 0 = v.obj 0) ∧
    (stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm v →
      (SSet.yonedaEquiv e : ComposableArrows WalkingFork 1).obj 1 = v.obj 0) := by
  constructor
  · intro h
    have h' := congrArg (fun g ↦ (SSet.yonedaEquiv g : ComposableArrows WalkingFork 0).obj 0) h
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h'
    exact h'
  · intro h
    have h' := congrArg (fun g ↦ (SSet.yonedaEquiv g : ComposableArrows WalkingFork 0).obj 0) h
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h'
    exact h'

private theorem not_walkingFork_cofork {a b c : WalkingFork}
    (f₁ f₂ : WalkingForkHom a b) (g : WalkingForkHom b c) (hf : f₁ ≠ f₂) (hbc : b ≠ c) : False := by
  cases f₁ <;> cases f₂ <;> cases g
  · exact hf rfl
  · exact hf rfl
  · exact hf rfl
  · exact hf rfl
  · exact hf rfl
  · exact hf rfl
  · exact hf rfl
  · exact hf rfl
  · exact hf rfl
  · exact hbc rfl
  · exact hbc rfl
  · exact hf rfl
  · exact hf rfl

/-- `N(WalkingFork)` has no cofork `a ⇉ b → c`: its only parallel pair lands at `two`, which has
no non-identity outgoing arrow. -/
private theorem not_hasCofork_nerve_walkingFork : ¬ HasCofork (nerve WalkingFork) := by
  rintro ⟨a, b, c, e₁, e₂, h, -, hbc, he, ha₁, hb₁, ha₂, hb₂, hb₃, hc₃⟩
  let σ₁ : ComposableArrows WalkingFork 1 := SSet.yonedaEquiv e₁
  let σ₂ : ComposableArrows WalkingFork 1 := SSet.yonedaEquiv e₂
  let τ : ComposableArrows WalkingFork 1 := SSet.yonedaEquiv h
  have h10 : σ₁.obj 0 = a.obj 0 := (nerve_edge_endpoints e₁ a).1 ha₁
  have h11 : σ₁.obj 1 = b.obj 0 := (nerve_edge_endpoints e₁ b).2 hb₁
  have h20 : σ₂.obj 0 = a.obj 0 := (nerve_edge_endpoints e₂ a).1 ha₂
  have h21 : σ₂.obj 1 = b.obj 0 := (nerve_edge_endpoints e₂ b).2 hb₂
  have ht0 : τ.obj 0 = b.obj 0 := (nerve_edge_endpoints h b).1 hb₃
  have ht1 : τ.obj 1 = c.obj 0 := (nerve_edge_endpoints h c).2 hc₃
  have hbc' : b.obj 0 ≠ c.obj 0 := fun hEq ↦ hbc (ComposableArrows.ext₀ hEq)
  let f₁ : WalkingForkHom (a.obj 0) (b.obj 0) := eqToHom h10.symm ≫ σ₁.hom ≫ eqToHom h11
  let f₂ : WalkingForkHom (a.obj 0) (b.obj 0) := eqToHom h20.symm ≫ σ₂.hom ≫ eqToHom h21
  let g : WalkingForkHom (b.obj 0) (c.obj 0) := eqToHom ht0.symm ≫ τ.hom ≫ eqToHom ht1
  have hf12 : f₁ ≠ f₂ := fun hEq ↦ he (SSet.yonedaEquiv.injective (by
    apply ComposableArrows.ext₁ (h10.trans h20.symm) (h11.trans h21.symm)
    have h' := congrArg (fun u ↦ eqToHom h10 ≫ u ≫ eqToHom h11.symm) hEq
    simpa [f₁, f₂, Category.assoc] using h'))
  exact not_walkingFork_cofork f₁ f₂ g hf12 hbc'

/-- Opposing a 1-simplex of `N(WalkingFork)` gives an edge of `N(WalkingFork)ᵒᵖ` with reversed
endpoints. -/
private def opForkEdge {x y : WalkingFork} (f : x ⟶ y) :
    (Δ[1] : SSet.{0}) ⟶ (nerve WalkingFork).op :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ComposableArrows.mk₁ f))

private theorem opForkEdge_endpoints {x y : WalkingFork} (f : x ⟶ y) :
    stdSimplex.δ 1 ≫ opForkEdge f =
        SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ComposableArrows.mk₀ y)) ∧
      stdSimplex.δ 0 ≫ opForkEdge f =
        SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ComposableArrows.mk₀ x)) := by
  constructor
  · apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, opForkEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply ComposableArrows.ext₀
    rfl
  · apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, opForkEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply ComposableArrows.ext₀
    rfl

private def isTopHom : {x y : WalkingFork} → WalkingForkHom x y → Bool
| _, _, .top => true
| _, _, _ => false

/-- `N(WalkingFork)ᵒᵖ` contains the cofork `two ⇉ one → zero`. -/
private theorem hasCofork_nerve_walkingFork_op : HasCofork (nerve WalkingFork).op := by
  refine ⟨SSet.opObjEquiv.symm (ComposableArrows.mk₀ WalkingFork.two),
    SSet.opObjEquiv.symm (ComposableArrows.mk₀ WalkingFork.one),
    SSet.opObjEquiv.symm (ComposableArrows.mk₀ WalkingFork.zero),
    opForkEdge WalkingForkHom.top, opForkEdge WalkingForkHom.bot, opForkEdge WalkingForkHom.stem,
    ?_, ?_, ?_,
    (opForkEdge_endpoints WalkingForkHom.top).1, (opForkEdge_endpoints WalkingForkHom.top).2,
    (opForkEdge_endpoints WalkingForkHom.bot).1, (opForkEdge_endpoints WalkingForkHom.bot).2,
    (opForkEdge_endpoints WalkingForkHom.stem).1, (opForkEdge_endpoints WalkingForkHom.stem).2⟩
  · intro hEq
    have h := congrArg (fun v : ComposableArrows WalkingFork 0 ↦ v.obj 0)
      (SSet.opObjEquiv.symm.injective hEq)
    exact absurd h (by decide)
  · intro hEq
    have h := congrArg (fun v : ComposableArrows WalkingFork 0 ↦ v.obj 0)
      (SSet.opObjEquiv.symm.injective hEq)
    exact absurd h (by decide)
  · intro hEq
    have h := SSet.opObjEquiv.symm.injective (SSet.yonedaEquiv.symm.injective hEq)
    have h' := congrArg (fun s : ComposableArrows WalkingFork 1 ↦ isTopHom s.hom) h
    exact absurd h' (by decide)

-- The value at `1` is genuinely opposed before unstraightening: `diagram.obj 1` is `N(WalkingFork)`,
-- whereas the input to `Un⁺_φ` at `op 1` is `N(WalkingFork)ᵒᵖ`, which is not isomorphic to it.
example :
    IsEmpty ((diagram.obj 1).obj ≅
      (((ordinaryOppositeMarkedPresheafFunctor (Fin 2)).obj diagram).value (op 1)).obj) :=
  ⟨fun e ↦ not_hasCofork_nerve_walkingFork (hasCofork_nerve_walkingFork_op.of_iso e.symm)⟩

private def markedEdgeValue (j : Fin 2) :
    (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j)
    (𝟙 (Δ[0] : SSet.{0}))
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact stdSimplex.σ (0 : Fin 1) ≫ forkZeroMap) j

set_option backward.isDefEq.respectTransparency false in
private def movingMarkedSimplex : Simplex (diagram ⋙ MarkedSSet.forget) 1 where
  base := baseArrow
  value := markedEdgeValue
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hmap : SSet.stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) := stdSimplex.map_id _
      have hF : (diagram ⋙ MarkedSSet.forget).map (𝟙 i) = 𝟙 _ :=
        (diagram ⋙ MarkedSSet.forget).map_id i
      rw [hin, hmap, Category.id_comp, hId, hF]
      exact (Category.comp_id (markedEdgeValue i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := j.isLt
        omega
      subst i
      subst j
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫
          (stdSimplex.σ (0 : Fin 1) ≫ forkZeroMap) =
        𝟙 (Δ[0] : SSet.{0}) ≫ forkZeroMap
      rw [Category.id_comp, ← Category.assoc]
      have hcomp : stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫
          stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{0}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hcomp, Category.id_comp]

/-- A moving marked edge in `markedRelativeNerveFunctor.obj diagram` lying over the non-degenerate
arrow `0 → 1` of the original base `N(Fin 2)`. -/
private def movingMarkedEdge :
    (Δ[1] : SSet.{0}) ⟶ relativeNerve (diagram ⋙ MarkedSSet.forget) :=
  SSet.yonedaEquiv.symm movingMarkedSimplex

private def unmarkedEdgeValue (j : Fin 2) :
    (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j)
    (𝟙 (Δ[0] : SSet.{0}))
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact SSet.yonedaEquiv.symm (ComposableArrows.mk₁ WalkingForkHom.stem)) j

set_option backward.isDefEq.respectTransparency false in
private def movingUnmarkedSimplex : Simplex (diagram ⋙ MarkedSSet.forget) 1 where
  base := baseArrow
  value := unmarkedEdgeValue
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hmap : SSet.stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) := stdSimplex.map_id _
      have hF : (diagram ⋙ MarkedSSet.forget).map (𝟙 i) = 𝟙 _ :=
        (diagram ⋙ MarkedSSet.forget).map_id i
      rw [hin, hmap, Category.id_comp, hId, hF]
      exact (Category.comp_id (unmarkedEdgeValue i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := j.isLt
        omega
      subst i
      subst j
      let stemSimplex : (nerve WalkingFork) _⦋1⦌ := ComposableArrows.mk₁ WalkingForkHom.stem
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫
          SSet.yonedaEquiv.symm stemSimplex =
        𝟙 (Δ[0] : SSet.{0}) ≫ forkZeroMap
      rw [Category.id_comp]
      have hpre : stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) =
          stdSimplex.δ (1 : Fin 2) := by
        congr 1
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        fin_cases k
        rfl
      rw [hpre]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, forkZeroMap, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      apply ComposableArrows.ext₀
      rfl

/-- A moving unmarked edge in `markedRelativeNerveFunctor.obj diagram` lying over `0 → 1`, ending
along `stem : zero → one` inside `N(WalkingFork)`. -/
private def movingUnmarkedEdge :
    (Δ[1] : SSet.{0}) ⟶ relativeNerve (diagram ⋙ MarkedSSet.forget) :=
  SSet.yonedaEquiv.symm movingUnmarkedSimplex

set_option backward.isDefEq.respectTransparency false in
private theorem movingMarkedEdge_mem :
    movingMarkedEdge ∈ (markedRelativeNerve diagram).marked := by
  rw [mem_markedRelativeNerve_iff]
  let v : (nerve WalkingFork) _⦋0⦌ := ComposableArrows.mk₀ WalkingFork.zero
  refine ⟨v, ?_⟩
  change (SSet.const v : (Δ[1] : SSet.{0}) ⟶ nerve WalkingFork) =
    stdSimplex.σ (0 : Fin 1) ≫ forkZeroMap
  apply SSet.yonedaEquiv.injective
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_σ_comp, forkZeroMap, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem movingMarkedEdge_base :
    movingMarkedEdge ≫ (markedRelativeNerveFunctor.obj diagram).hom.hom =
      SSet.yonedaEquiv.symm baseArrow := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (movingMarkedEdge ≫ (markedRelativeNerveProjection diagram).hom) = _
  rw [markedRelativeNerveProjection_edge diagram movingMarkedEdge, movingMarkedEdge,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
-- The moving marked edge is marked, the moving unmarked edge is not, and both lie over the original
-- walking arrow `0 → 1` in `N(Fin 2)`.
example :
    movingMarkedEdge ∈ (markedRelativeNerve diagram).marked ∧
      movingUnmarkedEdge ∉ (markedRelativeNerve diagram).marked ∧
      movingMarkedEdge ≫ (markedRelativeNerveFunctor.obj diagram).hom.hom =
        SSet.yonedaEquiv.symm baseArrow := by
  refine ⟨movingMarkedEdge_mem, ?_, movingMarkedEdge_base⟩
  rw [mem_markedRelativeNerve_iff]
  rintro ⟨v, hv⟩
  have h : SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{0}) ⟶ nerve WalkingFork) =
      ComposableArrows.mk₁ WalkingForkHom.stem :=
    (congrArg SSet.yonedaEquiv hv).trans (by
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (show (nerve WalkingFork) _⦋1⦌ from ComposableArrows.mk₁ WalkingForkHom.stem)) = _
      exact Equiv.apply_symm_apply _ _)
  have h0 : v.obj 0 = WalkingFork.zero :=
    congrArg (fun s : ComposableArrows WalkingFork 1 ↦ s.obj 0) h
  have h1 : v.obj 0 = WalkingFork.one :=
    congrArg (fun s : ComposableArrows WalkingFork 1 ↦ s.obj 1) h
  exact absurd (h0.symm.trans h1) (by decide)

set_option backward.isDefEq.respectTransparency false in
-- HTT Remark 3.2.5.1 end-to-end on the walking arrow `Fin 2`:
-- 1. The opposed unstraightening functor `unstraighteningDiagram` is right Quillen from the
--    projective model on `Fin 2 ⥤ MarkedSSet` to the coCartesian model on `MarkedSSetOver (N(Fin 2))`.
-- 2. Its opposite over `N(Fin 2)` is canonically isomorphic to `Un⁺_φ(diagramᵒᵖ)` over `N(Fin 2)ᵒᵖ`,
--    and its total marked simplicial set is canonically isomorphic to `(Un⁺_φ(diagramᵒᵖ))ᵒᵖ`.
-- 3. At the projectively fibrant moving diagram `diagram`, the comparison from the marked relative
--    nerve to `unstraighteningDiagram.obj diagram` is a coCartesian equivalence over `N(Fin 2)`,
--    sending `movingMarkedEdge` to a marked edge of `unstraighteningDiagram.obj diagram` lying over
--    the original walking arrow `0 → 1`.
example :
    ∃ (M : ModelCategory (MarkedSSetOver (nerve (Fin 2))))
      (P : ModelCategory (Fin 2 ⥤ MarkedSSet.{0})), letI := M; letI := P
      IsQuillenAdjunction (straighteningDiagramAdjunction (C := Fin 2)) ∧
      Nonempty ((MarkedSSet.oppositeOver (nerve (Fin 2))).obj
          (unstraighteningDiagram.obj diagram) ≅
        (coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation (Fin 2))).obj
          ((ordinaryOppositeMarkedPresheafFunctor (Fin 2)).obj diagram)) ∧
      Nonempty ((unstraighteningDiagram.obj diagram).left ≅
        ((coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation (Fin 2))).obj
          ((ordinaryOppositeMarkedPresheafFunctor (Fin 2)).obj diagram)).left.op) ∧
      MarkedSSet.cocartesianEquivalences (nerve (Fin 2))
        (relativeNerveToUnstraighteningDiagram.app diagram) ∧
      movingMarkedEdge ≫ (relativeNerveToUnstraighteningDiagram.app diagram).left.hom ∈
        (unstraighteningDiagram.obj diagram).left.marked ∧
      (movingMarkedEdge ≫ (relativeNerveToUnstraighteningDiagram.app diagram).left.hom) ≫
        (unstraighteningDiagram.obj diagram).hom.hom = SSet.yonedaEquiv.symm baseArrow := by
  obtain ⟨M, P, -, -, -, -, -, -, hQ⟩ := exists_straighteningDiagramQuillenAdjunction (Fin 2)
  let : ModelCategory (MarkedSSetOver (nerve (Fin 2))) := M
  let : ModelCategory (Fin 2 ⥤ MarkedSSet.{0}) := P
  refine ⟨M, P, hQ,
    ⟨unstraighteningDiagramOppositeIso.app diagram⟩,
    ⟨unstraighteningDiagramLeftIso diagram⟩,
    relativeNerveToUnstraighteningDiagram_cocartesianEquivalence diagram
      diagram_obj_quasicategory diagram_marked_iff_invStruct,
    (relativeNerveToUnstraighteningDiagram.app diagram).left.map_mem movingMarkedEdge_mem, ?_⟩
  rw [Category.assoc]
  have hw := congrArg MarkedSSet.Hom.hom (Over.w (relativeNerveToUnstraighteningDiagram.app diagram))
  exact (congrArg (movingMarkedEdge ≫ ·) hw).trans movingMarkedEdge_base

end

end OpposedUnstraighteningQuillenExamples
