module

import HigherToposTheory.Chapter4.PushoutPasting

/-!
# Concrete Examples and Negative Controls for HTT Lemma 4.4.2.1

This module exercises `HigherToposTheory.Chapter4.PushoutPasting` on concrete diagrams in the
nerve `N(Fin 2)` of the 2-element poset `0 ≤ 1`, including:
- positive pushout pasting and pullback pasting witnesses (`isPushoutSquare_right_iff_outer_of_left`
  and `isPullbackSquare_left_iff_outer_of_right`);
- genuine negative controls showing that the left-pushout hypothesis in pushout pasting and the
  right-pullback hypothesis in pullback pasting are non-vacuous and cannot be omitted;
- direct witnesses for `isInitial_iff_of_trivialKanFibrations`,
  `isColimitDiagram_iff_trivialKanFibrations_restrict`, and
  `isPullbackSquare_iff_isPushoutSquare_op`.

Run with `lake env lean -DwarningAsError=true Examples/PushoutPasting.lean` after building the Book.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary boundaryFirstVertex)
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u

namespace HigherToposTheory.Examples.PushoutPasting

noncomputable section

/-- The 2-element poset `0 ≤ 1` lifted to `Type u`. -/
abbrev TwoPoset : Type u := ULift.{u} (Fin 2)

/-- The ∞-category `N(Fin 2)`. -/
abbrev Two : SSet.{u} := nerve TwoPoset.{u}

private instance : Two.{u}.Quasicategory := inferInstance

/-- Two simplicial maps into `Two` are equal iff they agree on 0-simplices. -/
private theorem two_hom_ext {X : SSet.{u}} {f g : X ⟶ Two.{u}}
    (h0 : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext d x k
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  have h0' := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
    (h0 (X.map ι.op x))
  exact congrArg Fin.val (hf.symm.trans (h0'.trans hg))

/-- Two simplicial maps from a join into `Two` are equal iff they agree on the vertices of both
factors. -/
private theorem two_join_hom_ext {K L : SSet.{u}} {f g : simplicialJoin K L ⟶ Two.{u}}
    (hL : ∀ x : K _⦋0⦌,
      (simplicialJoinInl K L ≫ f).app (op ⦋0⦌) x = (simplicialJoinInl K L ≫ g).app (op ⦋0⦌) x)
    (hR : ∀ y : L _⦋0⦌,
      (simplicialJoinInr K L ≫ f).app (op ⦋0⦌) y = (simplicialJoinInr K L ≫ g).app (op ⦋0⦌) y) :
    f = g := by
  apply two_hom_ext
  intro z
  rcases simplicialJoin_vertex_mem_range K L z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hL x
  · exact hR y

/-- Build a square `Δ[1] ⊗ Δ[1] ⟶ Two` from a monotone map `Fin 2 × Fin 2 → Fin 2`. -/
private def mkSquare (f : Fin 2 × Fin 2 → Fin 2)
    (hf : ∀ p q : Fin 2 × Fin 2, p ≤ q → f p ≤ f q) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
  squareIsoNerve.hom ≫ nerveMap
    { obj := fun p ↦ ⟨f p.down⟩
      map := fun {x y} h ↦ homOfLE (show (⟨f x.down⟩ : TwoPoset.{u}) ≤ ⟨f y.down⟩ from
        have hxy : x ≤ y := leOfHom h
        hf x.down y.down hxy) }

/-- Build a pasting diagram `Δ[2] ⊗ Δ[1] ⟶ Two` from a monotone map `Fin 3 × Fin 2 → Fin 2`. -/
private def mkPrism (f : Fin 3 × Fin 2 → Fin 2)
    (hf : ∀ p q : Fin 3 × Fin 2, p ≤ q → f p ≤ f q) :
    (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
  prismIsoNerve.hom ≫ nerveMap
    { obj := fun p ↦ ⟨f p.down⟩
      map := fun {x y} h ↦ homOfLE (show (⟨f x.down⟩ : TwoPoset.{u}) ≤ ⟨f y.down⟩ from
        have hxy : x ≤ y := leOfHom h
        hf x.down y.down hxy) }

/-- Vertex value `Fin 2` of a 0-simplex of `Two`. -/
private def twoVal (v : Two.{u} _⦋0⦌) : Fin 2 := (v.obj 0).down

private theorem nerveJoinIso_inl' (C D : Type u) [Category.{u} C] [Category.{u} D] :
    simplicialJoinInl (nerve C) (nerve D) ≫ (nerveJoinIso C D).inv =
      nerveMap (Join.inclLeft C D) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl C D

private theorem nerveJoinIso_inr' (C D : Type u) [Category.{u} C] [Category.{u} D] :
    simplicialJoinInr (nerve C) (nerve D) ≫ (nerveJoinIso C D).inv =
      nerveMap (Join.inclRight C D) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr C D

/-- Helper: `Δ[0] ≅ N(Discrete PUnit)`. -/
private def stdZeroIsoPUnit : (Δ[0] : SSet.{u}) ≅ nerve (Discrete PUnit.{u + 1}) :=
  stdSimplex.isoNerve 0 ≪≫
    { hom := nerveMap { obj := fun _ ↦ ⟨PUnit.unit⟩, map := fun _ ↦ 𝟙 _ }
      inv := nerveMap { obj := fun _ ↦ ⟨0⟩, map := fun _ ↦ 𝟙 _ }
      hom_inv_id := by ext d x; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      inv_hom_id := by ext d x }

/-- Every square in `Two` whose bottom-right vertex equals the join (`max`) of the off-diagonal
vertices is a pushout square. -/
private theorem isPushoutSquare_mkSquare (f : Fin 2 × Fin 2 → Fin 2)
    (hf : ∀ p q : Fin 2 × Fin 2, p ≤ q → f p ≤ f q)
    (hsup : f (1, 1) = max (f (1, 0)) (f (0, 1))) :
    IsPushoutSquare (mkSquare.{u} f hf) := by
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} := mkSquare f hf
  let diag : simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Two.{u} :=
    horn20RightConeIsoSquare.hom ≫ σ
  let p : (horn 2 (0 : Fin 3) : SSet.{u}) ⟶ Two.{u} := simplicialJoinInl _ _ ≫ diag
  let c : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨diag, rfl⟩
  rw [IsPushoutSquare, IsColimitDiagram, IsInfinityColimit, isInitial_iff_boundary]
  intro n g hg0
  let gm : simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (boundary (n + 1) : SSet.{u}) ⟶ Two.{u} :=
    (simplicialUndercategoryHomEquiv p (boundary (n + 1)) g).val
  have hgm_inl : simplicialJoinInl _ _ ≫ gm = p :=
    (simplicialUndercategoryHomEquiv p (boundary (n + 1)) g).property
  let vtx (k : Fin (n + 2)) : (boundary (n + 1) : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm k, by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.zero_lt_succ n)]; trivial⟩
  let val (k : Fin (n + 2)) : Fin 2 :=
    twoVal ((simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌) (vtx k))
  have hv0_eq : val 0 = f (1, 1) := by
    have hbfv : vtx 0 = boundaryFirstVertex n := Subtype.ext rfl
    have h0 : g.app (op ⦋0⦌) (vtx 0) = c := by rw [hbfv]; exact hg0
    have hcone : SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) (vtx 0)) =
        SSet.yonedaEquiv.symm (vtx 0) ≫ g := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hc_eq : SSet.yonedaEquiv.symm c =
        (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨diag, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply p ⟨diag, rfl⟩
    have hdiag : simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.yonedaEquiv.symm (vtx 0)) ≫ gm = diag := by
      have h1 := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv p Δ[0] u).val)
        (hcone.symm.trans ((congrArg SSet.yonedaEquiv.symm h0).trans hc_eq))
      simpa only [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply] using h1
    have hpt := congrArg (fun m ↦ twoVal ((simplicialJoinInr _ _ ≫ m).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))) hdiag
    have h1 : (simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.yonedaEquiv.symm (vtx 0)) ≫ gm).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌) (vtx 0) := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      change (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm (vtx 0)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      have hid : (SSet.yonedaEquiv.symm (vtx 0)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vtx 0 :=
        Equiv.apply_symm_apply SSet.yonedaEquiv (vtx 0)
      rw [hid]
    have h2 : twoVal ((simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) Δ[0] ≫ diag).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = f (1, 1) := by
      dsimp only [diag, σ, mkSquare]
      rw [← Category.assoc horn20RightConeIsoSquare.hom, ← Category.assoc (simplicialJoinInr _ _),
        horn20RightConeIsoSquare_hom_inr]
      rfl
    rw [h1, h2] at hpt
    exact hpt
  have hspan_le : ∀ (q : SpanPoset.{u}) (k : Fin (n + 2)), f q.down.1 ≤ val k := by
    intro q k
    let vk : Δ[0] ⟶ boundary (n + 1) := SSet.yonedaEquiv.symm (vtx k)
    let m : simplicialJoin (nerve SpanPoset.{u}) (nerve (Discrete PUnit.{u + 1})) ⟶ Two.{u} :=
      simplicialJoinBifunctor.map (horn20IsoNerveSpan.inv ×ₘ stdZeroIsoPUnit.inv ≫ vk) ≫ gm
    let eJoin : Δ[1] ⟶ nerve (Join SpanPoset.{u} (Discrete PUnit.{u + 1})) :=
      (stdSimplex.isoNerve 1).hom ≫ nerveMap
        { obj := fun t ↦ if t.down.val = 0 then .left q else .right ⟨PUnit.unit⟩
          map := fun {i j} hij ↦
            match i, j, (leOfHom hij : i ≤ j) with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => ULift.up (𝟙 _)
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => PUnit.unit
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h =>
              have h' : (1 : ℕ) ≤ 0 := h
              absurd h' (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => ULift.up (𝟙 _)
            | ⟨⟨_ + 2, hi⟩⟩, _, _ => absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _ => absurd hj (by omega)
          map_id := fun i ↦ by
            match i with
            | ⟨⟨0, _⟩⟩ => rfl
            | ⟨⟨1, _⟩⟩ => rfl
            | ⟨⟨_ + 2, hi⟩⟩ => exact absurd hi (by omega)
          map_comp := fun {i j l} f₁ f₂ ↦ by
            match i, j, l, f₁, f₂ with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₁, _ =>
              have hle := leOfHom f₁; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨_ + 2, hi⟩⟩, _, _, _, _ => exact absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _, _, _ => exact absurd hj (by omega)
            | _, _, ⟨⟨_ + 2, hl⟩⟩, _, _ => exact absurd hl (by omega) }
    let edge : Δ[1] ⟶ Two.{u} :=
      eJoin ≫ (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).hom ≫ m
    let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hle : (E.obj 0).down ≤ (E.obj 1).down :=
      show E.obj 0 ≤ E.obj 1 from leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    have hE0 : (E.obj 0).down = f q.down.1 := by
      have hnat := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he0 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (nerveMap (Join.inclLeft SpanPoset.{u} (Discrete PUnit.{u + 1}))).app (op ⦋0⦌)
            ((Functor.const _).obj q) := by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
        · fin_cases i; rfl
        · fin_cases i; fin_cases j; exact ULift.ext (Subsingleton.elim _ _)
      have h1 : nerveMap (Join.inclLeft SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
          (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).hom ≫ m =
          horn20IsoNerveSpan.inv ≫ p := by
        rw [← Category.assoc, ← nerveJoinIso_inl', Category.assoc (simplicialJoinInl _ _),
          Iso.inv_hom_id, Category.comp_id]
        dsimp only [m]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hgm_inl]
      have h2 : horn20IsoNerveSpan.inv ≫ p =
          nerveMap
            { obj := fun r : SpanPoset.{u} ↦ (⟨f r.down.1⟩ : TwoPoset.{u})
              map := fun {x y} h ↦ homOfLE (show (⟨f x.down.1⟩ : TwoPoset.{u}) ≤ ⟨f y.down.1⟩ from
                have hxy : x ≤ y := leOfHom h
                hf x.down.1 y.down.1 hxy) } := by
        dsimp only [p, diag, σ, mkSquare]
        rw [← Category.assoc horn20RightConeIsoSquare.hom, ← Category.assoc (simplicialJoinInl _ _),
          horn20RightConeIsoSquare_hom_inl, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
        rfl
      have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (horn20IsoNerveSpan.inv ≫ p).app (op ⦋0⦌) ((Functor.const _).obj q) := by
        dsimp only [edge]
        change ((nerveJoinIso _ _).hom ≫ m).app (op ⦋0⦌) (eJoin.app (op ⦋0⦌) _) = _
        rw [he0]
        exact ConcreteCategory.congr_hom (congrArg (fun t ↦ t.app (op ⦋0⦌)) h1) _
      rw [hpt, h2] at hnat
      exact hnat.symm
    have hE1 : (E.obj 1).down = val k := by
      have hnat := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he1 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (nerveMap (Join.inclRight SpanPoset.{u} (Discrete PUnit.{u + 1}))).app (op ⦋0⦌)
            ((Functor.const _).obj ⟨PUnit.unit⟩) := by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
        · fin_cases i; rfl
        · fin_cases i; fin_cases j; exact ULift.ext (Subsingleton.elim _ _)
      have h1 : nerveMap (Join.inclRight SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
          (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).hom ≫ m =
          stdZeroIsoPUnit.inv ≫ vk ≫ simplicialJoinInr _ _ ≫ gm := by
        rw [← Category.assoc, ← nerveJoinIso_inr', Category.assoc (simplicialJoinInr _ _),
          Iso.inv_hom_id, Category.comp_id]
        dsimp only [m]
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, Category.assoc]
      have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (nerveMap (Join.inclRight SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
            (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).hom ≫ m).app (op ⦋0⦌)
            ((Functor.const _).obj ⟨PUnit.unit⟩) := by
        dsimp only [edge]
        change ((nerveJoinIso _ _).hom ≫ m).app (op ⦋0⦌) (eJoin.app (op ⦋0⦌) _) = _
        rw [he1]; rfl
      rw [hpt, h1] at hnat
      have hvk : vk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vtx k :=
        Equiv.apply_symm_apply SSet.yonedaEquiv (vtx k)
      have hinv0 : stdZeroIsoPUnit.inv.app (op ⦋0⦌) ((Functor.const _).obj ⟨PUnit.unit⟩) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      change twoVal ((simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
        (vk.app (op ⦋0⦌) (stdZeroIsoPUnit.inv.app (op ⦋0⦌) ((Functor.const _).obj ⟨PUnit.unit⟩)))) =
        (E.obj 1).down at hnat
      rw [hinv0, hvk] at hnat
      exact hnat.symm
    rwa [hE0, hE1] at hle
  have hval_mono : ∀ i j : Fin (n + 2), i ≤ j → val i ≤ val j := by
    intro i j hij
    cases n with
    | zero =>
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · change val 0 ≤ val 1
        rw [hv0_eq, hsup]
        exact max_le (hspan_le ⟨⟨(1, 0), by decide⟩⟩ 1) (hspan_le ⟨⟨(0, 1), by decide⟩⟩ 1)
      · exact absurd hij (by decide)
      · exact le_rfl
    | succ m =>
      have hex : ∃ a : Fin (m + 3), a ≠ i ∧ a ≠ j := by
        have h01 : (0 : Fin (m + 3)) ≠ 1 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)] at this
        have h02 : (0 : Fin (m + 3)) ≠ 2 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this
        have h12 : (1 : Fin (m + 3)) ≠ 2 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega),
            Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this
        by_cases h0 : (0 : Fin (m + 3)) ≠ i ∧ (0 : Fin (m + 3)) ≠ j
        · exact ⟨0, h0⟩
        · by_cases h1 : (1 : Fin (m + 3)) ≠ i ∧ (1 : Fin (m + 3)) ≠ j
          · exact ⟨1, h1⟩
          · refine ⟨2, ?_, ?_⟩
            · intro h2; subst h2
              rcases not_and_or.1 h0 with h0 | h0
              · exact h02 (not_not.1 h0)
              · rcases not_and_or.1 h1 with h1 | h1
                · exact h12 (not_not.1 h1)
                · exact h01 ((not_not.1 h0).trans (not_not.1 h1).symm)
            · intro h2; subst h2
              rcases not_and_or.1 h0 with h0 | h0
              · rcases not_and_or.1 h1 with h1 | h1
                · exact h01 ((not_not.1 h0).trans (not_not.1 h1).symm)
                · exact h12 (not_not.1 h1)
              · exact h02 (not_not.1 h0)
      obtain ⟨a, hai, haj⟩ := hex
      let e1 : (Δ[1] : SSet.{u}) ⟶ (boundary (m + 2)).toSSet :=
        { app := fun d ↦ TypeCat.ofHom fun s ↦
            ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
              ⟨fun t ↦ if stdSimplex.asOrderHom s t = 0 then i else j,
               fun u v huv ↦ by
                have h := (stdSimplex.asOrderHom s).monotone huv
                by_cases hu : stdSimplex.asOrderHom s u = 0
                · by_cases hv : stdSimplex.asOrderHom s v = 0
                  · simp [hu, hv]
                  · simp [hu, hv, hij]
                · by_cases hv : stdSimplex.asOrderHom s v = 0
                  · have hlt : (stdSimplex.asOrderHom s u).val ≤ (stdSimplex.asOrderHom s v).val := h
                    have hu1 : (stdSimplex.asOrderHom s u).val ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
                    have hv0 : (stdSimplex.asOrderHom s v).val = 0 := congrArg Fin.val hv
                    omega
                  · simp [hu, hv]⟩), by
              rw [mem_boundary_iff_notMem_range]
              refine ⟨a, ?_⟩
              rintro ⟨t, ht⟩
              change (if stdSimplex.asOrderHom s t = 0 then i else j) = a at ht
              split_ifs at ht
              · exact hai ht.symm
              · exact haj ht.symm⟩
          naturality := fun _ _ _ ↦ by ext s; apply Subtype.ext; apply stdSimplex.ext; intro t; rfl }
      let edge : Δ[1] ⟶ Two.{u} := e1 ≫ simplicialJoinInr _ _ ≫ gm
      have h0 : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌) (vtx i) := by
        change (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
          (e1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        congr 1
      have h1 : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌) (vtx j) := by
        change (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
          (e1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
        congr 1
      let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hle : (E.obj 0).down ≤ (E.obj 1).down :=
        show E.obj 0 ≤ E.obj 1 from leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      have hE0 : (E.obj 0).down = val i := by
        have hnat := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
          (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        simp only [CategoryTheory.types_comp_apply] at hnat
        have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg, h0] at hnat
        exact hnat.symm
      have hE1 : (E.obj 1).down = val j := by
        have hnat := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
          (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        simp only [CategoryTheory.types_comp_apply] at hnat
        have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
          apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg, h1] at hnat
        exact hnat.symm
      rwa [hE0, hE1] at hle
  let Hfun : Join SpanPoset.{u} (ULift.{u} (Fin (n + 2))) ⥤ TwoPoset.{u} :=
    { obj := fun x ↦ match x with
        | .left q => ⟨f q.down.1⟩
        | .right k => ⟨val k.down⟩
      map := fun {x y} h ↦
        match x, y, h with
        | .left q, .left r, h =>
          have hqr : q ≤ r := leOfHom h.down
          homOfLE (show (⟨f q.down.1⟩ : TwoPoset.{u}) ≤ ⟨f r.down.1⟩ from hf q.down.1 r.down.1 hqr)
        | .left q, .right k, _ =>
          homOfLE (show (⟨f q.down.1⟩ : TwoPoset.{u}) ≤ ⟨val k.down⟩ from hspan_le q k.down)
        | .right _, .left _, h => (h : PEmpty).elim
        | .right k, .right l, h =>
          have hkl : k ≤ l := leOfHom h.down
          homOfLE (show (⟨val k.down⟩ : TwoPoset.{u}) ≤ ⟨val l.down⟩ from
            hval_mono k.down l.down hkl) }
  let H : simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[n + 1] : SSet.{u}) ⟶ Two.{u} :=
    simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ (stdSimplex.isoNerve (n + 1)).hom) ≫
      (nerveJoinIso SpanPoset.{u} (ULift.{u} (Fin (n + 2)))).inv ≫ nerveMap Hfun
  have hH_inl : simplicialJoinInl _ _ ≫ H = p := by
    dsimp only [H, p, diag, σ, mkSquare]
    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl',
      ← Category.assoc horn20RightConeIsoSquare.hom, ← Category.assoc (simplicialJoinInl _ _),
      horn20RightConeIsoSquare_hom_inl]
    apply two_hom_ext
    intro x
    rfl
  refine ⟨(simplicialUndercategoryHomEquiv p Δ[n + 1]).symm ⟨H, hH_inl⟩, ?_⟩
  apply (simplicialUndercategoryHomEquiv p (boundary (n + 1))).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  apply two_join_hom_ext
  · intro x
    have h1 : simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ (boundary (n + 1)).ι) ≫ H = p := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hH_inl]
    rw [h1, hgm_inl]
  · intro y
    have h1 : simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ (boundary (n + 1)).ι) ≫ H =
        (boundary (n + 1)).ι ≫ (stdSimplex.isoNerve (n + 1)).hom ≫
          nerveMap (Join.inclRight SpanPoset.{u} (ULift.{u} (Fin (n + 2)))) ≫ nerveMap Hfun := by
      dsimp only [H]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
    rw [h1]
    have hy : y = vtx (stdSimplex.asOrderHom y.1 0) := by
      apply Subtype.ext; apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [hy]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    rfl

private theorem mono_0001 :
    ∀ p q : Fin 2 × Fin 2, p ≤ q →
      (if p = (1, 1) then (1 : Fin 2) else 0) ≤ (if q = (1, 1) then 1 else 0) := by
  decide

private theorem mono_const0 :
    ∀ p q : Fin 2 × Fin 2, p ≤ q → (0 : Fin 2) ≤ 0 := by
  decide

/-- The square `(0, 0; 0, 1)` in `Two` is NOT a pushout square (since `max 0 0 = 0 ≠ 1`). -/
private theorem not_isPushoutSquare_0001 :
    ¬ IsPushoutSquare (mkSquare.{u} (fun p ↦ if p = (1, 1) then 1 else 0) mono_0001) := by
  intro hpo
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
    mkSquare (fun p ↦ if p = (1, 1) then 1 else 0) mono_0001
  let diag : simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Two.{u} :=
    horn20RightConeIsoSquare.hom ≫ σ
  let p : (horn 2 (0 : Fin 3) : SSet.{u}) ⟶ Two.{u} := simplicialJoinInl _ _ ≫ diag
  let c₁ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨diag, rfl⟩
  let diag₀ : simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Two.{u} :=
    horn20RightConeIsoSquare.hom ≫ mkSquare (fun _ ↦ 0) mono_const0
  have hdiag₀_inl : simplicialJoinInl _ _ ≫ diag₀ = p := by
    apply two_hom_ext
    intro x
    dsimp only [p, diag, diag₀, σ, mkSquare]
    rw [← Category.assoc horn20RightConeIsoSquare.hom, ← Category.assoc (simplicialJoinInl _ _),
      horn20RightConeIsoSquare_hom_inl, ← Category.assoc horn20RightConeIsoSquare.hom,
      ← Category.assoc (simplicialJoinInl _ _), horn20RightConeIsoSquare_hom_inl]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    change ULift.up (0 : Fin 2) =
      ULift.up (if (horn20IsoNerveSpan.hom.app (op ⦋0⦌) x |>.obj 0).down.1 = (1, 1) then 1 else 0)
    apply ULift.ext
    symm
    exact ite_eq_right_iff.2 fun h ↦
      absurd h (horn20IsoNerveSpan.hom.app (op ⦋0⦌) x |>.obj 0).down.2
  let c₀ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨diag₀, hdiag₀_inl⟩
  let g : (boundary 1).toSSet ⟶ simplicialUndercategory p :=
    { app := fun d ↦ TypeCat.ofHom fun s ↦
        if stdSimplex.asOrderHom s.1 0 = 0 then
          (simplicialUndercategory p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op c₁
        else
          (simplicialUndercategory p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op c₀
      naturality := fun d₁ d₂ α ↦ by
        ext s
        have hconst : ∀ i : Fin (d₁.unop.len + 1),
            stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 0 := by
          intro i
          obtain ⟨a, ha⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
          have h0 : stdSimplex.asOrderHom s.1 0 ≠ a := fun h ↦ ha ⟨0, h⟩
          have hi : stdSimplex.asOrderHom s.1 i ≠ a := fun h ↦ ha ⟨i, h⟩
          generalize stdSimplex.asOrderHom s.1 0 = v0 at h0 ⊢
          generalize stdSimplex.asOrderHom s.1 i = vi at hi ⊢
          fin_cases a <;> fin_cases v0 <;> fin_cases vi <;> simp_all
        have heq : stdSimplex.asOrderHom ((boundary 1).toSSet.map α s).1 0 =
            stdSimplex.asOrderHom s.1 0 := hconst (α.unop.toOrderHom 0)
        change (if stdSimplex.asOrderHom ((boundary 1).toSSet.map α s).1 0 = 0 then _ else _) =
          (simplicialUndercategory p).map α (if stdSimplex.asOrderHom s.1 0 = 0 then _ else _)
        rw [heq]
        split_ifs
        · rw [← CategoryTheory.types_comp_apply, ← Functor.map_comp]; rfl
        · rw [← CategoryTheory.types_comp_apply, ← Functor.map_comp]; rfl }
  have hg0 : g.app (op ⦋0⦌) (boundaryFirstVertex 0) = c₁ := by
    have h0 : stdSimplex.asOrderHom (boundaryFirstVertex.{u} 0).1 0 = 0 := rfl
    dsimp only [g, TypeCat.ofHom]
    change (if stdSimplex.asOrderHom (boundaryFirstVertex.{u} 0).1 0 = 0 then
        (simplicialUndercategory p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c₁
      else (simplicialUndercategory p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c₀) = c₁
    rw [ite_eq_left_iff.2 (fun hne ↦ absurd h0 hne)]
    have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    rw [hid, CategoryTheory.Functor.map_id]; rfl
  rw [IsPushoutSquare, IsColimitDiagram, IsInfinityColimit, isInitial_iff_boundary] at hpo
  obtain ⟨f, hf⟩ := hpo 0 g hg0
  let fm : simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ Two.{u} :=
    (simplicialUndercategoryHomEquiv p Δ[1] f).val
  let edge : Δ[1] ⟶ Two.{u} := simplicialJoinInr _ _ ≫ fm
  let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hle : (E.obj 0).down ≤ (E.obj 1).down :=
    show E.obj 0 ≤ E.obj 1 from leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have hval_pt : ∀ (k : Fin 2) (c : (simplicialUndercategory p) _⦋0⦌),
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) = c →
      (E.obj k).down = twoVal ((simplicialJoinInr _ _ ≫
        (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) := by
    intro k c hc
    have hnat := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
      (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    simp only [CategoryTheory.types_comp_apply] at hnat
    have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm k := by
      apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [harg] at hnat
    have hfc : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k) ≫ f = SSet.yonedaEquiv.symm c := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hc]
    have hfm : simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k)) ≫
        fm = (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val := by
      rw [← hfc, simplicialUndercategoryHomEquiv_naturality]
    have hpt := congrArg (fun m ↦ twoVal ((simplicialJoinInr _ _ ≫ m).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))) hfm
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc] at hpt
    have hid : (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm k :=
      Equiv.apply_symm_apply SSet.yonedaEquiv (stdSimplex.obj₀Equiv.symm k)
    have hpt' : twoVal (edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) =
        twoVal ((simplicialJoinInr _ _ ≫
          (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) := by
      simp only [edge, NatTrans.comp_app, CategoryTheory.types_comp_apply] at hpt ⊢
      exact (congrArg (fun x ↦ twoVal (fm.app (op ⦋0⦌) ((simplicialJoinInr _ _).app (op ⦋0⦌) x)))
        hid.symm).trans hpt
    exact hnat.symm.trans hpt'
  have hf0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c₁ := by
    have h := ConcreteCategory.congr_hom (congrArg (fun t ↦ t.app (op ⦋0⦌)) hf)
      ⟨stdSimplex.obj₀Equiv.symm 0, by rw [boundary_obj_eq_univ 0 1 (by decide)]; trivial⟩
    have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      if stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 then
        (simplicialUndercategory p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c₁
      else (simplicialUndercategory p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c₀ at h
    have h0 : stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 := rfl
    rw [ite_eq_left_iff.2 (fun hne ↦ absurd h0 hne), hid, CategoryTheory.Functor.map_id] at h
    exact h
  have hf1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = c₀ := by
    have h := ConcreteCategory.congr_hom (congrArg (fun t ↦ t.app (op ⦋0⦌)) hf)
      ⟨stdSimplex.obj₀Equiv.symm 1, by rw [boundary_obj_eq_univ 0 1 (by decide)]; trivial⟩
    have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      if stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 then
        (simplicialUndercategory p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c₁
      else (simplicialUndercategory p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c₀ at h
    have h1 : stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 ≠ 0 := by
      decide
    rw [ite_eq_right_iff.2 (fun heq ↦ absurd heq h1), hid, CategoryTheory.Functor.map_id] at h
    exact h
  have hc₁_eq : SSet.yonedaEquiv.symm c₁ = (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨diag, rfl⟩ := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
    exact simplicialUndercategoryVertexEquiv_symm_apply p ⟨diag, rfl⟩
  have hc₀_eq : SSet.yonedaEquiv.symm c₀ =
      (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨diag₀, hdiag₀_inl⟩ := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
    exact simplicialUndercategoryVertexEquiv_symm_apply p ⟨diag₀, hdiag₀_inl⟩
  have hE0 : (E.obj 0).down = 1 := by
    rw [hval_pt 0 c₁ hf0, hc₁_eq, Equiv.apply_symm_apply]
    dsimp only [diag, σ, mkSquare]
    rw [← Category.assoc horn20RightConeIsoSquare.hom, ← Category.assoc (simplicialJoinInr _ _),
      horn20RightConeIsoSquare_hom_inr]
    rfl
  have hE1 : (E.obj 1).down = 0 := by
    rw [hval_pt 1 c₀ hf1, hc₀_eq, Equiv.apply_symm_apply]
    dsimp only [diag₀, mkSquare]
    rw [← Category.assoc horn20RightConeIsoSquare.hom, ← Category.assoc (simplicialJoinInr _ _),
      horn20RightConeIsoSquare_hom_inr]
    rfl
  rw [hE0, hE1] at hle
  exact absurd hle (by decide)

/-- Helper: extensionality for `mkSquare`. -/
private theorem mkSquare_congr {f g : Fin 2 × Fin 2 → Fin 2}
    (hf : ∀ p q : Fin 2 × Fin 2, p ≤ q → f p ≤ f q)
    (hg : ∀ p q : Fin 2 × Fin 2, p ≤ q → g p ≤ g q) (h : ∀ p, f p = g p) :
    mkSquare.{u} f hf = mkSquare.{u} g hg := by
  apply two_hom_ext
  intro x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact congrArg ULift.up (h _)

/-- Helper: transport `mkPrism` along a face `δ k ⊗ₘ 𝟙` to `mkSquare`. -/
private theorem face_mkPrism (f : Fin 3 × Fin 2 → Fin 2)
    (hf : ∀ p q : Fin 3 × Fin 2, p ≤ q → f p ≤ f q) (k : Fin 3) :
    (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ mkPrism.{u} f hf =
      mkSquare.{u} (fun p ↦ f (k.succAbove p.1, p.2))
        (fun _ _ h ↦ hf _ _ ⟨Fin.succAbove_le_succAbove_iff.2 h.1, h.2⟩) := by
  apply two_hom_ext
  intro x
  obtain ⟨x₁, x₂⟩ := x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rfl

private theorem mono_pushoutPos :
    ∀ p q : Fin 3 × Fin 2, p ≤ q →
      (if p.1 = 2 then (1 : Fin 2) else 0) ≤ (if q.1 = 2 then 1 else 0) := by
  decide

private theorem mono_pushoutNeg :
    ∀ p q : Fin 3 × Fin 2, p ≤ q →
      (if p = (1, 1) ∨ p = (2, 1) then (1 : Fin 2) else 0) ≤
      (if q = (1, 1) ∨ q = (2, 1) then 1 else 0) := by
  decide

private theorem mono_pullbackPos :
    ∀ p q : Fin 3 × Fin 2, p ≤ q →
      (if p.1 = 0 then (0 : Fin 2) else 1) ≤ (if q.1 = 0 then 0 else 1) := by
  decide

private theorem mono_pullbackNeg :
    ∀ p q : Fin 3 × Fin 2, p ≤ q →
      (if p = (0, 0) ∨ p = (1, 0) then (0 : Fin 2) else 1) ≤
      (if q = (0, 0) ∨ q = (1, 0) then 0 else 1) := by
  decide

/-- **Positive pushout pasting witness.** In `N(Fin 2)`, take the pasting diagram
```
0 → 0 → 1
↓   ↓   ↓
0 → 0 → 1
```
Both the left square `(0, 0; 0, 0)` and the right square `(0, 1; 0, 1)` are pushouts, so
`isPushoutSquare_right_iff_outer_of_left` deduces that the outer square `(0, 1; 0, 1)` is a
pushout. -/
example :
    let σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
      mkPrism (fun p ↦ if p.1 = 2 then 1 else 0) mono_pushoutPos
    IsPushoutSquare (leftSquareInclusion ≫ σ) ∧
      IsPushoutSquare (rightSquareInclusion ≫ σ) ∧
      IsPushoutSquare (outerSquareInclusion ≫ σ) := by
  intro σ
  have hleft : IsPushoutSquare (leftSquareInclusion ≫ σ) := by
    dsimp only [σ, leftSquareInclusion]
    rw [face_mkPrism]
    exact isPushoutSquare_mkSquare _ _ (by decide)
  have hright : IsPushoutSquare (rightSquareInclusion ≫ σ) := by
    dsimp only [σ, rightSquareInclusion]
    rw [face_mkPrism]
    exact isPushoutSquare_mkSquare _ _ (by decide)
  exact ⟨hleft, hright, (isPushoutSquare_right_iff_outer_of_left σ hleft).1 hright⟩

/-- **Negative control for pushout pasting.** In `N(Fin 2)`, take the pasting diagram
```
0 → 0 → 0
↓   ↓   ↓
0 → 1 → 1
```
Here the right square `(0, 0; 1, 1)` IS a pushout (`max 0 1 = 1`), while the left square
`(0, 0; 0, 1)` is NOT a pushout (`max 0 0 = 0 ≠ 1`), and the outer square `(0, 0; 0, 1)` is NOT
a pushout. Thus the left-pushout hypothesis of `isPushoutSquare_right_iff_outer_of_left` is
genuinely necessary. -/
example :
    let σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
      mkPrism (fun p ↦ if p = (1, 1) ∨ p = (2, 1) then 1 else 0) mono_pushoutNeg
    ¬ IsPushoutSquare (leftSquareInclusion ≫ σ) ∧
      IsPushoutSquare (rightSquareInclusion ≫ σ) ∧
      ¬ IsPushoutSquare (outerSquareInclusion ≫ σ) := by
  intro σ
  have hleft : ¬ IsPushoutSquare (leftSquareInclusion ≫ σ) := by
    dsimp only [σ, leftSquareInclusion]
    rw [face_mkPrism, mkSquare_congr _ mono_0001 (by decide)]
    exact not_isPushoutSquare_0001
  have hright : IsPushoutSquare (rightSquareInclusion ≫ σ) := by
    dsimp only [σ, rightSquareInclusion]
    rw [face_mkPrism]
    exact isPushoutSquare_mkSquare _ _ (by decide)
  have houter : ¬ IsPushoutSquare (outerSquareInclusion ≫ σ) := by
    dsimp only [σ, outerSquareInclusion]
    rw [face_mkPrism, mkSquare_congr _ mono_0001 (by decide)]
    exact not_isPushoutSquare_0001
  exact ⟨hleft, hright, houter⟩

private def revTwoSimplex (d : SimplexCategoryᵒᵖ) (G : Two.{u}.obj d) : Two.{u}.obj d :=
  { obj := fun k ↦ ⟨(G.obj k.rev).down.rev⟩
    map := fun {i j} hij ↦ homOfLE (show (⟨(G.obj i.rev).down.rev⟩ : TwoPoset.{u}) ≤
        ⟨(G.obj j.rev).down.rev⟩ from by
      have h : j.rev ≤ i.rev := Fin.rev_le_rev.2 (leOfHom hij)
      have hle : G.obj j.rev ≤ G.obj i.rev := leOfHom (G.map (homOfLE h))
      exact Fin.rev_le_rev.2 hle) }

/-- Order-reversing isomorphism `Twoᵒᵖ ≅ Two` swapping `0 ↔ 1`. -/
private def twoOpIso : Two.{u}.op ≅ Two.{u} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun F ↦ revTwoSimplex d (SSet.opObjEquiv F)
      invFun := fun G ↦ SSet.opObjEquiv.symm (revTwoSimplex d G)
      left_inv := fun F ↦ by
        apply SSet.opObjEquiv.injective
        rw [Equiv.apply_symm_apply]
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext
        simp [revTwoSimplex, Fin.rev_rev]
      right_inv := fun G ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply]
        refine CategoryTheory.Functor.ext (C := Fin (d.unop.len + 1)) (D := TwoPoset.{u})
          (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext
        simp [revTwoSimplex, Fin.rev_rev] })
    (fun {d₁ d₂} α ↦ by
      ext F k
      change ((SSet.opObjEquiv F).obj ((SimplexCategory.rev.map α.unop).toOrderHom k.rev)).down.rev.val =
        ((SSet.opObjEquiv F).obj (α.unop.toOrderHom k).rev).down.rev.val
      simp [SimplexCategory.rev_map_apply, Fin.rev_rev])

/-- Postcomposing a pushout square with an isomorphism preserves `IsPushoutSquare`. -/
private theorem isPushoutSquare_iff_postcomp_iso {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (e : C ≅ D) :
    IsPushoutSquare σ ↔ IsPushoutSquare (σ ≫ e.hom) := by
  let f := horn20RightConeIsoSquare.hom ≫ σ
  let p := simplicialJoinInl _ _ ≫ f
  let eUnder : simplicialUndercategory p ≅ simplicialUndercategory (p ≫ e.hom) :=
    { hom := simplicialUndercategoryChange (r := p ≫ e.hom) p (𝟙 _) e.hom (by simp)
      inv := simplicialUndercategoryChange (r := p) (p ≫ e.hom) (𝟙 _) e.inv (by simp)
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialUndercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        have hid : simplicialJoinBifunctor.map (𝟙 (horn 2 (0 : Fin 3) : SSet.{u}) ×ₘ 𝟙 T.unop) = 𝟙 _ :=
          simplicialJoinBifunctor.map_id (_, _)
        rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
          hid, Category.id_comp, Category.id_comp, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialUndercategoryHomEquiv (p ≫ e.hom) T.unop).injective; apply Subtype.ext
        have hid : simplicialJoinBifunctor.map (𝟙 (horn 2 (0 : Fin 3) : SSet.{u}) ×ₘ 𝟙 T.unop) = 𝟙 _ :=
          simplicialJoinBifunctor.map_id (_, _)
        rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
          hid, Category.id_comp, Category.id_comp, Category.assoc,
          Iso.inv_hom_id, Category.comp_id] }
  have : IsIso eUnder.hom := Iso.isIso_hom eUnder
  have htriv : trivialKanFibrations eUnder.hom :=
    MorphismProperty.of_isIso (P := (trivialKanFibrations : MorphismProperty SSet.{u})) eUnder.hom
  have hc : eUnder.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialUndercategoryVertexEquiv (p ≫ e.hom)).symm ⟨f ≫ e.hom, by simp [p]⟩ := by
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialUndercategoryHomEquiv (p ≫ e.hom) Δ[0]).injective
    apply Subtype.ext
    have hcomp : SSet.yonedaEquiv.symm
        (eUnder.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ eUnder.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hf1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
        (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply p ⟨f, rfl⟩
    have hf2 : SSet.yonedaEquiv.symm
        ((simplicialUndercategoryVertexEquiv (p ≫ e.hom)).symm ⟨f ≫ e.hom, by simp [p]⟩) =
        (simplicialUndercategoryHomEquiv (p ≫ e.hom) Δ[0]).symm ⟨f ≫ e.hom, by simp [p]⟩ := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply (p ≫ e.hom) ⟨f ≫ e.hom, by simp [p]⟩
    have hid : simplicialJoinBifunctor.map (𝟙 (horn 2 (0 : Fin 3) : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        𝟙 _ := simplicialJoinBifunctor.map_id (_, _)
    rw [hcomp, hf2, Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_change,
      hid, Category.id_comp, hf1, Equiv.apply_symm_apply]
  have heq : p ≫ e.hom = simplicialJoinInl _ _ ≫ (horn20RightConeIsoSquare.hom ≫ σ ≫ e.hom) := by
    simp [p, f, Category.assoc]
  have hdiag : f ≫ e.hom = horn20RightConeIsoSquare.hom ≫ σ ≫ e.hom := by
    simp [f, Category.assoc]
  rw [IsPushoutSquare, IsPushoutSquare, IsColimitDiagram, IsColimitDiagram,
    IsInfinityColimit, IsInfinityColimit,
    isInitial_iff_of_trivialKanFibrations htriv, hc]
  have htr : ∀ {q₁ q₂ : (horn 2 (0 : Fin 3) : SSet.{u}) ⟶ D} (hq : q₁ = q₂)
      {d₁ d₂ : simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D}
      (hd : d₁ = d₂) (h1 : simplicialJoinInl _ _ ≫ d₁ = q₁)
      (h2 : simplicialJoinInl _ _ ≫ d₂ = q₂),
      IsInitial (simplicialUndercategory q₁) ((simplicialUndercategoryVertexEquiv q₁).symm ⟨d₁, h1⟩) ↔
        IsInitial (simplicialUndercategory q₂) ((simplicialUndercategoryVertexEquiv q₂).symm ⟨d₂, h2⟩) := by
    intro q₁ q₂ hq d₁ d₂ hd h1 h2; subst hq; subst hd; rfl
  exact htr heq hdiag (by simp [p]) rfl

/-- Transport `mkSquare` through `squareOpIso` and `twoOpIso`. -/
private theorem squareOp_mkSquare (f : Fin 2 × Fin 2 → Fin 2)
    (hf : ∀ p q : Fin 2 × Fin 2, p ≤ q → f p ≤ f q) :
    squareOpIso.inv ≫ SSet.opFunctor.map (mkSquare.{u} f hf) ≫ twoOpIso.hom =
      mkSquare.{u} (fun p ↦ (f (p.1.rev, p.2.rev)).rev)
        (fun _ _ h ↦ Fin.rev_le_rev.2 (hf _ _ ⟨Fin.rev_le_rev.2 h.1, Fin.rev_le_rev.2 h.2⟩)) := by
  apply two_hom_ext
  intro ⟨x₁, x₂⟩
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i
  rfl

/-- **Positive pullback pasting witness.** In `N(Fin 2)`, take the pasting diagram
```
0 → 1 → 1
↓   ↓   ↓
0 → 1 → 1
```
Both the right square `(1, 1; 1, 1)` and the left square `(0, 1; 0, 1)` are pullbacks, so
`isPullbackSquare_left_iff_outer_of_right` deduces that the outer square `(0, 1; 0, 1)` is a
pullback. -/
example :
    let σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
      mkPrism (fun p ↦ if p.1 = 0 then 0 else 1) mono_pullbackPos
    IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
      IsPullbackSquare (leftSquareInclusion ≫ σ) ∧
      IsPullbackSquare (outerSquareInclusion ≫ σ) := by
  intro σ
  have hright : IsPullbackSquare (rightSquareInclusion ≫ σ) := by
    rw [isPullbackSquare_iff_isPushoutSquare_op, isPushoutSquare_iff_postcomp_iso _ twoOpIso]
    dsimp only [σ, rightSquareInclusion]
    rw [face_mkPrism, Category.assoc, squareOp_mkSquare]
    exact isPushoutSquare_mkSquare _ _ (by decide)
  have hleft : IsPullbackSquare (leftSquareInclusion ≫ σ) := by
    rw [isPullbackSquare_iff_isPushoutSquare_op, isPushoutSquare_iff_postcomp_iso _ twoOpIso]
    dsimp only [σ, leftSquareInclusion]
    rw [face_mkPrism, Category.assoc, squareOp_mkSquare]
    exact isPushoutSquare_mkSquare _ _ (by decide)
  exact ⟨hright, hleft, (isPullbackSquare_left_iff_outer_of_right σ hright).1 hleft⟩

/-- **Negative control for pullback pasting.** In `N(Fin 2)`, take the pasting diagram
```
0 → 0 → 1
↓   ↓   ↓
1 → 1 → 1
```
Here the left square `(0, 0; 1, 1)` IS a pullback (`min 0 1 = 0`), while the right square
`(0, 1; 1, 1)` is NOT a pullback (`min 1 1 = 1 ≠ 0`), and the outer square `(0, 1; 1, 1)` is NOT
a pullback. Thus the right-pullback hypothesis of `isPullbackSquare_left_iff_outer_of_right` is
genuinely necessary. -/
example :
    let σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u} :=
      mkPrism (fun p ↦ if p = (0, 0) ∨ p = (1, 0) then 0 else 1) mono_pullbackNeg
    ¬ IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
      IsPullbackSquare (leftSquareInclusion ≫ σ) ∧
      ¬ IsPullbackSquare (outerSquareInclusion ≫ σ) := by
  intro σ
  have hright : ¬ IsPullbackSquare (rightSquareInclusion ≫ σ) := by
    rw [isPullbackSquare_iff_isPushoutSquare_op, isPushoutSquare_iff_postcomp_iso _ twoOpIso]
    dsimp only [σ, rightSquareInclusion]
    rw [face_mkPrism, Category.assoc, squareOp_mkSquare, mkSquare_congr _ mono_0001 (by decide)]
    exact not_isPushoutSquare_0001
  have hleft : IsPullbackSquare (leftSquareInclusion ≫ σ) := by
    rw [isPullbackSquare_iff_isPushoutSquare_op, isPushoutSquare_iff_postcomp_iso _ twoOpIso]
    dsimp only [σ, leftSquareInclusion]
    rw [face_mkPrism, Category.assoc, squareOp_mkSquare]
    exact isPushoutSquare_mkSquare _ _ (by decide)
  have houter : ¬ IsPullbackSquare (outerSquareInclusion ≫ σ) := by
    rw [isPullbackSquare_iff_isPushoutSquare_op, isPushoutSquare_iff_postcomp_iso _ twoOpIso]
    dsimp only [σ, outerSquareInclusion]
    rw [face_mkPrism, Category.assoc, squareOp_mkSquare, mkSquare_congr _ mono_0001 (by decide)]
    exact not_isPushoutSquare_0001
  exact ⟨hright, hleft, houter⟩

end

end HigherToposTheory.Examples.PushoutPasting
