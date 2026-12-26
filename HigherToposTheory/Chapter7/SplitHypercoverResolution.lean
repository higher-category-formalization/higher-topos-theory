module

public import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Split resolutions of simplicial presheaves

Let `C` be a small category and `B` a simplicial presheaf on `C`. We construct, cell by cell, a
simplicial presheaf `resolution B` with a map `toBase B : resolution B ⟶ B` such that

- `toBase B` is an objectwise trivial fibration: every boundary lifting problem
  `∂Δ[n] ⟶ resolution B (T)`, `Δ[n] ⟶ B(T)` has an actual filler over `T` itself
  (`exists_toBase_lift`); hence `toBase B` is a strict local acyclic fibration for every
  Grothendieck topology (`strictLocalAcyclic_toBase`);
- every level of `resolution B` is a coproduct of representables (`levels_isCoproduct`), and
  the levels carry a Mathlib `SimplicialObject.Splitting` (`splitting`) whose nondegenerate
  parts are coproducts of representables (`nondegenerate_isCoproduct`).

This is the resolution of
[Dugger–Hollander–Isaksen, *Hypercovers and simplicial presheaves*, §5](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/DHI.pdf#page=13),
steps 2–3 of Hub #4070. Stage `k + 1` attaches one cell `yT ⊗ Δ[k]` for every lifting problem
`(T, ∂Δ[k] ⟶ stage_k(T), Δ[k] ⟶ B(T))` against `B`, by the explicit construction `attach`
(whose simplices are those of the old stage plus triples of a cell, a map to its object and a
surjection onto `[k]`). Its union is `resolution B`; `cellDecomp_bijective` identifies the
simplices of `resolution B` with such triples, which gives both the coproduct decomposition and
the splitting. No pullbacks in `C` and no enlargement of universes are needed.

Consequently `HypercoverFiniteRefinement.HasSplitResolutions J X` holds for every small site
`(C, J)` and every `X : C` (`hasSplitResolutions`), and the strict finite-parameter hypercover
refinement of DHI Proposition 5.1 holds unconditionally
(`exists_split_refinement_unconditional`); two hypercovers have a common split refinement
(`exists_common_split_refinement`). These are inputs to the hypercover description of the shape in
[HTT Example 7.1.6.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733)
(April 2017, printed p. 715) via
[Hoyois, *Higher Galois theory*, §5](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13).
The enriched cofilteredness of the category of hypercovers, the Verdier comparison and the
identification with the shape of the hypercompletion are not proved here.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.SplitHypercoverResolution

variable {C : Type u} [SmallCategory C]

@[expose] public noncomputable section

/-- A nonsurjective `A : [m] ⟶ [n]` as a simplex of `∂Δ[n]`. -/
def boundarySimplex {n : ℕ} {m : SimplexCategoryᵒᵖ} (A : m.unop ⟶ ⦋n⦌)
    (h : ¬ Function.Surjective A.toOrderHom) : (∂Δ[n] : SSet.{u}).obj m :=
  ⟨stdSimplex.objEquiv.symm A, h⟩

theorem boundarySimplex_map {n : ℕ} {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (A : m.unop ⟶ ⦋n⦌)
    (h : ¬ Function.Surjective A.toOrderHom) (h' : ¬ Function.Surjective (θ.unop ≫ A).toOrderHom) :
    (∂Δ[n] : SSet.{u}).map θ (boundarySimplex A h) = boundarySimplex (θ.unop ≫ A) h' := rfl

theorem not_surj_comp {n : ℕ} {m m' : SimplexCategory} (θ : m' ⟶ m) (A : m ⟶ ⦋n⦌)
    (h : ¬ Function.Surjective A.toOrderHom) : ¬ Function.Surjective (θ ≫ A).toOrderHom :=
  fun h' => h (Function.Surjective.of_comp (g := θ.toOrderHom) h')

section Attach

variable (X : Cᵒᵖ ⥤ SSet.{u}) {ι : Type u} (T : ι → C) (n : ℕ)
  (β : ∀ j, (∂Δ[n] : SSet.{u}) ⟶ X.obj (op (T j)))

/-- New simplices: a cell, a map to its object, and a surjection onto `[n]`. -/
def CellSimplex (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) : Type u :=
  Σ j : ι, (V.unop ⟶ T j) × {A : m.unop ⟶ ⦋n⦌ // Function.Surjective A.toOrderHom}

open Classical in
/-- The simplicial operator on the attached simplices. -/
def attachMap (V : Cᵒᵖ) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    (X.obj V).obj m ⊕ CellSimplex T n V m → (X.obj V).obj m' ⊕ CellSimplex T n V m' := fun x =>
  match x with
  | Sum.inl x => Sum.inl ((X.obj V).map θ x)
  | Sum.inr ⟨j, g, A, _⟩ =>
    if h : Function.Surjective (θ.unop ≫ A).toOrderHom then .inr ⟨j, g, θ.unop ≫ A, h⟩
    else .inl ((X.map g.op).app m' ((β j).app m' (boundarySimplex (θ.unop ≫ A) h)))

theorem attachMap_inr_pos (V : Cᵒᵖ) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (j : ι)
    (g : V.unop ⟶ T j) (A : m.unop ⟶ ⦋n⦌) (hA) (h : Function.Surjective (θ.unop ≫ A).toOrderHom) :
    attachMap X T n β V θ (.inr ⟨j, g, A, hA⟩) = .inr ⟨j, g, θ.unop ≫ A, h⟩ := by
  simp only [attachMap]; exact dite_eq_left_of_eq_true (eq_true h)

theorem attachMap_inr_neg (V : Cᵒᵖ) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (j : ι)
    (g : V.unop ⟶ T j) (A : m.unop ⟶ ⦋n⦌) (hA) (h : ¬ Function.Surjective (θ.unop ≫ A).toOrderHom) :
    attachMap X T n β V θ (.inr ⟨j, g, A, hA⟩) =
      .inl ((X.map g.op).app m' ((β j).app m' (boundarySimplex (θ.unop ≫ A) h))) := by
  simp only [attachMap]; exact dite_eq_right_of_eq_false (eq_false h)

theorem attachMap_id (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (x) :
    attachMap X T n β V (𝟙 m) x = x := by
  rcases x with x | ⟨j, g, A, hA⟩
  · simp [attachMap]
  · rw [attachMap_inr_pos X T n β V (𝟙 m) j g A hA (by exact hA)]
    simp

theorem attachMap_comp (V : Cᵒᵖ) {m m' m'' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (θ' : m' ⟶ m'') (x) :
    attachMap X T n β V (θ ≫ θ') x = attachMap X T n β V θ' (attachMap X T n β V θ x) := by
  rcases x with x | ⟨j, g, A, hA⟩
  · simp [attachMap]
  · by_cases h : Function.Surjective (θ.unop ≫ A).toOrderHom
    · rw [attachMap_inr_pos X T n β V θ j g A hA h]
      by_cases h' : Function.Surjective (θ'.unop ≫ θ.unop ≫ A).toOrderHom
      · rw [attachMap_inr_pos X T n β V θ' j g _ h h']
        rw [attachMap_inr_pos X T n β V (θ ≫ θ') j g A hA (by simpa using h')]
        simp
      · rw [attachMap_inr_neg X T n β V θ' j g _ h h']
        rw [attachMap_inr_neg X T n β V (θ ≫ θ') j g A hA (by simpa using h')]
        simp
    · have h' := not_surj_comp θ'.unop _ h
      rw [attachMap_inr_neg X T n β V θ j g A hA h,
        attachMap_inr_neg X T n β V (θ ≫ θ') j g A hA (by simpa using h')]
      simp only [attachMap]
      congr 1
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, boundarySimplex_map θ' _ h h']
      simp

/-- Attaching the cells at a fixed object. -/
def attachObj (V : Cᵒᵖ) : SSet.{u} where
  obj m := (X.obj V).obj m ⊕ CellSimplex T n V m
  map θ := TypeCat.ofHom (attachMap X T n β V θ)
  map_id m := by
    ext x
    exact attachMap_id X T n β V m x
  map_comp {m m' m''} θ θ' := by
    ext x
    exact attachMap_comp X T n β V θ θ' x

/-- Restriction along `φ : V ⟶ V'` on attached simplices. -/
def attachHom {V V' : Cᵒᵖ} (φ : V ⟶ V') (m : SimplexCategoryᵒᵖ) :
    (X.obj V).obj m ⊕ CellSimplex T n V m → (X.obj V').obj m ⊕ CellSimplex T n V' m := fun x =>
  match x with
  | Sum.inl x => Sum.inl ((X.map φ).app m x)
  | Sum.inr ⟨j, g, A, hA⟩ => Sum.inr ⟨j, φ.unop ≫ g, A, hA⟩

/-- **Attaching cells** `yT_j ⊗ Δ[n]` along `yT_j ⊗ ∂Δ[n] ⟶ X`, with explicit simplices. -/
def attach : Cᵒᵖ ⥤ SSet.{u} where
  obj V := attachObj X T n β V
  map {V V'} φ :=
    { app m := TypeCat.ofHom (attachHom X T n φ m)
      naturality m m' θ := by
        ext (x | ⟨j, g, A, hA⟩)
        · change Sum.inl _ = Sum.inl _
          congr 1
          exact NatTrans.naturality_apply (X.map φ) θ x
        · change attachHom X T n φ m' (attachMap X T n β V θ (.inr ⟨j, g, A, hA⟩)) =
            attachMap X T n β V' θ (.inr ⟨j, φ.unop ≫ g, A, hA⟩)
          by_cases h : Function.Surjective (θ.unop ≫ A).toOrderHom
          · rw [attachMap_inr_pos X T n β V θ j g A hA h,
              attachMap_inr_pos X T n β V' θ j _ A hA h]
            rfl
          · rw [attachMap_inr_neg X T n β V θ j g A hA h,
              attachMap_inr_neg X T n β V' θ j _ A hA h]
            change Sum.inl _ = Sum.inl _
            simp }
  map_id V := by
    ext m (x | ⟨j, g, A, hA⟩)
    · change Sum.inl _ = Sum.inl _
      simp
    · change Sum.inr _ = Sum.inr _
      simp
  map_comp φ ψ := by
    ext m (x | ⟨j, g, A, hA⟩)
    · change Sum.inl _ = Sum.inl _
      simp
    · change Sum.inr _ = Sum.inr _
      simp

/-- The inclusion `X ⟶ attach`. -/
def attachInl : X ⟶ attach X T n β where
  app V :=
    { app m := TypeCat.ofHom Sum.inl
      naturality m m' θ := by ext x; rfl }
  naturality V V' φ := by ext m x; rfl

theorem surj_id : Function.Surjective (SimplexCategory.Hom.toOrderHom (𝟙 ⦋n⦌)) :=
  fun y => ⟨y, rfl⟩

/-- The characteristic simplex of the cell `j`. -/
def cellChar (j : ι) : Δ[n] ⟶ (attach X T n β).obj (op (T j)) :=
  yonedaEquiv.symm (Sum.inr ⟨j, 𝟙 _, 𝟙 _, surj_id n⟩ : (attachObj X T n β (op (T j))).obj (op ⦋n⦌))

theorem cellChar_app (j : ι) {m : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj m) :
    (cellChar X T n β j).app m a =
      attachMap X T n β (op (T j)) (stdSimplex.objEquiv a).op (.inr ⟨j, 𝟙 _, 𝟙 _, surj_id n⟩) :=
  rfl

theorem boundary_cellChar (j : ι) :
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ cellChar X T n β j =
      β j ≫ (attachInl X T n β).app (op (T j)) := by
  ext m ⟨a, ha⟩
  change (cellChar X T n β j).app m a = Sum.inl ((β j).app m ⟨a, ha⟩)
  have h : ¬ Function.Surjective ((stdSimplex.objEquiv a).op.unop ≫ 𝟙 ⦋n⦌).toOrderHom := ha
  rw [cellChar_app, attachMap_inr_neg X T n β _ _ j _ _ _ h]
  have hb : boundarySimplex ((stdSimplex.objEquiv a).op.unop ≫ 𝟙 ⦋n⦌) h = ⟨a, ha⟩ :=
    Subtype.ext (by simp [boundarySimplex])
  rw [hb]
  simp
  rfl

section Desc

variable {B : Cᵒᵖ ⥤ SSet.{u}} (r : X ⟶ B) (b : ∀ j, Δ[n] ⟶ B.obj (op (T j)))
  (w : ∀ j, β j ≫ r.app _ = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b j)

/-- The extension to the attached simplices. -/
def attachDescFun (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    (X.obj V).obj m ⊕ CellSimplex T n V m → (B.obj V).obj m := fun x =>
  match x with
  | Sum.inl x => (r.app V).app m x
  | Sum.inr ⟨j, g, A, _⟩ => (B.map g.op).app m ((b j).app m (stdSimplex.objEquiv.symm A))

include w in
theorem attachDesc_compat_apply (j : ι) {m : SimplexCategoryᵒᵖ} (y : (∂Δ[n] : SSet.{u}).obj m) :
    (r.app _).app m ((β j).app m y) = (b j).app m y.1 := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (w j) m) y
  simpa using this

/-- The extension `attach ⟶ B` of `r` by the fillers `b j`. -/
def attachDesc : attach X T n β ⟶ B where
  app V :=
    { app m := TypeCat.ofHom (attachDescFun X T n r b V m)
      naturality m m' θ := by
        ext (x | ⟨j, g, A, hA⟩)
        · exact NatTrans.naturality_apply (r.app V) θ x
        · change attachDescFun X T n r b V m' (attachMap X T n β V θ (.inr ⟨j, g, A, hA⟩)) =
            (B.obj V).map θ ((B.map g.op).app m ((b j).app m (stdSimplex.objEquiv.symm A)))
          rw [← NatTrans.naturality_apply (B.map g.op), ← NatTrans.naturality_apply (b j)]
          by_cases h : Function.Surjective (θ.unop ≫ A).toOrderHom
          · rw [attachMap_inr_pos X T n β V θ j g A hA h]
            rfl
          · rw [attachMap_inr_neg X T n β V θ j g A hA h]
            change (r.app V).app m' ((X.map g.op).app m' _) = _
            have := ConcreteCategory.congr_hom
              (NatTrans.congr_app (r.naturality g.op) m') ((β j).app m' (boundarySimplex (θ.unop ≫ A) h))
            simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at this
            rw [this, attachDesc_compat_apply X T n β r b w]
            rfl }
  naturality V V' φ := by
    ext m (x | ⟨j, g, A, hA⟩)
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app (r.naturality φ) m) x
      simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at this
      change (r.app V').app m ((X.map φ).app m x) = (B.map φ).app m ((r.app V).app m x)
      exact this
    · change (B.map (φ.unop ≫ g).op).app m _ = (B.map φ).app m ((B.map g.op).app m _)
      simp

theorem attachInl_desc : attachInl X T n β ≫ attachDesc X T n β r b w = r := by
  ext V m x
  rfl

theorem cellChar_attachDesc (j : ι) :
    cellChar X T n β j ≫ (attachDesc X T n β r b w).app (op (T j)) = b j := by
  ext m a
  change attachDescFun X T n r b _ m ((cellChar X T n β j).app m a) = (b j).app m a
  rw [cellChar_app]
  by_cases h : Function.Surjective ((stdSimplex.objEquiv a).op.unop ≫ 𝟙 ⦋n⦌).toOrderHom
  · rw [attachMap_inr_pos X T n β _ _ j _ _ _ h]
    change (B.map (𝟙 (T j)).op).app m ((b j).app m (stdSimplex.objEquiv.symm _)) = _
    simp
  · rw [attachMap_inr_neg X T n β _ _ j _ _ _ h]
    change (r.app _).app m ((X.map (𝟙 (op (T j)))).app m ((β j).app m (boundarySimplex _ h))) = _
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id (op (T j))) m)
      ((β j).app m (boundarySimplex _ h))
    rw [e]
    change (r.app _).app m ((β j).app m (boundarySimplex _ h)) = _
    rw [attachDesc_compat_apply X T n β r b w]
    simp [boundarySimplex]

end Desc

end Attach

/-! ### Sequential colimits of injections in types -/

section Seq

variable (G : ℕ ⥤ Type u)

theorem map_injective_of_succ (hinj : ∀ k, Function.Injective (G.map (homOfLE (Nat.le_succ k))))
    {i j : ℕ} (h : i ≤ j) : Function.Injective (G.map (homOfLE h)) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl i) = 𝟙 i from Subsingleton.elim _ _, G.map_id]
    exact Function.injective_id
  | succ j hij ih =>
    rw [show homOfLE (hij.trans (Nat.le_succ j)) = homOfLE hij ≫ homOfLE (Nat.le_succ j) from
      Subsingleton.elim _ _, G.map_comp]
    exact (hinj j).comp ih

theorem map_surjective_of_succ {i : ℕ}
    (hsurj : ∀ k, i ≤ k → Function.Surjective (G.map (homOfLE (Nat.le_succ k))))
    {j : ℕ} (h : i ≤ j) : Function.Surjective (G.map (homOfLE h)) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl i) = 𝟙 i from Subsingleton.elim _ _, G.map_id]
    exact Function.surjective_id
  | succ j hij ih =>
    rw [show homOfLE (hij.trans (Nat.le_succ j)) = homOfLE hij ≫ homOfLE (Nat.le_succ j) from
      Subsingleton.elim _ _, G.map_comp]
    exact (hsurj j hij).comp ih

variable {G} {t : Cocone G} (ht : IsColimit t)
include ht

theorem cocone_injective (hinj : ∀ k, Function.Injective (G.map (homOfLE (Nat.le_succ k))))
    (i : ℕ) : Function.Injective (t.ι.app i) := by
  intro x y hxy
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht x y).1 hxy
  rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _] at hf
  exact map_injective_of_succ G hinj (leOfHom f) hf

theorem cocone_surjective {i : ℕ}
    (hsurj : ∀ k, i ≤ k → Function.Surjective (G.map (homOfLE (Nat.le_succ k)))) :
    Function.Surjective (t.ι.app i) := by
  intro x
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit ht x
  rcases le_total i j with h | h
  · obtain ⟨z, rfl⟩ := map_surjective_of_succ G hsurj h y
    exact ⟨z, (ConcreteCategory.congr_hom (t.w (homOfLE h)) z).symm⟩
  · exact ⟨G.map (homOfLE h) y, ConcreteCategory.congr_hom (t.w (homOfLE h)) y⟩

end Seq

/-! ### Coproducts of presheaves of types -/

section CofanTypes

variable {I : Type*} {P : I → (Cᵒᵖ ⥤ Type u)} (c : Cofan P)
  (h : ∀ V : Cᵒᵖ, Function.Bijective (fun x : Σ i, (P i).obj V => (c.inj x.1).app V x.2))

/-- The objectwise inverse used to build maps out of `c.pt`. -/
def cofanDescFun (s : Cofan P) (V : Cᵒᵖ) (x : c.pt.obj V) : s.pt.obj V :=
  (s.inj ((Equiv.ofBijective _ (h V)).symm x).1).app V ((Equiv.ofBijective _ (h V)).symm x).2

theorem cofanDescFun_inj (s : Cofan P) (V : Cᵒᵖ) (i : I) (y : (P i).obj V) :
    cofanDescFun c h s V ((c.inj i).app V y) = (s.inj i).app V y := by
  unfold cofanDescFun
  rw [show (Equiv.ofBijective _ (h V)).symm ((c.inj i).app V y) = ⟨i, y⟩ from
    (Equiv.ofBijective _ (h V)).symm_apply_apply ⟨i, y⟩]

/-- A cofan of presheaves of types is a coproduct when it is a coproduct objectwise. -/
def isColimitOfBijective : IsColimit c :=
  Cofan.IsColimit.mk c
    (fun s =>
      { app V := TypeCat.ofHom (cofanDescFun c h s V)
        naturality V V' φ := by
          ext x
          obtain ⟨⟨i, y⟩, rfl⟩ := (h V).2 x
          change cofanDescFun c h s V' (c.pt.map φ ((c.inj i).app V y)) =
            s.pt.map φ (cofanDescFun c h s V ((c.inj i).app V y))
          rw [← NatTrans.naturality_apply (c.inj i), cofanDescFun_inj, cofanDescFun_inj,
            NatTrans.naturality_apply] })
    (fun s i => by
      ext V y
      exact cofanDescFun_inj c h s V i y)
    (fun s m hm => by
      ext V x
      obtain ⟨⟨i, y⟩, rfl⟩ := (h V).2 x
      change m.app V ((c.inj i).app V y) = cofanDescFun c h s V ((c.inj i).app V y)
      rw [cofanDescFun_inj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm i) V) y)

end CofanTypes

/-- A presheaf whose sections are freely generated by elements over representables is a
coproduct of representables. -/
theorem isCoproductOfRepresentables_of_bijective (P : Cᵒᵖ ⥤ Type u) {I : Type u} (T : I → C)
    (x : ∀ i, P.obj (op (T i)))
    (h : ∀ V : Cᵒᵖ, Function.Bijective (fun y : Σ i, V.unop ⟶ T i => P.map y.2.op (x y.1))) :
    HypercoverFiniteRefinement.IsCoproductOfRepresentables P := by
  let c : Cofan (fun i => yoneda.obj (T i)) := Cofan.mk P (fun i => yonedaEquiv.symm (x i))
  have hc : IsColimit c := isColimitOfBijective c (fun V => h V)
  exact ⟨I, T, ⟨(hc.coconePointUniqueUpToIso (colimit.isColimit _))⟩⟩

/-! ### Maps out of a boundary -/

theorem exists_boundary_lift {n : ℕ} {Y Z : SSet.{u}} (i : Z ⟶ Y)
    (hinj : ∀ m, Function.Injective (i.app m))
    (hsurj : ∀ m : ℕ, m < n → Function.Surjective (i.app (op ⦋m⦌)))
    (f : (∂Δ[n] : SSet.{u}) ⟶ Y) : ∃ g : (∂Δ[n] : SSet.{u}) ⟶ Z, g ≫ i = f := by
  have hr : ∀ (m : SimplexCategoryᵒᵖ) (x : (∂Δ[n] : SSet.{u}).obj m),
      ∃ z, i.app m z = f.app m x := by
    intro m ⟨a, ha⟩
    have ha' : ¬ Function.Surjective (stdSimplex.objEquiv a).toOrderHom := ha
    cases n with
    | zero => exact absurd (fun y => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) ha'
    | succ n =>
      obtain ⟨k, θ, hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective _ ha'
      have hδ : ¬ Function.Surjective (SimplexCategory.δ k).toOrderHom := by
        intro hs
        obtain ⟨y, hy⟩ := hs k
        exact Fin.succAbove_ne k y hy
      obtain ⟨z, hz⟩ := hsurj n (Nat.lt_succ_self n)
        (f.app _ (boundarySimplex (m := op ⦋n⦌) (SimplexCategory.δ k) hδ))
      refine ⟨Z.map θ.op z, ?_⟩
      rw [NatTrans.naturality_apply, hz, ← NatTrans.naturality_apply]
      congr 1
      apply Subtype.ext
      change stdSimplex.objEquiv.symm (θ ≫ SimplexCategory.δ k) = a
      rw [← hθ]
      simp
  choose g hg using hr
  refine ⟨{ app m := TypeCat.ofHom (g m), naturality m m' θ := ?_ }, ?_⟩
  · ext x
    apply hinj
    change i.app m' (g m' ((∂Δ[n] : SSet.{u}).map θ x)) = i.app m' ((Z.map θ) (g m x))
    rw [hg, NatTrans.naturality_apply i, hg]
    exact NatTrans.naturality_apply f θ x
  · ext m x
    exact hg m x

theorem types_hom_ext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

theorem bijective_of_eq_comp {α β γ : Type*} {f : α → γ} (g : β → γ) (e : α ≃ β)
    (hg : Function.Bijective g) (h : ∀ a, f a = g (e a)) : Function.Bijective f := by
  have : f = g ∘ e := funext h
  rw [this]
  exact hg.comp e.bijective

/-! ### The cell-by-cell resolution -/

section Resolution

open HypercoverFiniteRefinement StrictLocalLifting

variable (B : Cᵒᵖ ⥤ SSet.{u})

/-- A stage of the resolution: a simplicial presheaf over `B`. -/
structure Stage where
  /-- The simplicial presheaf. -/
  X : Cᵒᵖ ⥤ SSet.{u}
  /-- Its map to `B`. -/
  r : X ⟶ B

variable {B}

/-- The `n`-cells attached to a stage: all boundary lifting problems against `B` over all
objects of `C`. -/
def Cell (S : Stage B) (n : ℕ) : Type u :=
  Σ T : C, Σ β : (∂Δ[n] : SSet.{u}) ⟶ S.X.obj (op T),
    {b : Δ[n] ⟶ B.obj (op T) //
      β ≫ S.r.app (op T) = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b}

/-- The empty simplicial presheaf. -/
def emptyX : Cᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj ((Functor.const _).obj PEmpty)

/-- The empty stage. -/
def emptyStage : Stage B where
  X := emptyX
  r :=
    { app V :=
        { app m := TypeCat.ofHom fun x => (show PEmpty from x).elim
          naturality m m' θ := by ext x; exact (show PEmpty from x).elim }
      naturality V V' φ := by ext m x; exact (show PEmpty from x).elim }

/-- Evaluation at `V` and `m`. -/
abbrev evalAt (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) : (Cᵒᵖ ⥤ SSet.{u}) ⥤ Type u :=
  (evaluation Cᵒᵖ SSet.{u}).obj V ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj m

theorem not_surj_of_lt {m k : ℕ} (h : m < k) (A : ⦋m⦌ ⟶ ⦋k⦌) :
    ¬ Function.Surjective A.toOrderHom := by
  intro hA
  have := Fintype.card_le_of_surjective _ hA
  simp at this
  omega

theorem epi_surj {m k : SimplexCategory} (A : m ⟶ k) [Epi A] :
    Function.Surjective A.toOrderHom :=
  SimplexCategory.epi_iff_surjective.1 inferInstance

end Resolution

end

noncomputable section

-- The exposed compatibility definitions reduce through this internal assembly.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Assembly

open HypercoverFiniteRefinement

variable {B : Cᵒᵖ ⥤ SSet.{u}}

/-- A family of actual cells with an index independent of its map into the cell type. -/
structure CellFamily (S : Stage B) (n : ℕ) where
  indices : Type u
  cell : indices → Cell S n

/-- A choice of a cell family for each stage and degree. -/
abbrev Selection (B : Cᵒᵖ ⥤ SSet.{u}) := ∀ (S : Stage B) (n : ℕ), CellFamily S n

variable {sel : Selection B}

abbrev picked (sel : Selection B) {S : Stage B} {n : ℕ} (c : (sel S n).indices) :
    Cell S n := (sel S n).cell c

/-- Attach the prescribed `n`-cells to a stage. -/
def next (S : Stage B) (n : ℕ) (family : CellFamily S n) : Stage B where
  X := attach S.X (fun c => (family.cell c).1) n (fun c => (family.cell c).2.1)
  r := attachDesc S.X (fun c => (family.cell c).1) n (fun c => (family.cell c).2.1) S.r
    (fun c => (family.cell c).2.2.1) (fun c => (family.cell c).2.2.2)

/-- The stages: `stage B sel k` has the cells of dimension `< k`. -/
def stage (B : Cᵒᵖ ⥤ SSet.{u}) (sel : Selection B) (k : ℕ) : Stage B :=
  Nat.rec emptyStage (fun k S => next S k (sel S k)) k

variable (B sel) in
/-- The transition maps. -/
def transition (k : ℕ) : (stage B sel k).X ⟶ (stage B sel (k + 1)).X :=
  attachInl (stage B sel k).X (fun c : (sel (stage B sel k) k).indices => (picked sel c).1) k
    (fun c => (picked sel c).2.1)

variable (B sel) in
/-- The sequential diagram of stages. -/
def diagram : ℕ ⥤ (Cᵒᵖ ⥤ SSet.{u}) := Functor.ofSequence (transition B sel)

variable (B sel) in
/-- **The resolution** `W`: the union of the stages. -/
def resolution : Cᵒᵖ ⥤ SSet.{u} := colimit (diagram B sel)

variable (B sel) in
/-- The stage inclusions. -/
def stageι (k : ℕ) : (stage B sel k).X ⟶ resolution B sel := colimit.ι (diagram B sel) k

theorem transition_r (k : ℕ) : transition B sel k ≫ (stage B sel (k + 1)).r = (stage B sel k).r :=
  attachInl_desc (stage B sel k).X (fun c : (sel (stage B sel k) k).indices => (picked sel c).1) k
    (fun c => (picked sel c).2.1)
    (stage B sel k).r (fun c => (picked sel c).2.2.1) (fun c => (picked sel c).2.2.2)

theorem diagram_map_succ' (k : ℕ) :
    (diagram B sel).map (homOfLE (Nat.le_succ k)) = transition B sel k :=
  Functor.ofSequence_map_homOfLE_succ (transition B sel) k

variable (B sel) in
/-- The map `W ⟶ B`. -/
def toBase : resolution B sel ⟶ B :=
  colimit.desc (diagram B sel)
    ⟨B, NatTrans.ofSequence (fun k => (stage B sel k).r) (fun k => by
      rw [diagram_map_succ']
      exact (transition_r k).trans (Category.comp_id _).symm)⟩

theorem stageι_toBase (k : ℕ) : stageι B sel k ≫ toBase B sel = (stage B sel k).r :=
  colimit.ι_desc _ _

theorem transition_stageι (k : ℕ) : transition B sel k ≫ stageι B sel (k + 1) = stageι B sel k := by
  have := colimit.w (diagram B sel) (homOfLE (Nat.le_succ k))
  rw [diagram_map_succ'] at this
  exact this

theorem diagram_evalAt_map_succ (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (k : ℕ) :
    (diagram B sel ⋙ evalAt V m).map (homOfLE (Nat.le_succ k)) =
      (TypeCat.ofHom Sum.inl : (diagram B sel ⋙ evalAt V m).obj k ⟶ (diagram B sel ⋙ evalAt V m).obj (k + 1)) := by
  rw [Functor.comp_map, diagram_map_succ']
  rfl

/-- Evaluation of the colimit cocone is a colimit. -/
def isColimit_evalAt (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    IsColimit ((evalAt V m).mapCocone (colimit.cocone (diagram B sel))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

theorem stageι_injective (k : ℕ) (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((stageι B sel k).app V).app m) :=
  cocone_injective (isColimit_evalAt V m) (fun k x y h => by
    rw [diagram_evalAt_map_succ] at h
    exact Sum.inl_injective h) k

theorem stageι_surjective (k : ℕ) (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (h : m.unop.len < k) :
    Function.Surjective (((stageι B sel k).app V).app m) :=
  cocone_surjective (isColimit_evalAt V m) (fun j hj x => by
    rcases x with y | ⟨c, g, A, hA⟩
    · exact ⟨y, by rw [diagram_evalAt_map_succ]; rfl⟩
    · exact absurd hA (not_surj_of_lt (lt_of_lt_of_le h hj) A))

theorem stageι_map (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) {i j : ℕ} (h : i ≤ j)
    (y : ((stage B sel i).X.obj V).obj m) :
    ((stageι B sel j).app V).app m ((diagram B sel ⋙ evalAt V m).map (homOfLE h) y) =
      ((stageι B sel i).app V).app m y :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (colimit.w (diagram B sel) (homOfLE h)) V) m) y

/-- The characteristic simplex of a cell, in the next stage. -/
def cellChi {n : ℕ} (c : (sel (stage B sel n) n).indices) :
    Δ[n] ⟶ (stage B sel (n + 1)).X.obj (op (picked sel c).1) :=
  cellChar (stage B sel n).X (fun c : (sel (stage B sel n) n).indices => (picked sel c).1) n
    (fun c => (picked sel c).2.1) c

theorem cellChi_boundary {n : ℕ} (c : (sel (stage B sel n) n).indices) :
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ cellChi c =
      (picked sel c).2.1 ≫ (transition B sel n).app (op (picked sel c).1) :=
  boundary_cellChar (stage B sel n).X (fun c : (sel (stage B sel n) n).indices => (picked sel c).1) n
    (fun c => (picked sel c).2.1) c

theorem cellChi_r {n : ℕ} (c : (sel (stage B sel n) n).indices) :
    cellChi c ≫ (stage B sel (n + 1)).r.app (op (picked sel c).1) = (picked sel c).2.2.1 :=
  cellChar_attachDesc (stage B sel n).X (fun c : (sel (stage B sel n) n).indices => (picked sel c).1) n
    (fun c => (picked sel c).2.1) (stage B sel n).r
    (fun c => (picked sel c).2.2.1) (fun c => (picked sel c).2.2.2) c

/-- Each cell gives an actual filler in `W`. -/
theorem cell_lift {n : ℕ} (c : (sel (stage B sel n) n).indices) :
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
      (cellChi c ≫ (stageι B sel (n + 1)).app (op (picked sel c).1)) =
        (picked sel c).2.1 ≫ (stageι B sel n).app (op (picked sel c).1) ∧
      (cellChi c ≫ (stageι B sel (n + 1)).app (op (picked sel c).1)) ≫
        (toBase B sel).app (op (picked sel c).1) = (picked sel c).2.2.1 := by
  constructor
  · rw [← Category.assoc, cellChi_boundary, Category.assoc, ← NatTrans.comp_app, transition_stageι]
  · rw [Category.assoc, ← NatTrans.comp_app, stageι_toBase, cellChi_r]

/-! #### The levels of the assembled resolution -/

variable (B sel) in
/-- Nondegenerate simplices of `W` of dimension `k` over `V`, as a family over levels `m`. -/
abbrev CellSimplices (k : ℕ) (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) : Type u :=
  CellSimplex (fun c : (sel (stage B sel k) k).indices => (picked sel c).1) k V m

/-- Read off the cell of a simplex of a stage. -/
def decode (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    ∀ N : ℕ, ((stage B sel N).X.obj V).obj m → (Σ k, CellSimplices B sel k V m) := fun N =>
  Nat.rec (motive := fun N => ((stage B sel N).X.obj V).obj m → (Σ k, CellSimplices B sel k V m))
    (fun y => (show PEmpty from y).elim)
    (fun N ih y => Sum.elim ih (fun s => ⟨N, s⟩) y) N

theorem decode_map (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (k : ℕ) (s : CellSimplices B sel k V m) {N : ℕ}
    (h : k + 1 ≤ N) :
    decode V m N ((diagram B sel ⋙ evalAt V m).map (homOfLE h) (Sum.inr s : _ ⊕ _)) = ⟨k, s⟩ := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl (k + 1)) = 𝟙 (k + 1) from Subsingleton.elim _ _,
      (diagram B sel ⋙ evalAt V m).map_id]
    rfl
  | succ N hN ih =>
    rw [show homOfLE (hN.trans (Nat.le_succ N)) = homOfLE hN ≫ homOfLE (Nat.le_succ N) from
      Subsingleton.elim _ _, Functor.map_comp, diagram_evalAt_map_succ]
    exact ih

theorem exists_map (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    ∀ (N : ℕ) (y : ((stage B sel N).X.obj V).obj m), ∃ (k : ℕ) (h : k + 1 ≤ N) (s : CellSimplices B sel k V m),
      ((diagram B sel ⋙ evalAt V m).map (homOfLE h) (Sum.inr s : _ ⊕ _) = y) := by
  intro N
  induction N with
  | zero => intro y; exact (show PEmpty from y).elim
  | succ N ih =>
    intro y
    rcases y with y | s
    · obtain ⟨k, h, s, hs⟩ := ih y
      refine ⟨k, h.trans (Nat.le_succ N), s, ?_⟩
      rw [show homOfLE (h.trans (Nat.le_succ N)) = homOfLE h ≫ homOfLE (Nat.le_succ N) from
        Subsingleton.elim _ _, Functor.map_comp, diagram_evalAt_map_succ]
      exact congrArg Sum.inl hs
    · refine ⟨N, le_refl _, s, ?_⟩
      rw [show homOfLE (le_refl (N + 1)) = 𝟙 (N + 1) from Subsingleton.elim _ _,
        (diagram B sel ⋙ evalAt V m).map_id]
      rfl

variable (B sel) in
/-- The cell decomposition of the simplices of `W`. -/
def cellDecomp (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (s : Σ k, CellSimplices B sel k V m) : ((resolution B sel).obj V).obj m :=
  ((stageι B sel (s.1 + 1)).app V).app m (Sum.inr s.2 : _ ⊕ _)

/-- **Every simplex of `W` is uniquely a restricted degeneracy of a cell.** -/
theorem cellDecomp_bijective (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) : Function.Bijective (cellDecomp B sel V m) := by
  constructor
  · rintro ⟨k, s⟩ ⟨k', s'⟩ h
    let N := max (k + 1) (k' + 1)
    have h1 := stageι_map V m (le_max_left (k + 1) (k' + 1)) (Sum.inr s : _ ⊕ _)
    have h2 := stageι_map V m (le_max_right (k + 1) (k' + 1)) (Sum.inr s' : _ ⊕ _)
    have := stageι_injective N V m (h1.trans (h.trans h2.symm))
    have e := congrArg (decode V m N) this
    rw [decode_map, decode_map] at e
    exact e
  · intro x
    obtain ⟨y, rfl⟩ := stageι_surjective (m.unop.len + 1) V m (Nat.lt_succ_self _) x
    obtain ⟨k, h, s, rfl⟩ := exists_map V m _ y
    exact ⟨⟨k, s⟩, (stageι_map V m h _).symm⟩

theorem stageι_naturality_apply (k : ℕ) {V V' : Cᵒᵖ} (φ : V ⟶ V') (m : SimplexCategoryᵒᵖ)
    (z : ((stage B sel k).X.obj V).obj m) :
    ((resolution B sel).map φ).app m (((stageι B sel k).app V).app m z) =
      ((stageι B sel k).app V').app m (((stage B sel k).X.map φ).app m z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ((stageι B sel k).naturality φ) m) z).symm

theorem levels_isCoproduct (m : ℕ) :
    IsCoproductOfRepresentables ((levels (resolution B sel)).obj (op ⦋m⦌)) := by
  refine isCoproductOfRepresentables_of_bijective _
    (I := Σ k, Σ _ : (sel (stage B sel k) k).indices,
      {A : ⦋m⦌ ⟶ ⦋k⦌ // Function.Surjective A.toOrderHom})
    (fun i => (picked sel i.2.1).1)
    (fun i => ((stageι B sel (i.1 + 1)).app _).app _ (Sum.inr ⟨i.2.1, 𝟙 _, i.2.2⟩ : _ ⊕ _)) (fun V => ?_)
  let e : (Σ i : (Σ k, Σ c : (sel (stage B sel k) k).indices,
      {A : ⦋m⦌ ⟶ ⦋k⦌ // Function.Surjective A.toOrderHom}), V.unop ⟶ (picked sel i.2.1).1) ≃
      Σ k, CellSimplices B sel k V (op ⦋m⦌) :=
    { toFun y := ⟨y.1.1, y.1.2.1, y.2, y.1.2.2⟩
      invFun s := ⟨⟨s.1, s.2.1, s.2.2.2⟩, s.2.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine bijective_of_eq_comp (cellDecomp B sel V (op ⦋m⦌)) e
    (cellDecomp_bijective (B := B) (sel := sel) V _) ?_
  rintro ⟨⟨k, c, A, hA⟩, g⟩
  refine (stageι_naturality_apply (k + 1) g.op _ _).trans ?_
  change ((stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨c, g ≫ 𝟙 _, A, hA⟩ : _ ⊕ _) =
    ((stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨c, g, A, hA⟩ : _ ⊕ _)
  exact congrArg (fun h => ((stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨c, h, A, hA⟩ : _ ⊕ _)) (Category.comp_id g)

variable (B sel) in
/-- The nondegenerate part of `W` in dimension `k`. -/
def nondegenerate (k : ℕ) : Cᵒᵖ ⥤ Type u where
  obj V := Σ c : (sel (stage B sel k) k).indices, V.unop ⟶ (picked sel c).1
  map {V V'} φ := TypeCat.ofHom fun (y : Σ c : (sel (stage B sel k) k).indices, V.unop ⟶ (picked sel c).1) =>
    (⟨y.1, φ.unop ≫ y.2⟩ : Σ c : (sel (stage B sel k) k).indices, V'.unop ⟶ (picked sel c).1)
  map_id V := types_hom_ext fun y => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp
  map_comp φ ψ := types_hom_ext fun y => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp

variable (B sel) in
/-- The inclusion of the nondegenerate part. -/
def nondegenerateι (k : ℕ) : nondegenerate B sel k ⟶ (levels (resolution B sel)).obj (op ⦋k⦌) where
  app V := TypeCat.ofHom fun y =>
    ((stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨y.1, y.2, 𝟙 _, surj_id k⟩ : _ ⊕ _)
  naturality V V' φ := types_hom_ext fun y => by
    exact (stageι_naturality_apply (k + 1) φ (op ⦋k⦌)
      (Sum.inr ⟨y.1, y.2, 𝟙 _, surj_id k⟩ : _ ⊕ _)).symm

variable (B sel) in
/-- **The splitting of `W`.** -/
def splitting : (levels (resolution B sel)).Splitting where
  N := nondegenerate B sel
  ι := nondegenerateι B sel
  isColimit' Δ := isColimitOfBijective _ (fun V => by
    let e : (Σ A : SimplicialObject.Splitting.IndexSet Δ, (nondegenerate B sel A.1.unop.len).obj V) ≃
        Σ k, CellSimplices B sel k V Δ :=
      { toFun x := ⟨x.1.1.unop.len, x.2.1, x.2.2, x.1.e, epi_surj _⟩
        invFun s := ⟨⟨op ⦋s.1⦌, s.2.2.2.1,
          SimplexCategory.epi_iff_surjective.2 s.2.2.2.2⟩, s.2.1, s.2.2.1⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    refine bijective_of_eq_comp (cellDecomp B sel V Δ) e (cellDecomp_bijective (B := B) (sel := sel) V Δ) ?_
    rintro ⟨A, c, g⟩
    change ((resolution B sel).obj V).map A.e.op (((stageι B sel (A.1.unop.len + 1)).app V).app _
        (Sum.inr ⟨c, g, 𝟙 _, surj_id _⟩ : _ ⊕ _)) =
      ((stageι B sel (A.1.unop.len + 1)).app V).app Δ (Sum.inr ⟨c, g, A.e, epi_surj _⟩ : _ ⊕ _)
    refine (NatTrans.naturality_apply _ A.e.op _).symm.trans ?_
    change ((stageι B sel (A.1.unop.len + 1)).app V).app Δ
      (attachMap (stage B sel A.1.unop.len).X
        (fun c : (sel (stage B sel A.1.unop.len) A.1.unop.len).indices => (picked sel c).1)
        A.1.unop.len (fun c => (picked sel c).2.1) V A.e.op (Sum.inr ⟨c, g, 𝟙 _, surj_id _⟩)) = _
    rw [attachMap_inr_pos (stage B sel A.1.unop.len).X
      (fun c : (sel (stage B sel A.1.unop.len) A.1.unop.len).indices => (picked sel c).1) A.1.unop.len (fun c => (picked sel c).2.1)
      V A.e.op c g _ _ (by simpa using epi_surj A.e)]
    simp only [Quiver.Hom.unop_op, Category.comp_id]
    rfl)

theorem nondegenerate_isCoproduct (k : ℕ) : IsCoproductOfRepresentables (nondegenerate B sel k) := by
  refine isCoproductOfRepresentables_of_bijective _ (fun c : (sel (stage B sel k) k).indices => (picked sel c).1)
    (fun c => ⟨c, 𝟙 _⟩) (fun V => ?_)
  refine bijective_of_eq_comp id (Equiv.refl _) Function.bijective_id ?_
  rintro ⟨c, g⟩
  exact Sigma.ext rfl (heq_of_eq (Category.comp_id g))

end Assembly

/-- The original resolution attaches every actual filler. -/
def allCells (B : Cᵒᵖ ⥤ SSet.{u}) : Assembly.Selection B :=
  fun S n => ⟨Cell S n, id⟩

@[expose] public section

open HypercoverFiniteRefinement StrictLocalLifting

variable {B : Cᵒᵖ ⥤ SSet.{u}}

/-- Attach all `n`-cells to a stage. -/
def Stage.next (S : Stage B) (n : ℕ) : Stage B :=
  Assembly.next S n (allCells B S n)

/-- The stages: `stage B k` has the cells of dimension `< k`. -/
def stage (B : Cᵒᵖ ⥤ SSet.{u}) (k : ℕ) : Stage B :=
  Assembly.stage B (allCells B) k

variable (B) in
/-- The transition maps. -/
def transition (k : ℕ) : (stage B k).X ⟶ (stage B (k + 1)).X :=
  Assembly.transition B (allCells B) k

variable (B) in
/-- The sequential diagram of stages. -/
def diagram : ℕ ⥤ (Cᵒᵖ ⥤ SSet.{u}) :=
  Assembly.diagram B (allCells B)

variable (B) in
/-- **The resolution** `W`: the union of the stages. -/
def resolution : Cᵒᵖ ⥤ SSet.{u} :=
  Assembly.resolution B (allCells B)

variable (B) in
/-- The stage inclusions. -/
def stageι (k : ℕ) : (stage B k).X ⟶ resolution B :=
  Assembly.stageι B (allCells B) k

theorem transition_r (k : ℕ) : transition B k ≫ (stage B (k + 1)).r = (stage B k).r :=
  Assembly.transition_r (sel := allCells B) k

theorem diagram_map_succ' (k : ℕ) :
    (diagram B).map (homOfLE (Nat.le_succ k)) = transition B k :=
  Assembly.diagram_map_succ' (sel := allCells B) k

variable (B) in
/-- The map `W ⟶ B`. -/
def toBase : resolution B ⟶ B :=
  Assembly.toBase B (allCells B)

theorem stageι_toBase (k : ℕ) : stageι B k ≫ toBase B = (stage B k).r :=
  Assembly.stageι_toBase (sel := allCells B) k

theorem transition_stageι (k : ℕ) : transition B k ≫ stageι B (k + 1) = stageι B k :=
  Assembly.transition_stageι (sel := allCells B) k

theorem diagram_evalAt_map_succ (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (k : ℕ) :
    (diagram B ⋙ evalAt V m).map (homOfLE (Nat.le_succ k)) =
      (TypeCat.ofHom Sum.inl : (diagram B ⋙ evalAt V m).obj k ⟶ (diagram B ⋙ evalAt V m).obj (k + 1)) :=
  Assembly.diagram_evalAt_map_succ (sel := allCells B) V m k

/-- Evaluation of the colimit cocone is a colimit. -/
def isColimit_evalAt (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    IsColimit ((evalAt V m).mapCocone (colimit.cocone (diagram B))) :=
  Assembly.isColimit_evalAt (sel := allCells B) V m

theorem stageι_injective (k : ℕ) (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((stageι B k).app V).app m) :=
  Assembly.stageι_injective (sel := allCells B) k V m

theorem stageι_surjective (k : ℕ) (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (h : m.unop.len < k) :
    Function.Surjective (((stageι B k).app V).app m) :=
  Assembly.stageι_surjective (sel := allCells B) k V m h

theorem stageι_map (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) {i j : ℕ} (h : i ≤ j)
    (y : ((stage B i).X.obj V).obj m) :
    ((stageι B j).app V).app m ((diagram B ⋙ evalAt V m).map (homOfLE h) y) =
      ((stageι B i).app V).app m y :=
  Assembly.stageι_map (sel := allCells B) V m h y

/-- The characteristic simplex of a cell, in the next stage. -/
def cellChi {n : ℕ} (c : Cell (stage B n) n) : Δ[n] ⟶ (stage B (n + 1)).X.obj (op c.1) :=
  Assembly.cellChi (sel := allCells B) c

theorem cellChi_boundary {n : ℕ} (c : Cell (stage B n) n) :
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ cellChi c = c.2.1 ≫ (transition B n).app (op c.1) :=
  Assembly.cellChi_boundary (sel := allCells B) c

theorem cellChi_r {n : ℕ} (c : Cell (stage B n) n) :
    cellChi c ≫ (stage B (n + 1)).r.app (op c.1) = c.2.2.1 :=
  Assembly.cellChi_r (sel := allCells B) c

/-- Each cell gives an actual filler in `W`. -/
theorem cell_lift {n : ℕ} (c : Cell (stage B n) n) :
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ (cellChi c ≫ (stageι B (n + 1)).app (op c.1)) =
        c.2.1 ≫ (stageι B n).app (op c.1) ∧
      (cellChi c ≫ (stageι B (n + 1)).app (op c.1)) ≫ (toBase B).app (op c.1) = c.2.2.1 :=
  Assembly.cell_lift (sel := allCells B) c

/-- **`W ⟶ B` is an objectwise trivial fibration.** -/
theorem exists_toBase_lift {T : C} {n : ℕ} (β : (∂Δ[n] : SSet.{u}) ⟶ (resolution B).obj (op T))
    (b : Δ[n] ⟶ B.obj (op T))
    (w : β ≫ (toBase B).app (op T) = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b) :
    ∃ ℓ : Δ[n] ⟶ (resolution B).obj (op T),
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ ℓ = β ∧ ℓ ≫ (toBase B).app (op T) = b := by
  obtain ⟨β', hβ'⟩ := exists_boundary_lift ((stageι B n).app (op T))
    (fun m => stageι_injective n (op T) m) (fun m hm => stageι_surjective n (op T) (op ⦋m⦌) hm) β
  have hw' : β' ≫ (stage B n).r.app (op T) =
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b := by
    rw [← stageι_toBase, NatTrans.comp_app, ← Category.assoc, hβ', w]
  obtain ⟨h1, h2⟩ := cell_lift (B := B) (⟨T, β', b, hw'⟩ : Cell (stage B n) n)
  exact ⟨_, h1.trans hβ', h2⟩

/-- `W ⟶ B` is a strict local acyclic fibration for every topology. -/
theorem strictLocalAcyclic_toBase (J : GrothendieckTopology C) : StrictLocalAcyclic J (toBase B) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b hab
  refine ⟨⊤, J.top_mem T, fun V g _ => ?_⟩
  obtain ⟨ℓ, h1, h2⟩ := exists_toBase_lift (a ≫ (resolution B).map g.op) (b ≫ B.map g.op) (by
    rw [Category.assoc, (toBase B).naturality, ← Category.assoc, hab, Category.assoc])
  exact ⟨ℓ, h1, h2⟩

/-! #### The levels of `W` -/

variable (B) in
/-- Nondegenerate simplices of `W` of dimension `k` over `V`, as a family over levels `m`. -/
abbrev CellSimplices (k : ℕ) (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) : Type u :=
  Assembly.CellSimplices B (allCells B) k V m

/-- Read off the cell of a simplex of a stage. -/
def decode (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    ∀ N : ℕ, ((stage B N).X.obj V).obj m → (Σ k, CellSimplices B k V m) :=
  Assembly.decode (sel := allCells B) V m

theorem decode_map (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (k : ℕ) (s : CellSimplices B k V m) {N : ℕ}
    (h : k + 1 ≤ N) :
    decode V m N ((diagram B ⋙ evalAt V m).map (homOfLE h) (Sum.inr s : _ ⊕ _)) = ⟨k, s⟩ :=
  Assembly.decode_map (sel := allCells B) V m k s h

theorem exists_map (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    ∀ (N : ℕ) (y : ((stage B N).X.obj V).obj m), ∃ (k : ℕ) (h : k + 1 ≤ N) (s : CellSimplices B k V m),
      ((diagram B ⋙ evalAt V m).map (homOfLE h) (Sum.inr s : _ ⊕ _) = y) :=
  Assembly.exists_map (sel := allCells B) V m

variable (B) in
/-- The cell decomposition of the simplices of `W`. -/
def cellDecomp (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (s : Σ k, CellSimplices B k V m) : ((resolution B).obj V).obj m :=
  Assembly.cellDecomp B (allCells B) V m s

/-- **Every simplex of `W` is uniquely a restricted degeneracy of a cell.** -/
theorem cellDecomp_bijective (V : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) : Function.Bijective (cellDecomp B V m) :=
  Assembly.cellDecomp_bijective (sel := allCells B) V m

theorem stageι_naturality_apply (k : ℕ) {V V' : Cᵒᵖ} (φ : V ⟶ V') (m : SimplexCategoryᵒᵖ)
    (z : ((stage B k).X.obj V).obj m) :
    ((resolution B).map φ).app m (((stageι B k).app V).app m z) =
      ((stageι B k).app V').app m (((stage B k).X.map φ).app m z) :=
  Assembly.stageι_naturality_apply (sel := allCells B) k φ m z

theorem levels_isCoproduct (m : ℕ) :
    IsCoproductOfRepresentables ((levels (resolution B)).obj (op ⦋m⦌)) :=
  Assembly.levels_isCoproduct (sel := allCells B) m

variable (B) in
/-- The nondegenerate part of `W` in dimension `k`. -/
def nondegenerate (k : ℕ) : Cᵒᵖ ⥤ Type u :=
  Assembly.nondegenerate B (allCells B) k

variable (B) in
/-- The inclusion of the nondegenerate part. -/
def nondegenerateι (k : ℕ) : nondegenerate B k ⟶ (levels (resolution B)).obj (op ⦋k⦌) :=
  Assembly.nondegenerateι B (allCells B) k

variable (B) in
/-- **The splitting of `W`.** -/
def splitting : (levels (resolution B)).Splitting :=
  Assembly.splitting B (allCells B)

theorem nondegenerate_isCoproduct (k : ℕ) : IsCoproductOfRepresentables (nondegenerate B k) :=
  Assembly.nondegenerate_isCoproduct (sel := allCells B) k

/-- **Split resolution.** Every simplicial presheaf receives an objectwise trivial fibration
from a split simplicial presheaf whose levels and nondegenerate parts are coproducts of
representables. -/
theorem isSplitHypercover_toBase_comp (J : GrothendieckTopology C) {X : C}
    (q : B ⟶ representableSSet X) (hq : StrictLocalAcyclic J q) :
    IsSplitHypercover J (toBase B ≫ q) :=
  ⟨⟨(strictLocalAcyclic_toBase J).comp hq, levels_isCoproduct⟩, splitting B, fun k => nondegenerate_isCoproduct (B := B) k⟩

/-- **Split resolutions exist** over every object of every small site. -/
theorem hasSplitResolutions (J : GrothendieckTopology C) (X : C) :
    HypercoverFiniteRefinement.HasSplitResolutions J X :=
  fun E q hq => ⟨resolution E, toBase E ≫ q, toBase E, isSplitHypercover_toBase_comp J q hq, rfl⟩

section Refinement

open HypercoverFiniteRefinement StrictLocalLifting MonoidalCategory

variable (J : GrothendieckTopology C) {X : C} {U F G : Cᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}}

/-- **Strict finite-parameter hypercover refinement, unconditional** (DHI Proposition 5.1,
the input to HTT Example 7.1.6.9(2)). -/
theorem exists_split_refinement_unconditional
    (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (f : F ⟶ G) (hf : StrictLocalAcyclic J f) (i : K ⟶ L) [Mono i] [L.Finite]
    (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) :
    ∃ (W : Cᵒᵖ ⥤ SSet.{u}) (q : W ⟶ representableSSet X) (r : W ⟶ U)
      (ℓ : presheafTensor W L ⟶ F),
      IsSplitHypercover J q ∧ r ≫ p = q ∧
        presheafTensorMapRight W i ≫ ℓ = presheafTensorMapLeft r K ≫ top ∧
        ℓ ≫ f = presheafTensorMapLeft r L ≫ bot :=
  exists_split_refinement J (hasSplitResolutions J X) p hp f hf i top bot w

/-- **Common split refinement.** Two strict local acyclic fibrations over `yX` (for instance two
hypercovers) are refined by a single split hypercover. -/
theorem exists_common_split_refinement {U₁ U₂ : Cᵒᵖ ⥤ SSet.{u}}
    (p₁ : U₁ ⟶ representableSSet X) (hp₁ : StrictLocalAcyclic J p₁)
    (p₂ : U₂ ⟶ representableSSet X) (hp₂ : StrictLocalAcyclic J p₂) :
    ∃ (W : Cᵒᵖ ⥤ SSet.{u}) (q : W ⟶ representableSSet X) (r₁ : W ⟶ U₁) (r₂ : W ⟶ U₂),
      IsSplitHypercover J q ∧ r₁ ≫ p₁ = q ∧ r₂ ≫ p₂ = q := by
  have hfst : StrictLocalAcyclic J (pullback.fst p₁ p₂) :=
    StrictLocalAcyclic.of_isPullback (fun T =>
      ((IsPullback.of_hasPullback p₁ p₂).flip.map ((evaluation _ _).obj T))) hp₂
  obtain ⟨W, q, r, hq, hr⟩ := hasSplitResolutions J X _ _ (hfst.comp hp₁)
  refine ⟨W, q, r ≫ pullback.fst p₁ p₂, r ≫ pullback.snd p₁ p₂, hq, ?_, ?_⟩
  · rw [Category.assoc, hr]
  · rw [Category.assoc, ← pullback.condition, hr]

end Refinement

end

end

end HigherToposTheory.SplitHypercoverResolution
