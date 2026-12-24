module

public import HigherToposTheory.Chapter1.AbelianCrossedModules
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import all HigherToposTheory.Chapter1.SpacesComponents

/-!
# The coherent nerve of the simplicial category of a crossed module

Let `K` be a crossed module of abelian groups with boundary `∂`, and let `K.coherentNerve` be the
coherent nerve of the simplicial category `K.Delooping` with one object. A simplicial functor from a
thickened linear order to `K.Delooping` gives an object `gₐᵦ` for each `a ≤ b` and an arrow
`xₐᵦ꜀ : gₐ꜀ ⟶ gₐᵦ + gᵦ꜀` for each `a ≤ b ≤ c`. The first comes from the direct path from `a` to `b`,
the second from the inclusion of the direct path from `a` to `c` in the path through `b`. The arrows
satisfy the twisted cocycle condition

`x_{abd} + g_{ab} • x_{bcd} = x_{acd} + x_{abc}`.

An edge of the nerve has an underlying object of the groupoid (`edgeBase`), and two edges agree in
the homotopy category exactly when their objects differ by a boundary (`homMk_eq_iff`).

An involution `e` in an ordinary category gives a simplex `(e, e, e)` of dimension three of the
nerve. Its shape is recorded in `IsInvolutionSimplex` and is preserved by all maps of simplicial
sets. In the coherent nerve of `K` such a simplex on an edge with object `g` gives an arrow
`x : 0 ⟶ g + g` with `g • x = x` (`exists_boundary_of_isInvolutionSimplex`). This is a condition on
`g`: for a general choice of `x`, the arrows `x` and `g • x` differ by an element of the kernel of
the boundary map. It is the value at `(g, g, g)` of the associator of an equivalent skeletal
monoidal groupoid. The result `exists_nontrivial_fixed_of_faithful` compares two crossed modules. It
is used for [HTT Remark 1.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=36), April
2017, printed p. 18, in `HigherToposTheory.Chapter4.HomotopyCategoryCounterexample`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

namespace AbelianCrossedModule

variable {K : AbelianCrossedModule.{u}} {J L : Type u} [LinearOrder J] [LinearOrder L]

private theorem inclusion_eq {i j : SimplicialThickening J} {p q : i ⟶ j} (r t : p ⟶ q) :
    r = t :=
  InducedCategory.hom_ext (Subsingleton.elim _ _)

section Values

variable (F : EnrichedFunctor SSet.{u} (SimplicialThickening J) K.Delooping)

/-- The simplex given by a chain of paths. -/
private def chainValue {i j : SimplicialThickening J} {n : ℕ} (c : ComposableArrows (i ⟶ j) n) :
    K.Simplex (Fin (n + 1)) :=
  (F.map i j).app (op ⦋n⦌) c

/-- The object given by a path. -/
private def pathValue {i j : SimplicialThickening J} (p : i ⟶ j) : K.Base :=
  (chainValue F (ComposableArrows.mk₀ p)).base 0

/-- The arrow given by an inclusion of paths. -/
private def inclusionValue {i j : SimplicialThickening J} {p q : i ⟶ j} (r : p ⟶ q) : K.Fiber :=
  (chainValue F (ComposableArrows.mk₁ r)).fiber 0 1

variable {F} {i j k : SimplicialThickening J}

private theorem chainValue_base {n : ℕ} (c : ComposableArrows (i ⟶ j) n) (a : Fin (n + 1)) :
    (chainValue F c).base a = pathValue F (c.obj a) := by
  have h := (F.map i j).naturality_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op c
  refine (congrArg (fun s : K.Simplex (Fin 1) ↦ s.base 0) h).symm.trans ?_
  exact congrArg (fun c ↦ (chainValue F c).base 0) (ComposableArrows.ext₀ rfl)

private theorem chainValue_fiber {n : ℕ} (c : ComposableArrows (i ⟶ j) n) {a b : Fin (n + 1)}
    (hab : a ≤ b) : (chainValue F c).fiber a b = inclusionValue F (c.map (homOfLE hab)) := by
  have h := (F.map i j).naturality_apply (SimplexCategory.mkOfLe a b hab).op c
  refine (congrArg (fun s : K.Simplex (Fin 2) ↦ s.fiber 0 1) h).symm.trans ?_
  refine congrArg (fun c ↦ (chainValue F c).fiber 0 1) ?_
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

private theorem pathValue_target {p q : i ⟶ j} (r : p ⟶ q) :
    pathValue F q = K.boundary (inclusionValue F r) + pathValue F p := by
  have h := (chainValue F (ComposableArrows.mk₁ r)).base_eq 0 1
  rwa [chainValue_base, chainValue_base] at h

private theorem inclusionValue_comp {p q s : i ⟶ j} (r : p ⟶ q) (t : q ⟶ s) :
    inclusionValue F (r ≫ t) = inclusionValue F r + inclusionValue F t := by
  have h := (chainValue F (ComposableArrows.mk₂ r t)).cocycle 0 1 2
  rw [chainValue_fiber _ (by decide : (0 : Fin 3) ≤ 1),
    chainValue_fiber _ (by decide : (1 : Fin 3) ≤ 2),
    chainValue_fiber _ (by decide : (0 : Fin 3) ≤ 2)] at h
  exact h.symm

private theorem inclusionValue_eq_zero {p q : i ⟶ j} (r : p ⟶ q) (h : p = q) :
    inclusionValue F r = 0 := by
  subst h
  have := inclusionValue_comp (F := F) r r
  rw [show r ≫ r = r from inclusion_eq _ _] at this
  exact left_eq_add.1 this

private theorem chainValue_comp {n : ℕ} (c : ComposableArrows (i ⟶ j) n)
    (d : ComposableArrows (j ⟶ k) n) :
    chainValue F (c.prod' d ⋙ SimplicialThickening.compFunctor i j k) =
      chainValue F c + chainValue F d := by
  have h := congr_app (F.map_comp i j k) (op ⦋n⦌)
  exact ConcreteCategory.congr_hom h
    (show ((i ⟶[SSet.{u}] j) ⊗ (j ⟶[SSet.{u}] k)).obj (op ⦋n⦌) from ⟨c, d⟩)

private theorem pathValue_comp (p : i ⟶ j) (q : j ⟶ k) :
    pathValue F (p ≫ q) = pathValue F p + pathValue F q := by
  have h := congrArg (fun s ↦ Simplex.base s 0)
    (chainValue_comp (F := F) (ComposableArrows.mk₀ p) (ComposableArrows.mk₀ q))
  exact (chainValue_base _ 0).symm.trans h

private theorem pathValue_id (i : SimplicialThickening J) : pathValue F (𝟙 i) = 0 := by
  have h := pathValue_comp (F := F) (𝟙 i) (𝟙 i)
  rw [Category.id_comp] at h
  exact left_eq_add.1 h

private theorem inclusionValue_whisker {p p' : i ⟶ j} {q q' : j ⟶ k} (r : p ⟶ p') (t : q ⟶ q')
    (s : p ≫ q ⟶ p' ≫ q') : inclusionValue F s =
      inclusionValue F r + K.act (pathValue F p) (inclusionValue F t) := by
  have h := congrArg (fun s ↦ Simplex.fiber s 0 1)
    (chainValue_comp (F := F) (ComposableArrows.mk₁ r) (ComposableArrows.mk₁ t))
  rw [chainValue_fiber _ (by decide : (0 : Fin 2) ≤ 1)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [Simplex.add_fiber, chainValue_base]
    rfl

/-- Values of the restriction along a monotone map. -/
private theorem pathValue_functor (α : L →o J) {a b : SimplicialThickening L} (p : a ⟶ b) :
    pathValue ((SimplicialThickening.functor α).comp SSet.{u} F) p =
      pathValue F ((SimplicialThickening.functorMap α a b).obj p) :=
  congrArg (fun c ↦ (chainValue F c).base 0)
    (nerveMap_app_mk₀ (SimplicialThickening.functorMap α a b) p)

private theorem inclusionValue_functor (α : L →o J) {a b : SimplicialThickening L} {p q : a ⟶ b}
    (r : p ⟶ q) :
    inclusionValue ((SimplicialThickening.functor α).comp SSet.{u} F) r =
      inclusionValue F ((SimplicialThickening.functorMap α a b).map r) :=
  congrArg (fun c ↦ (chainValue F c).fiber 0 1)
    (nerveMap_app_mk₁ (SimplicialThickening.functorMap α a b) r)

/-! ### The cocycle of a functor -/

variable (F) {a b c d : J}

/-- The direct path. -/
private abbrev direct (hab : a ≤ b) : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b :=
  thickeningEndpointPath a b hab

/-- The inclusion of the direct path from `a` to `c` in the path through `b`. -/
private def detour (hab : a ≤ b) (hbc : b ≤ c) :
    direct (hab.trans hbc) ⟶ direct hab ≫ direct hbc := by
  refine ⟨⟨⟨?_⟩⟩⟩
  rintro _ (rfl | rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The object which a simplicial functor on a thickening assigns to `a ≤ b`. -/
private def cochainBase (hab : a ≤ b) : K.Base := pathValue F (direct hab)

/-- The arrow which a simplicial functor on a thickening assigns to `a ≤ b ≤ c`. -/
private def cochainFiber (hab : a ≤ b) (hbc : b ≤ c) : K.Fiber := inclusionValue F (detour hab hbc)

private theorem cochainBase_add (hab : a ≤ b) (hbc : b ≤ c) :
    cochainBase F hab + cochainBase F hbc =
      K.boundary (cochainFiber F hab hbc) + cochainBase F (hab.trans hbc) :=
  (pathValue_comp _ _).symm.trans (pathValue_target _)

/-- The cocycle condition. -/
private theorem cochainFiber_cocycle (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cochainFiber F hab (hbc.trans hcd) + K.act (cochainBase F hab) (cochainFiber F hbc hcd) =
      cochainFiber F (hab.trans hbc) hcd + cochainFiber F hab hbc := by
  let f₁ : direct hab ≫ direct (hbc.trans hcd) ⟶ direct hab ≫ direct hbc ≫ direct hcd :=
    (SimplicialThickening.compFunctor _ _ _).map (𝟙 (direct hab) ×ₘ detour hbc hcd)
  let f₂ : direct (hab.trans hbc) ≫ direct hcd ⟶ (direct hab ≫ direct hbc) ≫ direct hcd :=
    (SimplicialThickening.compFunctor _ _ _).map (detour hab hbc ×ₘ 𝟙 (direct hcd))
  have h₁ := inclusionValue_whisker (F := F) (𝟙 (direct hab)) (detour hbc hcd) f₁
  have h₂ := inclusionValue_whisker (F := F) (detour hab hbc) (𝟙 (direct hcd)) f₂
  rw [inclusionValue_eq_zero _ rfl, zero_add] at h₁
  rw [inclusionValue_eq_zero (𝟙 (direct hcd)) rfl, map_zero, add_zero] at h₂
  have h := congrArg (inclusionValue F) (inclusion_eq
    ((detour hab (hbc.trans hcd) ≫ f₁) ≫ eqToHom (Category.assoc _ _ _).symm)
    (detour (hab.trans hbc) hcd ≫ f₂))
  rw [inclusionValue_comp, inclusionValue_comp, inclusionValue_comp, h₁, h₂,
    inclusionValue_eq_zero (eqToHom _) (Category.assoc _ _ _).symm, add_zero] at h
  exact h

private theorem cochainBase_self : cochainBase F (le_refl a) = 0 := by
  refine Eq.trans (congrArg (pathValue F) ?_) (pathValue_id (F := F) ⟨a⟩)
  exact SimplicialThickening.Path.ext (Set.pair_eq_singleton a)

private theorem cochainFiber_self_left (hab : a ≤ b) : cochainFiber F (le_refl a) hab = 0 := by
  refine inclusionValue_eq_zero _ (SimplicialThickening.Path.ext ?_)
  change ({a, b} : Set J) = {a, a} ∪ {a, b}
  simp

private theorem cochainFiber_self_right (hab : a ≤ b) : cochainFiber F hab (le_refl b) = 0 := by
  refine inclusionValue_eq_zero _ (SimplicialThickening.Path.ext ?_)
  change ({a, b} : Set J) = {a, b} ∪ {b, b}
  simp

variable {a b c : L} (α : L →o J)

private theorem functorMap_direct (hab : a ≤ b) :
    (SimplicialThickening.functorMap α ⟨a⟩ ⟨b⟩).obj (direct hab) = direct (α.monotone hab) :=
  SimplicialThickening.Path.ext (Set.image_pair α a b)

private theorem cochainBase_functor (hab : a ≤ b) :
    cochainBase ((SimplicialThickening.functor α).comp SSet.{u} F) hab =
      cochainBase F (α.monotone hab) :=
  (pathValue_functor α _).trans (congrArg (pathValue F) (functorMap_direct α hab))

private theorem cochainFiber_functor (hab : a ≤ b) (hbc : b ≤ c) :
    cochainFiber ((SimplicialThickening.functor α).comp SSet.{u} F) hab hbc =
      cochainFiber F (α.monotone hab) (α.monotone hbc) := by
  have h := functorMap_direct α (hab.trans hbc)
  have h' : (SimplicialThickening.functorMap α ⟨a⟩ ⟨c⟩).obj (direct hab ≫ direct hbc) =
      direct (α.monotone hab) ≫ direct (α.monotone hbc) := by
    refine SimplicialThickening.Path.ext ((Set.image_union α _ _).trans ?_)
    exact congrArg₂ _ (Set.image_pair α a b) (Set.image_pair α b c)
  refine (inclusionValue_functor α _).trans ?_
  have e := congrArg (inclusionValue F) (inclusion_eq
    ((SimplicialThickening.functorMap α ⟨a⟩ ⟨c⟩).map (detour hab hbc))
    ((eqToHom h ≫ detour (α.monotone hab) (α.monotone hbc)) ≫ eqToHom h'.symm))
  rwa [inclusionValue_comp, inclusionValue_comp, inclusionValue_eq_zero (eqToHom h) h,
    inclusionValue_eq_zero (eqToHom _) h'.symm, zero_add, add_zero] at e

end Values

/-! ### Simplices of the nerve -/

section Nerve

/-- A simplex `σ` of dimension three exhibiting the edge `e` as an involution: its faces `0` and `3`
are equal, with first edge `e`, and its other two faces are the degenerate triangles on `e`. This is
the shape of the simplex `(e, e, e)` in the nerve of a category in which `e` is an involution. -/
structure IsInvolutionSimplex {X : SSet.{u}} (e : X _⦋1⦌) (σ : X _⦋3⦌) : Prop where
  edge : X.δ 2 (X.δ 3 σ) = e
  outer : X.δ 0 σ = X.δ 3 σ
  first : X.δ 1 σ = X.σ 0 e
  second : X.δ 2 σ = X.σ 1 e

theorem IsInvolutionSimplex.map {X Y : SSet.{u}} {e : X _⦋1⦌} {σ : X _⦋3⦌}
    (h : IsInvolutionSimplex e σ) (φ : X ⟶ Y) :
    IsInvolutionSimplex (φ.app _ e) (φ.app _ σ) where
  edge := by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, h.edge]
  outer := by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, h.outer]
  first := by
    rw [← SSet.δ_naturality_apply, ← SSet.σ_naturality_apply, h.first]
  second := by
    rw [← SSet.δ_naturality_apply, ← SSet.σ_naturality_apply, h.second]

/-- The coherent nerve of the simplicial category of a crossed module. -/
abbrev coherentNerve (K : AbelianCrossedModule.{u}) : SSet.{u} :=
  simplicialNerveFunctor.obj K.simplicialCategory

private abbrev vertex {n : ℕ} (i : Fin (n + 1)) : ULift.{u} (Fin (n + 1)) := ⟨i⟩

/-- The object of the groupoid underlying an edge of the coherent nerve. -/
def edgeBase (e : K.coherentNerve _⦋1⦌) : K.Base :=
  cochainBase (a := vertex (n := 1) 0) (b := vertex 1) (K := K) e (by decide)

private abbrev coface {n : ℕ} (i : Fin (n + 2)) :
    ULift.{u} (Fin (n + 1)) →o ULift.{u} (Fin (n + 2)) :=
  (SimplexCategory.δ i).toOrderHom.uliftMap

private theorem cochainBase_face {n : ℕ} (σ : K.coherentNerve _⦋n + 1⦌) (i : Fin (n + 2))
    {a b : Fin (n + 1)} (hab : vertex.{u} a ≤ vertex b) :
    cochainBase (K := K) (K.coherentNerve.δ i σ) hab =
      cochainBase (K := K) (a := vertex (i.succAbove a)) (b := vertex (i.succAbove b)) σ
        ((coface.{u} i).monotone hab) :=
  cochainBase_functor (K := K) σ (coface i) hab

private theorem cochainFiber_face {n : ℕ} (σ : K.coherentNerve _⦋n + 1⦌) (i : Fin (n + 2))
    {a b c : Fin (n + 1)} (hab : vertex.{u} a ≤ vertex b) (hbc : vertex.{u} b ≤ vertex c) :
    cochainFiber (K := K) (K.coherentNerve.δ i σ) hab hbc =
      cochainFiber (K := K) (a := vertex (i.succAbove a)) (b := vertex (i.succAbove b))
        (c := vertex (i.succAbove c)) σ
        ((coface.{u} i).monotone hab)
        ((coface.{u} i).monotone hbc) :=
  cochainFiber_functor (K := K) σ (coface i) hab hbc

/-- Let `σ` be an involution simplex on the edge `e` in the coherent nerve of a crossed module, and
let `g` be the object underlying `e`. The first face of `σ` gives an arrow `x : 0 ⟶ g + g`, and the
simplex says that the two products of `x` with the identity of `g` agree: `g • x = x`. -/
theorem exists_boundary_of_isInvolutionSimplex {e : K.coherentNerve _⦋1⦌}
    {σ : K.coherentNerve _⦋3⦌} (h : IsInvolutionSimplex e σ) :
    ∃ x : K.Fiber, edgeBase e + edgeBase e = K.boundary x ∧ K.act (edgeBase e) x = x := by
  have h01 : vertex.{u} (n := 2) 0 ≤ vertex 1 := by decide
  have h12 : vertex.{u} (n := 2) 1 ≤ vertex 2 := by decide
  have k01 : vertex.{u} (n := 3) 0 ≤ vertex 1 := by decide
  have k12 : vertex.{u} (n := 3) 1 ≤ vertex 2 := by decide
  have k23 : vertex.{u} (n := 3) 2 ≤ vertex 3 := by decide
  -- The two equal faces.
  have hv : cochainBase (K := K) σ k12 = cochainBase (K := K) σ k01 :=
    (cochainBase_face σ 0 h01).symm.trans
      ((congrArg (fun τ : K.coherentNerve _⦋2⦌ ↦ cochainBase (K := K) τ h01) h.outer).trans
        (cochainBase_face σ 3 h01))
  have ht : cochainFiber (K := K) σ k12 k23 = cochainFiber (K := K) σ k01 k12 :=
    (cochainFiber_face σ 0 h01 h12).symm.trans
      ((congrArg (fun τ : K.coherentNerve _⦋2⦌ ↦ cochainFiber (K := K) τ h01 h12) h.outer).trans
        (cochainFiber_face σ 3 h01 h12))
  -- The degenerate faces.
  have hv₀₂ : cochainBase (K := K) σ (k01.trans k12) = 0 :=
    (cochainBase_face σ 1 h01).symm.trans
      ((congrArg (fun τ : K.coherentNerve _⦋2⦌ ↦ cochainBase (K := K) τ h01) h.first).trans
        ((cochainBase_functor (K := K) e (SimplexCategory.σ 0).toOrderHom.uliftMap h01).trans
          (cochainBase_self (K := K) e)))
  have ht₀₂₃ : cochainFiber (K := K) σ (k01.trans k12) k23 = 0 :=
    (cochainFiber_face σ 1 h01 h12).symm.trans
      ((congrArg (fun τ : K.coherentNerve _⦋2⦌ ↦ cochainFiber (K := K) τ h01 h12) h.first).trans
        ((cochainFiber_functor (K := K) e (SimplexCategory.σ 0).toOrderHom.uliftMap h01 h12).trans
          (cochainFiber_self_left (K := K) e _)))
  have ht₀₁₃ : cochainFiber (K := K) σ k01 (k12.trans k23) = 0 :=
    (cochainFiber_face σ 2 h01 h12).symm.trans
      ((congrArg (fun τ : K.coherentNerve _⦋2⦌ ↦ cochainFiber (K := K) τ h01 h12) h.second).trans
        ((cochainFiber_functor (K := K) e (SimplexCategory.σ 1).toOrderHom.uliftMap h01 h12).trans
          (cochainFiber_self_right (K := K) e _)))
  have hg : edgeBase e = cochainBase (K := K) σ k01 :=
    (congrArg edgeBase h.edge).symm.trans <|
      (cochainBase_face _ 2 _).trans (cochainBase_face σ 3 h01)
  refine ⟨cochainFiber (K := K) σ k01 k12, ?_, ?_⟩
  · have := cochainBase_add (K := K) σ k01 k12
    rw [hv, hv₀₂, add_zero] at this
    rw [hg, this]
  · have := cochainFiber_cocycle (K := K) σ k01 k12 k23
    rw [ht₀₁₃, ht₀₂₃, ht, zero_add, zero_add] at this
    rw [hg, this]

/-! ### The homotopy category of the nerve -/

private abbrev Underlying (K : AbelianCrossedModule.{u}) := ForgetEnrichment SSet.{u} K.Delooping

/-- The object of the groupoid underlying an arrow of the underlying category. -/
private def homBase {X Y : Underlying K} (f : X ⟶ Y) : K.Base :=
  Simplex.base (K := K) ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit) 0

/-- The object of the groupoid given by a vertex of its nerve. -/
private def vertexBase (s : K.simplicialGroup _⦋0⦌) : K.Base := Simplex.base (K := K) s 0

private theorem exists_vertexBase_of_edge {s t : K.simplicialGroup _⦋0⦌} (e : Edge s t) :
    ∃ a : K.Fiber, vertexBase t = K.boundary a + vertexBase s := by
  have hs : vertexBase s = Simplex.base (K := K) e.edge 0 := congrArg vertexBase e.src_eq.symm
  have ht : vertexBase t = Simplex.base (K := K) e.edge 1 := congrArg vertexBase e.tgt_eq.symm
  exact ⟨_, by rw [hs, ht]; exact Simplex.base_eq (K := K) e.edge 0 1⟩

private theorem homBase_comp {X Y Z : Underlying K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homBase (f ≫ g) = homBase f + homBase g := by
  unfold homBase
  rw [eHomEquiv_comp]
  rfl

private theorem homBase_eqToHom {X Y : Underlying K} (h : X = Y) : homBase (eqToHom h) = 0 := by
  subst h
  unfold homBase
  rw [eqToHom_refl, eHomEquiv_id]
  rfl

private theorem homBase_simplicialNerveHom {x y : (SimplicialNerve (Underlying K)) _⦋0⦌}
    (e : Edge x y) : homBase (simplicialNerveHom e) = edgeBase (K := K) e.edge := by
  have h : homBase (simplicialNerveEdgeHom e.edge) = edgeBase (K := K) e.edge :=
    congrArg (fun f : 𝟙_ SSet.{u} ⟶ K.simplicialGroup ↦ vertexBase (f.app (op ⦋0⦌) PUnit.unit))
      (eHomEquiv_thickeningFunctorHom (C := Underlying K) e.edge thickenedIntervalPath)
  unfold simplicialNerveHom
  refine (homBase_comp _ _).trans ((congrArg₂ _ (homBase_eqToHom _) ?_).trans (zero_add _))
  exact (homBase_comp _ _).trans ((congrArg₂ _ h (homBase_eqToHom _)).trans (add_zero _))

/-- Two arrows have the same class exactly when their objects differ by a boundary. -/
private theorem simplicialHomClassFunctor_map_eq_iff {X Y : Underlying K} (f g : X ⟶ Y) :
    (simplicialHomClassFunctor (Underlying K)).map f = (simplicialHomClassFunctor _).map g ↔
      ∃ a : K.Fiber, homBase g = K.boundary a + homBase f := by
  constructor
  · intro h
    have key (s t : K.simplicialGroup _⦋0⦌) (h : Relation.EqvGen π₀Rel s t) :
        ∃ a : K.Fiber, vertexBase t = K.boundary a + vertexBase s := by
      induction h with
      | rel s t h =>
        obtain ⟨e⟩ := h
        exact exists_vertexBase_of_edge e
      | refl s => exact ⟨0, by rw [map_zero, zero_add]⟩
      | symm s t _ ih =>
        obtain ⟨a, ha⟩ := ih
        exact ⟨-a, by rw [ha, map_neg, neg_add_cancel_left]⟩
      | trans r s t _ _ ih ih' =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨b, hb⟩ := ih'
        exact ⟨b + a, by rw [hb, ha, map_add, add_assoc]⟩
    exact key _ _ ((π₀.mk_eq_mk_iff _ _).1 h)
  · rintro ⟨a, ha⟩
    let s : K.Simplex (Fin 1) := (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit
    refine simplicialHomClassFunctor_map_eq_of_edge (Edge.mk (X := K.simplicialGroup)
      ((s.pullback fun _ : Fin 2 ↦ 0).gauge fun i ↦ if i = 0 then 0 else a) ?_ ?_)
    · refine Simplex.ext (K := K) (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        change K.boundary 0 + s.base 0 = s.base 0
        rw [map_zero, zero_add]
      · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
        exact (Simplex.fiber_self _ _).trans (Simplex.fiber_self _ _).symm
    · refine Simplex.ext (K := K) (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact ha.symm
      · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
        exact (Simplex.fiber_self _ _).trans (Simplex.fiber_self _ _).symm

private theorem homMk_eq_iff' {x y : (SimplicialNerve (Underlying K)) _⦋0⦌} (e e' : Edge x y) :
    HomotopyCategory.homMk e = HomotopyCategory.homMk e' ↔
      ∃ a : K.Fiber, edgeBase (K := K) e'.edge = K.boundary a + edgeBase (K := K) e.edge := by
  rw [← homBase_simplicialNerveHom, ← homBase_simplicialNerveHom,
    ← simplicialHomClassFunctor_map_eq_iff, ← nerveHomotopyCategoryToComponents_map,
    ← nerveHomotopyCategoryToComponents_map]
  exact (Functor.map_injective_iff _ _ _).symm

/-- Two edges of the coherent nerve with the same endpoints have the same class in the homotopy
category exactly when the underlying objects of the groupoid differ by a boundary. -/
theorem homMk_eq_iff {x y : K.coherentNerve _⦋0⦌} (e e' : Edge x y) :
    HomotopyCategory.homMk e = HomotopyCategory.homMk e' ↔
      ∃ a : K.Fiber, edgeBase e'.edge = K.boundary a + edgeBase e.edge :=
  homMk_eq_iff' (K := K) e e'

/-- The arrow of the underlying category given by an object of the groupoid. -/
private def baseHom (g : K.Base) : (ForgetEnrichment.of SSet.{u} (default : K.Delooping)) ⟶
    (ForgetEnrichment.of SSet.{u} (default : K.Delooping)) :=
  ForgetEnrichment.homOf SSet.{u} (Y := (default : K.Delooping))
    { app := fun _ ↦ ↾fun _ ↦ (⟨fun _ ↦ g, fun _ _ ↦ 0, by simp, by simp⟩ : K.Simplex _)
      naturality := fun _ _ _ ↦ rfl }

private theorem homBase_baseHom (g : K.Base) : homBase (baseHom g) = g := rfl

private theorem baseHom_comp (g h : K.Base) : baseHom g ≫ baseHom h = baseHom (g + h) := by
  refine congrArg (ForgetEnrichment.homOf SSet.{u}) ?_
  ext n x
  refine Simplex.ext (K := K) rfl (funext fun i ↦ funext fun j ↦ ?_)
  exact (zero_add _).trans (map_zero (K.act g))

private theorem baseHom_zero : baseHom (0 : K.Base) = 𝟙 _ := rfl

private theorem eq_id_comp_id {C : Type u} [Category.{u} C] {X Y : C} {a b : X ⟶ Y} (h : a = b) :
    a = 𝟙 X ≫ b ≫ 𝟙 Y :=
  h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem isInvolutionSimplex_nerve {C : Type u} [Category.{u} C] {X : C} (f : X ⟶ X)
    (hf : f ≫ f = 𝟙 X) :
    IsInvolutionSimplex (X := nerve C) (ComposableArrows.mk₁ f) (ComposableArrows.mk₃ f f f) where
  edge := ComposableArrows.ext₁ rfl rfl
    (eq_id_comp_id (X := X) (Y := X) (a := f) rfl)
  outer := ComposableArrows.ext₂ (h₀ := rfl) (h₁ := rfl) (h₂ := rfl)
    (eq_id_comp_id (X := X) (Y := X) (a := f) rfl) (eq_id_comp_id (X := X) (Y := X) (a := f) rfl)
  first := ComposableArrows.ext₂ (h₀ := rfl) (h₁ := rfl) (h₂ := rfl)
    (eq_id_comp_id (X := X) (Y := X) (a := f ≫ f) hf)
    (eq_id_comp_id (X := X) (Y := X) (a := f) rfl)
  second := ComposableArrows.ext₂ (h₀ := rfl) (h₁ := rfl) (h₂ := rfl)
    (eq_id_comp_id (X := X) (Y := X) (a := f) rfl)
    (eq_id_comp_id (X := X) (Y := X) (a := f ≫ f) hf)

/-- An object `g` of the groupoid with `g + g = 0` gives an involution simplex. -/
theorem exists_isInvolutionSimplex (g : K.Base) (hg : g + g = 0) :
    ∃ (x : K.coherentNerve _⦋0⦌) (e : Edge x x) (σ : K.coherentNerve _⦋3⦌),
      edgeBase e.edge = g ∧ IsInvolutionSimplex e.edge σ := by
  refine ⟨_, simplicialNerveEdge (baseHom g), _, ?_, (isInvolutionSimplex_nerve (baseHom g)
    (by rw [baseHom_comp, hg, baseHom_zero])).map (ordinaryToSimplicialNerve (Underlying K))⟩
  refine (homBase_simplicialNerveHom _).symm.trans ?_
  exact congrArg homBase (simplicialNerveHom_simplicialNerveEdge (baseHom g))

private theorem edgeBase_id (v : K.coherentNerve _⦋0⦌) : edgeBase (Edge.id v).edge = 0 :=
  (cochainBase_functor (K := K) v (SimplexCategory.σ 0).toOrderHom.uliftMap _).trans
    (cochainBase_self (K := K) v)

/-- Let `φ` be a map between the coherent nerves of two crossed modules which is faithful on
homotopy categories, for instance a categorical equivalence. Let `g` be an object with `g + g = 0`
which is not a boundary. Then the target has an object `g'` which is not a boundary and an arrow
from `0` to `g' + g'` fixed by `g'`. -/
theorem exists_nontrivial_fixed_of_faithful {K' : AbelianCrossedModule.{u}}
    (φ : K.coherentNerve ⟶ K'.coherentNerve) [(mapHomotopyCategory φ).Faithful] (g : K.Base)
    (hg : g + g = 0) (hg' : ¬ ∃ a, g = K.boundary a) :
    ∃ (g' : K'.Base) (x : K'.Fiber), (¬ ∃ a, g' = K'.boundary a) ∧ g' + g' = K'.boundary x ∧
      K'.act g' x = x := by
  obtain ⟨v, e, σ, rfl, h⟩ := exists_isInvolutionSimplex g hg
  obtain ⟨x, hx, hx'⟩ := exists_boundary_of_isInvolutionSimplex (h.map φ)
  refine ⟨_, x, fun ⟨a, ha⟩ ↦ hg' ?_, hx, hx'⟩
  have := (homMk_eq_iff (Edge.id (φ.app _ v)) (e.map φ)).2 ⟨a, by
    rw [edgeBase_id, add_zero]
    exact ha⟩
  have h' : HomotopyCategory.homMk (Edge.id v) = HomotopyCategory.homMk e := by
    apply (mapHomotopyCategory φ).map_injective
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, ← this, Edge.map_id]
  obtain ⟨b, hb⟩ := (homMk_eq_iff _ _).1 h'
  exact ⟨b, by rw [hb, edgeBase_id, add_zero]⟩

end Nerve

end AbelianCrossedModule

end HigherToposTheory
