module

public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter2.MinimalInnerFibrations

/-!
# Monomorphisms as pullback squares

A morphism `f : x → y` of an ∞-category `C` is a monomorphism (HTT Example 5.5.6.13) exactly when
the square
```
x ──id──▶ x
│id       │f
▼         ▼
x ───f──▶ y
```
is a pullback. This is the case `k = -1` of
[HTT Lemma 5.5.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514): the diagonal
`x → x ×_y x` is then `(-2)`-truncated, that is, an equivalence.

Here the square is `minSquare f`, the map `(i, j) ↦ f (min i j)` read as an edge of the arrow
∞-category `Fun(Δ¹, C)` from the identity of `x` to `f`. Its square
(`arrowCoherentSquare`) is the cone `selfPullbackCone f` of Lemma 5.5.6.15, so being a pullback is
the Cartesian edge condition for target evaluation (HTT Lemma 6.1.1.1).

- `isMonomorphism_of_isCartesianEdge_minSquare` and, when `C` has pullbacks,
  `isMonomorphism_iff_isCartesianEdge_minSquare`.
- `isMonomorphism_of_isCartesianEdge`: `f` is a monomorphism once its base change along itself,
  `x ×_y x → x`, is an equivalence. The square `minSquare f` factors through the pullback square.
- `isEquivalenceEdge_source_of_isCartesianEdge`: base changes of equivalences are equivalences
  (HTT Remark 5.5.6.12 for `k = -2`).
- `isEquivalenceEdge_source_iff_of_isCartesianEdge`: two pullbacks of the same arrow along the
  same edge are equivalences together.

Vertices of `Fun(Δ¹, C)` are read as arrows through `arrowVertexEquiv`. The helper
`isEquivalenceEdge_comp_arrowEndpoint_zero` reads the square of an edge of `Fun(Δ¹, C)` in the
homotopy category through its two triangles.

The minimum map `MonomorphismCriteria.squareMin` restates the private `intervalMin` of
`Chapter5/FullFactorizationSystem`, which a public definition cannot use. The two triangles of the
square are compared with those of `selfPullbackCone` through the private triangle lemmas of
`Chapter6/ArrowPullbacks`. These, `uncurry_arrowVertexEquiv_symm` (`Chapter6/UniversalColimits`),
`isEquivalenceEdge_of_arrowEndpoints` (`Chapter5/FullFactorizationSystem`) and
`stdSimplex_hom_ext` (`Chapter2/MinimalInnerFibrations`) are reused through `import all`. The
private `isIso_homMk_of_edge_eq` (`Chapter5/FactorizationSystems`) is also used; it is visible
because a module in the import closure imports that file with `import all`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace MonomorphismCriteria

/-- The minimum `Δ¹ ⊗ Δ¹ ⟶ Δ¹`, defined on simplices as the pointwise minimum of the two
coordinates. It is the private `intervalMin` of `Chapter5/FullFactorizationSystem`, restated here
because `minSquare` is a public definition. -/
@[expose] def squareMin : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app d := TypeCat.ofHom fun z : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ min ((stdSimplex.objEquiv z.1).toOrderHom i)
          ((stdSimplex.objEquiv z.2).toOrderHom i),
        fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv z.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext z
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rfl

private theorem braiding_squareMin :
    (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareMin = squareMin := by
  apply stdSimplex_hom_ext
  intro v
  apply stdSimplex.ext
  intro i
  fin_cases i
  exact min_comm _ _

private theorem squareTriangle_squareMin (i : Fin 2) :
    squareTriangle.{u} i ≫ squareMin = stdSimplex.σ (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases i <;> fin_cases j <;> (with_unfolding_all rfl)

end MonomorphismCriteria

open MonomorphismCriteria

/-- The square `(i, j) ↦ f (min i j)` of an edge `f : x → y`, as an edge of `Fun(Δ¹, C)` from the
identity of `x` to `f`. Its two sides at the corner `x` are identities and its other two sides are
`f`. -/
@[expose] def minSquare {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (squareMin ≫ f)

/-- The square of `minSquare f` is the diagonal cone `selfPullbackCone f` over the cospan
`f, f` (HTT Lemma 5.5.6.15). -/
theorem arrowCoherentSquare_minSquare {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    arrowCoherentSquare (minSquare (SSet.yonedaEquiv.symm f.edge)) = selfPullbackCone f := by
  rw [arrowCoherentSquare_eq, minSquare, uncurry_curry, ← Category.assoc (β_ _ _).hom,
    braiding_squareMin]
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · rw [selfPullbackCone, LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc,
      ← Category.assoc, cospanConeProductIso_triangleZero, ← Category.assoc,
      squareTriangle_squareMin]
  · rw [selfPullbackCone, LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc,
      ← Category.assoc, cospanConeProductIso_triangleOne, ← Category.assoc,
      squareTriangle_squareMin]

/-- `minSquare f` is Cartesian for target evaluation exactly when the diagonal cone is a limit of
the cospan `f, f`. -/
theorem isCartesianEdge_minSquare_iff {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}
    (f : SSet.Edge c d) :
    IsCartesianEdge (arrowEndpoint C 1) (minSquare (SSet.yonedaEquiv.symm f.edge)) ↔
      IsInfinityLimit (cospanDiag f) (selfPullbackVertex f) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, arrowCoherentSquare_minSquare,
    isInfinityLimit_iff_isLimitDiagram, selfPullbackVertex, Equiv.apply_symm_apply]

/-- **Monomorphisms from pullback squares.** If the square with two identities over `f` is a
pullback, that is, `minSquare f` is Cartesian for target evaluation, then `f` is a monomorphism.
This is HTT Lemma 5.5.6.15 for `k = -1`, with the diagonal the identity of `x`. -/
theorem isMonomorphism_of_isCartesianEdge_minSquare {C : SSet.{u}} [C.Quasicategory]
    {c d : C _⦋0⦌} (f : SSet.Edge c d)
    (h : IsCartesianEdge (arrowEndpoint C 1) (minSquare (SSet.yonedaEquiv.symm f.edge))) :
    IsMonomorphism f := by
  have hlim := (isCartesianEdge_minSquare_iff f).1 h
  unfold IsMonomorphism
  rw [isTruncatedMorphism_iff_diagonal (le_refl _) f hlim (SSet.Edge.id _),
    show (-1 : ℤ) - 1 = -2 by norm_num, SSet.Edge.map_id, isTruncatedMorphism_neg_two_iff_isIso,
    SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- **HTT Lemma 5.5.6.15 for `k = -1`, as a pullback square.** In an ∞-category with pullbacks, a
morphism `f` is a monomorphism exactly when the square with two identities over `f` is a pullback,
that is, `minSquare f` is Cartesian for target evaluation. -/
theorem isMonomorphism_iff_isCartesianEdge_minSquare {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsMonomorphism f ↔
      IsCartesianEdge (arrowEndpoint C 1) (minSquare (SSet.yonedaEquiv.symm f.edge)) := by
  refine ⟨fun hf ↦ ?_, isMonomorphism_of_isCartesianEdge_minSquare f⟩
  have : (simplicialOvercategory (cospanDiag f)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨vQ, hvQ⟩ := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp (cospanDiag f)
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hvQ
    (selfPullbackVertex f)
  let eDiag : SSet.Edge (selfPullbackVertex f) vQ := SSet.Edge.mk e he₁ he₀
  have hδ := (isTruncatedMorphism_iff_diagonal (le_refl _) f hvQ eDiag).1 hf
  rw [show (-1 : ℤ) - 1 = -2 by norm_num, isTruncatedMorphism_neg_two_iff_isIso] at hδ
  have hiso : IsIso (SSet.HomotopyCategory.homMk eDiag) :=
    isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _) eDiag hδ
  rw [isCartesianEdge_minSquare_iff]
  have hfin : IsTruncatedObject (-2) vQ := (isTruncatedObject_neg_two_iff_isFinal _).2 hvQ
  exact (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_iff_of_iso (asIso (SSet.HomotopyCategory.homMk eDiag)) (-2)).2 hfin)


/-! ### Arrows and squares in `Fun(Δ¹, C)` -/

namespace MonomorphismCriteria

/-- The vertex `i` of `Δ[1]`. -/
private abbrev iv (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem curry_arrowEndpoint_eq {C : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    e ≫ arrowEndpoint C i = lift (SSet.const (iv i)) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry e := by
  rw [← curry_uncurry e, LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
  rfl

/-- If two edges of a 2-simplex of a quasicategory are equivalences, so is the third. -/
private theorem isEquivalenceEdge_two_of_three {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    (IsEquivalenceEdge (stdSimplex.δ 2 ≫ σ) → IsEquivalenceEdge (stdSimplex.δ 0 ≫ σ) →
      IsEquivalenceEdge (stdSimplex.δ 1 ≫ σ)) ∧
    (IsEquivalenceEdge (stdSimplex.δ 0 ≫ σ) → IsEquivalenceEdge (stdSimplex.δ 1 ≫ σ) →
      IsEquivalenceEdge (stdSimplex.δ 2 ≫ σ)) ∧
    (IsEquivalenceEdge (stdSimplex.δ 2 ≫ σ) → IsEquivalenceEdge (stdSimplex.δ 1 ≫ σ) →
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ σ)) := by
  obtain ⟨_, _, _, e₀₁, e₁₂, e₀₂, h, hs⟩ :=
    SSet.Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv σ)
  have hcomp := SSet.HomotopyCategory.homMk_comp_homMk h
  have hface (i : Fin 3) {x y : C _⦋0⦌} (e : SSet.Edge x y)
      (he : e.edge = C.δ i (SSet.yonedaEquiv σ)) :
      IsEquivalenceEdge (stdSimplex.δ i ≫ σ) ↔ IsIso (SSet.HomotopyCategory.homMk e) := by
    unfold IsEquivalenceEdge
    refine ⟨isIso_homMk_of_edge_eq _ _ ?_, isIso_homMk_of_edge_eq _ _ ?_⟩
    · rw [SSet.Edge.mk'_edge, he, stdSimplex.yonedaEquiv_δ_comp]
    · rw [SSet.Edge.mk'_edge, he, stdSimplex.yonedaEquiv_δ_comp]
  rw [hface 2 e₀₁ (by rw [← hs, h.d₂]), hface 0 e₁₂ (by rw [← hs, h.d₀]),
    hface 1 e₀₂ (by rw [← hs, h.d₁])]
  refine ⟨fun h₁ h₂ ↦ ?_, fun h₁ h₂ ↦ ?_, fun h₁ h₂ ↦ ?_⟩
  · rw [← hcomp]; infer_instance
  · rw [← hcomp] at h₂; exact IsIso.of_isIso_comp_right _ (SSet.HomotopyCategory.homMk e₁₂)
  · rw [← hcomp] at h₂; exact IsIso.of_isIso_comp_left (SSet.HomotopyCategory.homMk e₀₁) _

end MonomorphismCriteria

/-- The arrow represented by the vertex `curry h` of `Fun(Δ¹, C)` is `h` on `Δ¹ × {0}`. -/
theorem arrowVertexEquiv_yonedaEquiv_curry {C : SSet.{u}}
    (h : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (curry h)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ h := by
  have h1 := uncurry_arrowVertexEquiv_symm (arrowVertexEquiv C (SSet.yonedaEquiv (curry h)))
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry] at h1
  conv_rhs => rw [h1]
  rw [lift_fst_assoc, Category.id_comp]

/-- The source (`i = 1`) and target (`i = 0`) arrows of an edge `e` of `Fun(Δ¹, C)` are the
restrictions of its square to the two horizontal sides. -/
theorem arrowVertexEquiv_δ_comp {C : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i ≫ e)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ i) ≫
        uncurry e := by
  conv_lhs => rw [← curry_uncurry e, ← curry_natural_left]
  rw [arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc, lift_whiskerLeft]

/-- The edge of `C` represented by a vertex of `Fun(Δ¹, C)` is the arrow `arrowVertexEquiv`. -/
theorem arrowVertexEdge_edge_eq {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (arrowVertexEdge v).edge = SSet.yonedaEquiv (arrowVertexEquiv C v) := by
  have h := arrowVertexEquiv_yonedaEquiv_curry (uncurry (SSet.yonedaEquiv.symm v))
  rw [curry_uncurry, Equiv.apply_symm_apply] at h
  rw [h]
  rfl

/-- A vertex of `Fun(Δ¹, C)` is an equivalence of `C` exactly when its arrow is. -/
theorem isIso_homMk_arrowVertexEdge_iff {C : SSet.{u}} [C.Quasicategory]
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge v)) ↔
      IsEquivalenceEdge (arrowVertexEquiv C v) := by
  unfold IsEquivalenceEdge
  refine ⟨isIso_homMk_of_edge_eq _ _ ?_, isIso_homMk_of_edge_eq _ _ ?_⟩
  · rw [SSet.Edge.mk'_edge, arrowVertexEdge_edge_eq]
  · rw [SSet.Edge.mk'_edge, arrowVertexEdge_edge_eq]

namespace MonomorphismCriteria

/-- Two out of three for the two triangles of the square of an edge `e` of `Fun(Δ¹, C)`. Let the
target component be an equivalence. If the target arrow is an equivalence, then the source arrow
is one exactly when the source component is. -/
private theorem square_two_of_three {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₂ : IsEquivalenceEdge (e ≫ arrowEndpoint C 1))
    (h₃ : IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)))) :
    IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e))) ↔
      IsEquivalenceEdge (e ≫ arrowEndpoint C 0) := by
  rw [arrowVertexEquiv_δ_comp] at h₃ ⊢
  rw [curry_arrowEndpoint_eq] at h₂ ⊢
  -- The triangle through the lower corner `(1, 0)` and the one through `(0, 1)`.
  let Ta : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let Tb : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  let diag : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))
  have ext2 {f g : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      (h₁ : f ≫ fst _ _ = g ≫ fst _ _) (h₂ : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
    CartesianMonoidalCategory.hom_ext _ _ h₁ h₂
  have hmap {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
      (h : ∀ i : Fin 2, (SSet.yonedaEquiv f) i = (SSet.yonedaEquiv g) i) : f = g := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    exact h
  have ha₂ : stdSimplex.δ 2 ≫ Ta =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 1) := by
    apply ext2 <;> simp only [Ta, comp_lift, lift_fst, lift_snd] <;> apply hmap <;> intro i <;>
      fin_cases i <;> (with_unfolding_all rfl)
  have ha₀ : stdSimplex.δ 0 ≫ Ta = lift (SSet.const (iv 1)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply ext2 <;> simp only [Ta, comp_lift, lift_fst, lift_snd] <;> apply hmap <;> intro i <;>
      fin_cases i <;> (with_unfolding_all rfl)
  have ha₁ : stdSimplex.δ 1 ≫ Ta = diag := by
    apply ext2 <;> simp only [Ta, diag, comp_lift, lift_fst, lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hb₂ : stdSimplex.δ 2 ≫ Tb = lift (SSet.const (iv 0)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply ext2 <;> simp only [Tb, comp_lift, lift_fst, lift_snd] <;> apply hmap <;> intro i <;>
      fin_cases i <;> (with_unfolding_all rfl)
  have hb₀ : stdSimplex.δ 0 ≫ Tb =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 0) := by
    apply ext2 <;> simp only [Tb, comp_lift, lift_fst, lift_snd] <;> apply hmap <;> intro i <;>
      fin_cases i <;> (with_unfolding_all rfl)
  have hb₁ : stdSimplex.δ 1 ≫ Tb = diag := by
    apply ext2 <;> simp only [Tb, diag, comp_lift, lift_fst, lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hA := isEquivalenceEdge_two_of_three (Ta ≫ uncurry e)
  have hB := isEquivalenceEdge_two_of_three (Tb ≫ uncurry e)
  simp only [← Category.assoc, ha₂, ha₀, ha₁, hb₂, hb₀, hb₁] at hA hB
  exact ⟨fun h₁ ↦ hB.2.1 h₃ (hA.1 h₁ h₂), fun h₁ ↦ hA.2.1 h₂ (hB.1 h₁ h₃)⟩

end MonomorphismCriteria

open MonomorphismCriteria in
/-- **The commutative square of an edge of `Fun(Δ¹, C)`, read in `hC`.** If the source arrow,
the target arrow and the target component of an edge `e` of `Fun(Δ¹, C)` are equivalences, then so
is its source component. -/
theorem isEquivalenceEdge_comp_arrowEndpoint_zero {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₁ : IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e))))
    (h₂ : IsEquivalenceEdge (e ≫ arrowEndpoint C 1))
    (h₃ : IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)))) :
    IsEquivalenceEdge (e ≫ arrowEndpoint C 0) :=
  (square_two_of_three e h₂ h₃).1 h₁

/-- The target arrow of `minSquare f` is `f`. -/
theorem arrowVertexEquiv_δ_zero_minSquare {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ minSquare f)) = f := by
  rw [arrowVertexEquiv_δ_comp, minSquare, uncurry_curry, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp f]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

/-- The source arrow of `minSquare f` is constant at the source of `f`. -/
theorem arrowVertexEquiv_δ_one_minSquare {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ minSquare f)) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 1 ≫ f := by
  rw [arrowVertexEquiv_δ_comp, minSquare, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

/-- The target component of `minSquare f` is `f`. -/
theorem minSquare_comp_arrowEndpoint_one {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    minSquare f ≫ arrowEndpoint C 1 = f := by
  rw [MonomorphismCriteria.curry_arrowEndpoint_eq, minSquare, uncurry_curry, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp f]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem isEquivalenceEdge_comp_const {C : SSet.{u}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u})) (g : (Δ[0] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (s ≫ g) := by
  rw [← SSet.yonedaEquiv.symm_apply_apply g, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact isEquivalenceEdge_const _

private theorem stdSimplex_δ_zero_δ_two :
    (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j; (with_unfolding_all rfl)

private theorem stdSimplex_δ_one_δ_two :
    (stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j; (with_unfolding_all rfl)

/-- **Monomorphisms through the kernel pair.** Let `E` be an edge of `Fun(Δ¹, C)` into the arrow
`f : x → y`, lying over `f` and Cartesian for target evaluation. Its source is then a pullback
`x ×_y x → x` of `f` along itself. If that arrow is an equivalence, then `f` is a monomorphism.

The square with two identities over `f` (`minSquare f`) factors through `E` by a 2-simplex of
`Fun(Δ¹, C)` over a degenerate 2-simplex. Its first edge lies over an identity and its components
are equivalences, so it is an equivalence and hence Cartesian (HTT Propositions 2.4.1.5 and
2.4.1.7). Then `minSquare f` is Cartesian, and `isMonomorphism_of_isCartesianEdge_minSquare`
applies. -/
theorem isMonomorphism_of_isCartesianEdge {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}
    (f : SSet.Edge c d) {E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hE : IsCartesianEdge (arrowEndpoint C 1) E)
    (hEt : E ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge)
    (hEtgt : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)) =
      SSet.yonedaEquiv.symm f.edge)
    (hq : IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)))) :
    IsMonomorphism f := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let f' : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  let M := minSquare f'
  have hMtgt : stdSimplex.δ 0 ≫ E = stdSimplex.δ 0 ≫ M := by
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv C).injective
    rw [hEtgt, arrowVertexEquiv_δ_zero_minSquare]
  obtain ⟨τ, hτ₀, hτ₁, hτt⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hE hMtgt
    (by rw [hEt, minSquare_comp_arrowEndpoint_one])
  have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
    (by rw [hτ₀]; exact hE)
  apply isMonomorphism_of_isCartesianEdge_minSquare f
  change IsCartesianEdge (arrowEndpoint C 1) M
  rw [← hτ₁]
  apply key.1
  let D := stdSimplex.δ (2 : Fin 3) ≫ τ
  have hDt : IsEquivalenceEdge (D ≫ arrowEndpoint C 1) := by
    dsimp only [D]
    rw [Category.assoc, hτt, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
    exact isEquivalenceEdge_comp_const (stdSimplex.σ 0) (stdSimplex.δ 1 ≫ M ≫ arrowEndpoint C 1)
  have hDs : IsEquivalenceEdge (D ≫ arrowEndpoint C 0) := by
    apply isEquivalenceEdge_comp_arrowEndpoint_zero D
    · dsimp only [D]
      rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hτ₁,
        arrowVertexEquiv_δ_one_minSquare]
      exact isEquivalenceEdge_comp_const _ (stdSimplex.δ 1 ≫ f')
    · exact hDt
    · dsimp only [D]
      rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hτ₀]
      exact hq
  have hD : IsEquivalenceEdge D := isEquivalenceEdge_of_arrowEndpoints D hDs hDt
  have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
    (SSet.Edge.mk' (SSet.yonedaEquiv D))).1 hD).1
  rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h

open MonomorphismCriteria in
/-- **Pullbacks are unique up to equivalence, in the arrow form.** Let `E` and `E'` be edges of
`Fun(Δ¹, C)` with the same target vertex, lying over the same edge of `C`, and Cartesian for
target evaluation. Then the source arrow of `E` is an equivalence exactly when the source arrow of
`E'` is. -/
theorem isEquivalenceEdge_source_iff_of_isCartesianEdge {C : SSet.{u}} [C.Quasicategory]
    {E E' : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hE : IsCartesianEdge (arrowEndpoint C 1) E) (hE' : IsCartesianEdge (arrowEndpoint C 1) E')
    (htgt : stdSimplex.δ 0 ≫ E = stdSimplex.δ 0 ≫ E')
    (hbase : E ≫ arrowEndpoint C 1 = E' ≫ arrowEndpoint C 1) :
    IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E))) ↔
      IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E'))) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have imp {E E' : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
      (hE : IsCartesianEdge (arrowEndpoint C 1) E) (hE' : IsCartesianEdge (arrowEndpoint C 1) E')
      (htgt : stdSimplex.δ 0 ≫ E' = stdSimplex.δ 0 ≫ E)
      (hbase : E' ≫ arrowEndpoint C 1 = E ≫ arrowEndpoint C 1)
      (h' : IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E')))) :
      IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E))) := by
    obtain ⟨τ, hτ₀, hτ₁, hτt⟩ :=
      exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hE' htgt hbase
    have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hE')
    let D := stdSimplex.δ (2 : Fin 3) ≫ τ
    have hDc : IsCartesianEdge (arrowEndpoint C 1) D := key.2 (by rw [hτ₁]; exact hE)
    have hDt : IsEquivalenceEdge (D ≫ arrowEndpoint C 1) := by
      dsimp only [D]
      rw [Category.assoc, hτt, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
      exact isEquivalenceEdge_comp_const (stdSimplex.σ 0) (stdSimplex.δ 1 ≫ E ≫ arrowEndpoint C 1)
    have hD : IsEquivalenceEdge D := by
      refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
        (SSet.Edge.mk' (SSet.yonedaEquiv D))).2 ⟨?_, ?_⟩
      · rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
      · exact isIso_homMk_of_edge_eq _ _
          (by rw [SSet.Edge.mk'_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp])
          hDt
    have hDs : IsEquivalenceEdge (D ≫ arrowEndpoint C 0) := by
      have : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv D))) := hD
      have hs : IsIso (SSet.HomotopyCategory.homMk
          ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 0))) :=
        Functor.map_isIso (SSet.hoFunctor.map (arrowEndpoint C 0)).toFunctor
          (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv D)))
      exact isIso_homMk_of_edge_eq _ _
        (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
          SSet.yonedaEquiv_comp (D) (arrowEndpoint C 0)])
        hs
    have hsq := square_two_of_three D hDt (by
      dsimp only [D]
      rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hτ₀]
      exact h')
    have h := hsq.2 hDs
    dsimp only [D] at h
    rwa [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hτ₁] at h
  exact ⟨imp hE' hE htgt hbase, imp hE hE' htgt.symm hbase.symm⟩

/-- **Base change of equivalences in the arrow form.** If an edge of `Fun(Δ¹, C)` is Cartesian for
target evaluation, that is, its square is a pullback, and its target arrow is an equivalence, then
so is its source arrow. This is HTT Remark 5.5.6.12 for `k = -2`
(`IsLimitDiagram.isTruncatedMorphism_of_pullback`). -/
theorem isEquivalenceEdge_source_of_isCartesianEdge {C : SSet.{u}} [C.Quasicategory]
    {E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hE : IsCartesianEdge (arrowEndpoint C 1) E)
    (h : IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)))) :
    IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E))) := by
  have hv (i : Fin 2) : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      SSet.yonedaEquiv (stdSimplex.δ (if i = 0 then 1 else 0 : Fin 2) ≫ E) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply stdSimplex.ext
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 := (isCartesianEdge_arrowTarget_iff_isLimitDiagram E).1 hE
  have h2 := h1.isTruncatedMorphism_of_pullback (k := -2) (by
    rw [isTruncatedMorphism_neg_two_iff_isIso, isIso_homMk_arrowVertexEdge_iff, hv]
    exact h)
  rw [isTruncatedMorphism_neg_two_iff_isIso, isIso_homMk_arrowVertexEdge_iff, hv] at h2
  exact h2

/-! ### Transposed squares -/

private theorem const_one_eq_δ_zero :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 0 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem const_zero_eq_δ_one :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

/-- Transposing a square preserves and reflects the Cartesian edge condition for target
evaluation (pullback squares are symmetric). -/
theorem isCartesianEdge_arrowTranspose_iff {C : SSet.{u}} [C.Quasicategory]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsCartesianEdge (arrowEndpoint C 1) (arrowTranspose F) ↔
      IsCartesianEdge (arrowEndpoint C 1) F := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, isCartesianEdge_arrowTarget_iff_isLimitDiagram,
    isLimitDiagram_arrowCoherentSquare_transpose]

open MonomorphismCriteria in
/-- The target component of a transposed square is the target arrow of the square. -/
theorem arrowTranspose_comp_arrowEndpoint_one {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowTranspose F ≫ arrowEndpoint C 1 =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ F)) := by
  rw [curry_arrowEndpoint_eq, arrowTranspose, uncurry_curry, lift_braiding_hom_assoc,
    arrowVertexEquiv_δ_comp, const_one_eq_δ_zero]

/-- The target arrow of a transposed square is the target component of the square. -/
theorem arrowVertexEquiv_δ_zero_arrowTranspose {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ arrowTranspose F)) =
      F ≫ arrowEndpoint C 1 := by
  rw [arrowVertexEquiv_δ_comp, arrowTranspose, uncurry_curry, lift_braiding_hom_assoc,
    MonomorphismCriteria.curry_arrowEndpoint_eq, const_one_eq_δ_zero]

/-- The source arrow of a transposed square is the source component of the square. -/
theorem arrowVertexEquiv_δ_one_arrowTranspose {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ arrowTranspose F)) =
      F ≫ arrowEndpoint C 0 := by
  rw [arrowVertexEquiv_δ_comp, arrowTranspose, uncurry_curry, lift_braiding_hom_assoc,
    MonomorphismCriteria.curry_arrowEndpoint_eq, const_zero_eq_δ_one]

end

end HigherToposTheory
