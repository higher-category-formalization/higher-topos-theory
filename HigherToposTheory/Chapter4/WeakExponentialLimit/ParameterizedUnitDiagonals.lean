module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedUnitSquares
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Dinaturality of the transpose in the homotopy category of diagrams

The two unit squares have the same last side. Compare their diagonals in
`ho Fun(T U, C)`, then paste the evaluation square. The parameter is retained
throughout; this is not a collection of vertexwise comparisons.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.IntervalCorrespondence
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C U V : SSet.{u}}

local notation "I" => Δ[1]

/-- Constant diagrams, including the action on edges. -/
def constantDiagrams (V C : SSet.{u}) : C ⟶ (ihom V).obj C := curry (snd V C)

theorem curry_constantDiagrams (V : SSet.{u}) {A : SSet.{u}} (f : A ⟶ C) :
    curry (snd V A ≫ f) = f ≫ constantDiagrams V C := by
  rw [constantDiagrams, ← curry_natural_left, whiskerLeft_snd]

/-- Curry an arrow family with fixed vertices into an edge of the diagram category. -/
def diagramEdge (H : V ⊗ I ⟶ C) {x y : C _⦋0⦌}
    (hx : intervalFace V 0 ≫ H = SSet.const x) (hy : intervalFace V 1 ≫ H = SSet.const y) :
    ((ihom V).obj C).Edge ((constantDiagrams V C).app (op ⦋0⦌) x)
      ((constantDiagrams V C).app (op ⦋0⦌) y) := by
  have face (i : Fin 2) (z : C _⦋0⦌) (hz : intervalFace V i ≫ H = SSet.const z) :
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ curry H =
        SSet.yonedaEquiv.symm ((constantDiagrams V C).app (op ⦋0⦌) z) := by
    rw [← SSet.yonedaEquiv_symm_comp, ← curry_constantDiagrams, ← curry_natural_left]
    have eq : V ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ I) =
        fst V Δ[0] ≫ intervalFace V i := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, SSet.comp_const]
    rw [eq, Category.assoc, hz, SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
  refine Edge.mk (SSet.yonedaEquiv (curry H)) ?_ ?_ <;>
    apply SSet.yonedaEquiv.symm.injective <;>
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  · rw [stdSimplex.δ_one_eq_const]; exact face 0 x hx
  · rw [stdSimplex.δ_zero_eq_const]; exact face 1 y hy

-- The two triangles in the square, as in Chapter4/IdempotentCoherence,
-- but in the homotopy category rather than the fundamental groupoid.
open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
private theorem square_commutes {M : SSet.{u}}
    {a b c d : M _⦋0⦌} (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (hf : SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm f.edge)
    (hg : leftCylinderEndpoint 1 Δ[1] ≫ s = SSet.yonedaEquiv.symm g.edge)
    (hh : leftCylinderEndpoint 0 Δ[1] ≫ s = SSet.yonedaEquiv.symm h.edge)
    (hk : SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm k.edge) :
    homMk f ≫ homMk g =
      homMk h ≫ homMk k := by
  let t := SSet.yonedaEquiv (triangle10 ≫ s)
  let t' := SSet.yonedaEquiv (triangle01 ≫ s)
  have δ10₂ : stdSimplex.δ 2 ≫ triangle10.{u} = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, Category.assoc, lift_fst, lift_snd, ι₀_fst, ι₀_snd] <;> decide
  have δ10₀ : stdSimplex.δ 0 ≫ triangle10.{u} = leftCylinderEndpoint 1 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide
  have δ01₂ : stdSimplex.δ 2 ≫ triangle01.{u} = leftCylinderEndpoint 0 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide
  have δ01₀ : stdSimplex.δ 0 ≫ triangle01.{u} = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd] <;> decide
  have face {i : Fin 3} {v : (Δ[2] : SSet.{u}) ⟶ M} {e : M _⦋1⦌}
      (he : stdSimplex.δ i ≫ v = SSet.yonedaEquiv.symm e) :
      M.δ i (SSet.yonedaEquiv v) = e := by
    apply SSet.yonedaEquiv.symm.injective
    rwa [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have h₂ : M.δ 2 t = f.edge := face (by rw [← Category.assoc, δ10₂, hf])
  have h₀ : M.δ 0 t = g.edge := face (by rw [← Category.assoc, δ10₀, hg])
  let e : Edge a d := Edge.mk (M.δ 1 t)
    (by rw [show M.δ 1 (M.δ 1 t) = M.δ 1 (M.δ 2 t) from by
              exact (SSet.δ_comp_δ_apply (by decide : (1 : Fin 2) ≤ (1 : Fin 2)) t).symm,
            h₂, f.src_eq])
    (by rw [show M.δ 0 (M.δ 1 t) = M.δ 0 (M.δ 0 t) from by
              exact SSet.δ_comp_δ_apply (by decide : (0 : Fin 2) ≤ (0 : Fin 2)) t,
            h₀, g.tgt_eq])
  have h₁' : M.δ 1 t' = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    dsimp [t, t', e]
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc,
      δ₁_triangle10, δ₁_triangle01]
  exact (homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) (e₀₂ := e) t h₂ h₀ rfl)).trans
    (homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := h) (e₁₂ := k) (e₀₂ := e) t'
      (face (by rw [← Category.assoc, δ01₂, hh]))
      (face (by rw [← Category.assoc, δ01₀, hk])) h₁')).symm

private theorem diagram_square {a b c d : ((ihom V).obj C) _⦋0⦌}
    (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (s : (V ⊗ I) ⊗ I ⟶ C)
    (hf : curry (intervalFace (V ⊗ I) 0 ≫ s) = SSet.yonedaEquiv.symm f.edge)
    (hg : curry ((intervalFace V 1 ▷ I) ≫ s) = SSet.yonedaEquiv.symm g.edge)
    (hh : curry ((intervalFace V 0 ▷ I) ≫ s) = SSet.yonedaEquiv.symm h.edge)
    (hk : curry (intervalFace (V ⊗ I) 1 ≫ s) = SSet.yonedaEquiv.symm k.edge) :
    homMk f ≫ homMk g = homMk h ≫ homMk k := by
  let r : V ⊗ (I ⊗ I) ⟶ (V ⊗ I) ⊗ I := (α_ V I I).inv
  have v (i : Fin 2) : V ◁ leftCylinderEndpoint i I ≫ r = intervalFace V i ▷ I := by
    rfl
  have p (i : Fin 2) : V ◁ intervalFace I i ≫ r = intervalFace (V ⊗ I) i := by
    rfl
  apply square_commutes f g h k (curry (r ≫ s))
  · change intervalFace I 0 ≫ _ = _
    rw [← curry_natural_left, ← Category.assoc, p, hf]
  · rw [← curry_natural_left, ← Category.assoc, v, hg]
  · rw [← curry_natural_left, ← Category.assoc, v, hh]
  · change intervalFace I 1 ≫ _ = _
    rw [← curry_natural_left, ← Category.assoc, p, hk]

private theorem constant_side (V : SSet.{u}) {a b : C _⦋0⦌} (e : Edge a b) :
    curry (snd V I ≫ SSet.yonedaEquiv.symm e.edge) =
      SSet.yonedaEquiv.symm (e.map (constantDiagrams V C)).edge := by
  rw [curry_constantDiagrams, SSet.yonedaEquiv_symm_comp, Edge.map_edge]

private theorem unit_square {a b c : C _⦋0⦌} (η : Edge a b)
    (k : ((ihom V).obj C).Edge ((constantDiagrams V C).app (op ⦋0⦌) b)
      ((constantDiagrams V C).app (op ⦋0⦌) c))
    (s : (V ⊗ I) ⊗ I ⟶ C)
    (hf : intervalFace (V ⊗ I) 0 ≫ s = SSet.const a)
    (hh : (intervalFace V 0 ▷ I) ≫ s = snd V I ≫ SSet.yonedaEquiv.symm η.edge)
    (hk : curry (intervalFace (V ⊗ I) 1 ≫ s) = SSet.yonedaEquiv.symm k.edge) :
    ∃ g : ((ihom V).obj C).Edge ((constantDiagrams V C).app (op ⦋0⦌) a)
        ((constantDiagrams V C).app (op ⦋0⦌) c),
      g.edge = SSet.yonedaEquiv (curry ((intervalFace V 1 ▷ I) ≫ s)) ∧
      homMk (η.map (constantDiagrams V C)) ≫ homMk k = homMk g := by
  have hc : intervalFace V 1 ≫ intervalFace (V ⊗ I) 1 ≫ s = SSet.const c := by
    have t := k.δ_zero_yonedaEquiv_symm
    rw [← hk, ← curry_natural_left, stdSimplex.δ_zero_eq_const,
      ← SSet.yonedaEquiv_symm_comp, ← curry_constantDiagrams, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const] at t
    let j := lift (𝟙 V) (stdSimplex.isTerminalObj₀.from V)
    have e := congrArg (fun q ↦ j ≫ uncurry q) t
    rw [uncurry_curry, uncurry_curry, SSet.comp_const, ← Category.assoc] at e
    exact e
  let g := diagramEdge ((intervalFace V 1 ▷ I) ≫ s)
    (x := a) (y := c)
    (by rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc, hf, SSet.comp_const])
    (by rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc, hc])
  refine ⟨g, rfl, ?_⟩
  have e := diagram_square (Edge.id _) g (η.map (constantDiagrams V C)) k s
    (by rw [hf, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
          ← SSet.yonedaEquiv_symm_comp, ← curry_constantDiagrams, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const, ← curry_natural_left, SSet.comp_const])
    (Equiv.symm_apply_apply _ _).symm (by rw [hh, constant_side]) hk
  simpa using e.symm

namespace ProductAdjointFamily

variable [C.Quasicategory] {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)

/-- The right adjoint in the original family at a vertex. -/
abbrev rightAtVertex (b : C _⦋0⦌) : C ⟶ C :=
  rightAt (F.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm b)

omit [C.Quasicategory] in
theorem productAtVertex (mul : C ⊗ C ⟶ C) (a b : C _⦋0⦌) :
    (atPoint C (SSet.yonedaEquiv.symm b) ≫ mul).app (op ⦋0⦌) a =
      mul.app (op ⦋0⦌) (a, b) := fixedProduct_app_vertex mul b a

/-- The unit at `b`, with target written using the given multiplication. -/
def pairedUnitEdge (a b : C _⦋0⦌) : C.Edge a
    ((F.rightAtVertex b).app (op ⦋0⦌) (mul.app (op ⦋0⦌) (a, b))) := by
  let η := (F.unitAt (SSet.yonedaEquiv.symm b)).choose
  exact (η.component a).ofEq rfl (congrArg ((F.rightAtVertex b).app (op ⦋0⦌) ·)
    (productAtVertex mul a b))

theorem pairedUnitEdge_yoneda (a b : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (F.pairedUnitEdge a b).edge = intervalEdge a ≫
      ((familyOfPairedMap F.paired).unit (SSet.yonedaEquiv.symm b)).h := by
  change SSet.yonedaEquiv.symm (((F.unitAt (SSet.yonedaEquiv.symm b)).choose).component a).edge = _
  rw [AdjunctionUnitTransformation.component_yoneda,
    (F.unitAt _).choose_spec.1]

variable (h : U ⊗ I ⟶ C) {b w : C _⦋0⦌}
    (hb : intervalFace U 0 ≫ h = SSet.const b) (hw : intervalFace U 1 ≫ h = SSet.const w)

/-- Apply multiplication by `a` and the right adjoint at `b` along `tgt U`. -/
def productAction (a : C _⦋0⦌) : ((ihom (T U)).obj C).Edge
    ((constantDiagrams (T U) C).app (op ⦋0⦌)
      ((F.rightAtVertex b).app (op ⦋0⦌) (mul.app (op ⦋0⦌) (a, b))))
    ((constantDiagrams (T U) C).app (op ⦋0⦌)
      ((F.rightAtVertex b).app (op ⦋0⦌) (mul.app (op ⦋0⦌) (a, w)))) :=
  diagramEdge ((tgt U ▷ I) ≫ h ≫ leftMultiplication mul a ≫ F.rightAtVertex b)
    (by rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc,
          ← Category.assoc (intervalFace U 0), hb, ← Category.assoc, SSet.comp_const,
          ← Category.assoc, SSet.const_comp, leftMultiplication_app, SSet.const_comp])
    (by rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc,
          ← Category.assoc (intervalFace U 1), hw, ← Category.assoc, SSet.comp_const,
          ← Category.assoc, SSet.const_comp, leftMultiplication_app, SSet.const_comp])

/-- Apply the contravariant exponential with target `x` along `src U`. -/
def exponentAction (x : C _⦋0⦌) : ((ihom (T U)).obj C).Edge
    ((constantDiagrams (T U) C).app (op ⦋0⦌) ((F.rightAtVertex w).app (op ⦋0⦌) x))
    ((constantDiagrams (T U) C).app (op ⦋0⦌) ((F.rightAtVertex b).app (op ⦋0⦌) x)) :=
  diagramEdge ((src U ▷ I) ≫ reversedArrow h ≫ F.exponential x)
    (by rw [← Category.assoc (src U ▷ _), ← Category.assoc, reversedArrow_start h hw,
          SSet.const_comp, F.exponential_app_vertex])
    (by rw [← Category.assoc (src U ▷ _), ← Category.assoc, reversedArrow_end h hb,
          SSet.const_comp, F.exponential_app_vertex])

/-- Dinaturality of the two actual units, before applying evaluation. Both
composites represent the unit at the long edge in the twisted parameter. -/
theorem unit_diagonals (a : C _⦋0⦌) :
    homMk ((F.pairedUnitEdge a b).map (constantDiagrams (T U) C)) ≫
        homMk (F.productAction h hb hw a) =
      homMk ((F.pairedUnitEdge a w).map (constantDiagrams (T U) C)) ≫
        homMk (F.exponentAction h hb hw (mul.app (op ⦋0⦌) (a, w))) := by
  obtain ⟨g, hg, first⟩ := unit_square (F.pairedUnitEdge a b) (F.productAction h hb hw a)
    (F.exponentSquare h fromFirstIdentity a) (F.exponentSquare_source h _ a)
    (by rw [F.exponentSquare_first_unit h a hb, pairedUnitEdge_yoneda])
    (by rw [F.exponentSquare_first_target h a hb]; exact (Equiv.symm_apply_apply _ _).symm)
  obtain ⟨g', hg', second⟩ := unit_square (F.pairedUnitEdge a w)
    (F.exponentAction h hb hw (mul.app (op ⦋0⦌) (a, w)))
    (F.exponentSquare h fromSecondIdentity a) (F.exponentSquare_source h _ a)
    (by rw [F.exponentSquare_second_unit h a hw, pairedUnitEdge_yoneda])
    (by rw [F.exponentSquare_second_target h a hw]; exact (Equiv.symm_apply_apply _ _).symm)
  have eq : g = g' := by
    ext
    rw [hg, hg', F.exponentSquare_agree]
  exact first.trans ((congrArg homMk eq).trans second.symm)

/-- The two ways around the evaluation square, for the specified evaluation
edge, not a replacement by a strictly natural choice of counits. -/
theorem evaluation_diagonals {y x : C _⦋0⦌} (ev : C.Edge y x) :
    homMk (F.exponentAction h hb hw y) ≫
        homMk ((ev.map (F.rightAtVertex b)).map (constantDiagrams (T U) C)) =
      homMk ((ev.map (F.rightAtVertex w)).map (constantDiagrams (T U) C)) ≫
        homMk (F.exponentAction h hb hw x) := by
  apply diagram_square _ _ _ _ (F.evaluationSquare h ev)
  · rw [F.evaluationSquare_source]; exact (Equiv.symm_apply_apply _ _).symm
  · rw [F.evaluationSquare_end h ev hb, SSet.yonedaEquiv_symm_comp]
    exact constant_side _ (ev.map (F.rightAtVertex b))
  · rw [F.evaluationSquare_start h ev hw, SSet.yonedaEquiv_symm_comp]
    exact constant_side _ (ev.map (F.rightAtVertex w))
  · rw [F.evaluationSquare_target]; exact (Equiv.symm_apply_apply _ _).symm

/-- Given the original transpose `e` of `ev`, the two composites
`η_b ; (a × h)^b ; ev^b` and `e ; x^h` agree over the whole twisted
parameter. The former uses the target projection and the latter the source. -/
theorem transpose_diagonals (a : C _⦋0⦌) {x : C _⦋0⦌}
    (ev : C.Edge (mul.app (op ⦋0⦌) (a, w)) x)
    (e : C.Edge a ((F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm w)))
    (he : F.Transposes x w a ev.edge e.edge) :
    homMk ((F.pairedUnitEdge a b).map (constantDiagrams (T U) C)) ≫
        homMk (F.productAction h hb hw a) ≫
        homMk ((ev.map (F.rightAtVertex b)).map (constantDiagrams (T U) C)) =
      homMk ((e.ofEq rfl (F.exponential_app_vertex x w)).map (constantDiagrams (T U) C)) ≫
        homMk (F.exponentAction h hb hw x) := by
  obtain ⟨η, hη, _, ev', e', hev, he', ⟨t⟩⟩ := he
  have hu : (η.component a).edge = (F.pairedUnitEdge a w).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [AdjunctionUnitTransformation.component_yoneda, hη, F.pairedUnitEdge_yoneda]
  have t' : (F.pairedUnitEdge a w).CompStruct (ev.map (F.rightAtVertex w))
      (e.ofEq rfl (F.exponential_app_vertex x w)) :=
    t.ofEq hu (congrArg ((F.rightAtVertex w).app (op ⦋1⦌) ·) hev) he'
  rw [← Category.assoc, F.unit_diagonals h hb hw a, Category.assoc,
    F.evaluation_diagonals h hb hw ev, ← Category.assoc,
    homMk_comp_homMk (t'.map (constantDiagrams (T U) C))]

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
