module

import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import HigherToposTheory.Chapter5.OrdinarySiftedCategories

/-!
# Finite weak equivalence models: the circle and the swap of two points

Witnesses for `HigherToposTheory.exists_finite_originalKan_model_iff_finiteCW` and
`HigherToposTheory.exists_originalKan_weakEquivalence_of_realization`
([HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440), April 2017,
printed pp. 422–423).

* The Kan complex `circleKan` receives a weak equivalence from the finite simplicial circle, so
  its realization has the homotopy type of a finite CW complex. It is not a retract of any finite
  Kan complex, so the finite source cannot be required to be a Kan complex.
* The given-map clause is tested on the swap of the two vertices of the discrete two-point Kan
  complex. Realization turns the swap into a homeomorphism. Every simplicial map whose realization
  is homotopic to it exchanges the two vertices, so the identity, which is also a weak
  equivalence, is not a valid answer.

The swap test is adapted from [Yonoha's source-assembled adapter](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4100#issuecomment-8027258923).
The connected circle tests in later comments on that issue are not included, since they need the
winding-number characterization of weak equivalences of the circle.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace FiniteWeakEquivalenceModelsExample

noncomputable section

/-! ### The circle -/

/-- The realization of `circleKan` has the homotopy type of a finite CW complex. -/
theorem circleKan_finiteCW :
    ∃ T : TopCat.{u}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
      Nonempty (ContinuousMap.HomotopyEquiv T (toTop.obj circleKan.{u}.obj)) := by
  have : circleKan.{u}.obj.KanComplex := circleKan.{u}.property
  obtain ⟨f, hf⟩ := exists_geometricWeakEquivalence_circleKan.{u}
  exact (exists_finite_originalKan_model_iff_finiteCW circleKan.{u}.obj).1
    ⟨_, inferInstance, f, hf⟩

/-- The finite model of `circleKan` given by the reverse implication is not a Kan complex, since
`circleKan` is not a retract of any finite Kan complex. -/
theorem circleKan_finiteModel_not_kan :
    ∃ Y : SSet.{u}, Y.Finite ∧ (∃ f : Y ⟶ circleKan.{u}.obj, simplicialGeometricWeakEquivalences f) ∧
      ¬ Y.KanComplex := by
  have : circleKan.{u}.obj.KanComplex := circleKan.{u}.property
  obtain ⟨Y, hY, f, hf⟩ :=
    (exists_finite_originalKan_model_iff_finiteCW circleKan.{u}.obj).2 circleKan_finiteCW
  refine ⟨Y, hY, ⟨f, hf⟩, fun hK ↦ ?_⟩
  have : IsIso (toKanHomotopyCategory.map f) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf
  exact (isEmpty_retract_circleKan_of_finite_kanComplex Y).false
    ⟨inv (toKanHomotopyCategory.map f), toKanHomotopyCategory.map f, by simp⟩

/-! ### The swap of two points -/

/-- The discrete category on two objects. -/
abbrev TwoPoints : Type u := Discrete (ULift.{u} Bool)

/-- The nerve of the discrete category on two objects, a Kan complex. -/
abbrev pair : SSet.{u} := nerve TwoPoints.{u}

instance : pair.{u}.KanComplex := kanComplex_nerve_of_isGroupoid TwoPoints.{u}

/-- The exchange of the two objects. -/
def swapFunctor : TwoPoints.{u} ⥤ TwoPoints.{u} :=
  Discrete.functor fun b ↦ Discrete.mk (ULift.up (!b.down))

/-- The exchange of the two vertices. -/
def swap : pair.{u} ⟶ pair.{u} := nerveMap swapFunctor

theorem swap_swap : swap.{u} ≫ swap.{u} = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  change (x ⋙ swapFunctor) ⋙ swapFunctor = x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change Discrete.mk (ULift.up (!!(x.obj i).as.down)) = x.obj i
  rw [Bool.not_not]

instance : IsIso swap.{u} := ⟨⟨swap, swap_swap, swap_swap⟩⟩

/-- The realization of the swap, as a homotopy equivalence. -/
def realizedSwap : ContinuousMap.HomotopyEquiv (toTop.obj pair.{u}) (toTop.obj pair.{u}) :=
  (TopCat.homeoOfIso (toTop.mapIso (asIso swap.{u}))).toHomotopyEquiv

/-- The vertex of `pair` given by an object. -/
def vertex (b : Bool) : pair.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (Discrete.mk (ULift.up b))

/-- The object of a vertex of `pair`. -/
def label (x : pair.{u} _⦋0⦌) : Bool := (x.obj 0).as.down

theorem label_vertex (b : Bool) : label (vertex.{u} b) = b := rfl

theorem vertex_label (x : pair.{u} _⦋0⦌) : vertex (label x) = x := ComposableArrows.ext₀ rfl

theorem label_swap (x : pair.{u} _⦋0⦌) : label (swap.app (op ⦋0⦌) x) = !label x := rfl

/-- Homotopic maps into `pair` agree on vertices: the homotopy gives an edge between the two
images, and every edge of `pair` has equal endpoints. -/
theorem label_eq_of_homotopy {K : SSet.{u}} {f g : K ⟶ pair.{u}} (H : SSet.Homotopy f g)
    (x : K _⦋0⦌) : label (f.app (op ⦋0⦌) x) = label (g.app (op ⦋0⦌) x) := by
  let t : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let s : (K ⊗ Δ[1]) _⦋1⦌ := (K.σ 0 x, t)
  let h := H.h
  let e : pair.{u} _⦋1⦌ := h.app (op ⦋1⦌) s
  have hδ (i : Fin 2) : pair.{u}.δ i e = h.app (op ⦋0⦌) (K.δ i (K.σ 0 x),
      (Δ[1] : SSet.{u}).δ i t) :=
    (SSet.δ_naturality_apply h i s).symm
  have a₀ : ((K.δ 1 (K.σ 0 x), (Δ[1] : SSet.{u}).δ 1 t) : (K ⊗ Δ[1]) _⦋0⦌) =
      SSet.ι₀.app (op ⦋0⦌) x := by
    refine Prod.ext (K.δ_comp_σ_succ_apply 0 x) ?_
    ext i; fin_cases i; rfl
  have a₁ : ((K.δ 0 (K.σ 0 x), (Δ[1] : SSet.{u}).δ 0 t) : (K ⊗ Δ[1]) _⦋0⦌) =
      SSet.ι₁.app (op ⦋0⦌) x := by
    refine Prod.ext (K.δ_comp_σ_self_apply 0 x) ?_
    ext i; fin_cases i; rfl
  have h₀ : pair.{u}.δ 1 e = f.app (op ⦋0⦌) x :=
    (hδ 1).trans ((congrArg (h.app (op ⦋0⦌)) a₀).trans
      (congrArg (fun φ : K ⟶ pair.{u} ↦ φ.app (op ⦋0⦌) x) (SSet.Homotopy.h₀ H)))
  have h₁ : pair.{u}.δ 0 e = g.app (op ⦋0⦌) x :=
    (hδ 0).trans ((congrArg (h.app (op ⦋0⦌)) a₁).trans
      (congrArg (fun φ : K ⟶ pair.{u} ↦ φ.app (op ⦋0⦌) x) (SSet.Homotopy.h₁ H)))
  have hobj : (e.obj 0).as = (e.obj 1).as :=
    Discrete.eq_of_hom (e.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have l₀ : label (f.app (op ⦋0⦌) x) = (e.obj 0).as.down := by rw [← h₀]; rfl
  have l₁ : label (g.app (op ⦋0⦌) x) = (e.obj 1).as.down := by rw [← h₁]; rfl
  rw [l₀, l₁, hobj]

/-- Every geometric weak equivalence `f : pair ⟶ pair` whose realization is homotopic to the
realized swap exchanges the two vertices. -/
theorem label_eq_not_of_homotopic (f : pair.{u} ⟶ pair.{u})
    (hf : (toTop.map f).hom.Homotopic realizedSwap.{u}.toFun) (x : pair.{u} _⦋0⦌) :
    label (f.app (op ⦋0⦌) x) = !label x := by
  obtain ⟨H⟩ := (originalKan_realization_homotopic_iff f swap).1 hf
  rw [label_eq_of_homotopy H x, label_swap]

/-- The representative of the realized swap produced by
`exists_originalKan_weakEquivalence_of_realization` exchanges the two vertices. -/
theorem exists_weakEquivalence_exchanging_vertices :
    ∃ f : pair.{u} ⟶ pair.{u}, simplicialGeometricWeakEquivalences f ∧
      ∀ b : Bool, f.app (op ⦋0⦌) (vertex b) = vertex (!b) := by
  obtain ⟨f, hf, hH⟩ := exists_originalKan_weakEquivalence_of_realization realizedSwap.{u}
  refine ⟨f, hf, fun b ↦ ?_⟩
  have h := label_eq_not_of_homotopic f hH (vertex b)
  rw [label_vertex] at h
  rw [← vertex_label (f.app _ _), h]

/-- The identity is a geometric weak equivalence of `pair`, but it is not homotopic to the realized
swap. -/
theorem id_not_homotopic_realizedSwap :
    simplicialGeometricWeakEquivalences (𝟙 pair.{u}) ∧
      ¬ (toTop.map (𝟙 pair.{u})).hom.Homotopic realizedSwap.{u}.toFun := by
  refine ⟨(simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (by rw [CategoryTheory.Functor.map_id]; infer_instance), fun h ↦ ?_⟩
  have e := label_eq_not_of_homotopic (𝟙 pair.{u}) h (vertex false)
  exact absurd (e : false = true) (by decide)

end

end FiniteWeakEquivalenceModelsExample
