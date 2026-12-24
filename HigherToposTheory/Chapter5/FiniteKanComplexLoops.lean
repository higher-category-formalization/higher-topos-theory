module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts

import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# A compact space which is not a retract of a finite Kan complex

A compact object `X` of the ∞-category of spaces is a retract of a finite simplicial set `Y` in the
homotopy category of spaces. [HTT Remark
5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441), April 2017, printed p. 423, adds
that one cannot in general assume that `Y` is a Kan complex. The circle is an example.

* `simplicialLoopCircle`: the quotient of `Δ[1]` which identifies its two ends.
* `exists_geometricWeakEquivalence_circleKan`: the Kan complex `circleKan` has the homotopy type of
  `simplicialLoopCircle`.
* `isCompactObject_circleKan`: the homotopy type of the circle is a compact object.
* `isEmpty_retract_circleKan_of_finite_kanComplex`: it is not a retract of any Kan complex with
  finitely many nondegenerate simplices.

Suppose that maps `i : X ⟶ Y` and `p : Y ⟶ X` of Kan complexes satisfy `i ≫ p ≃ 𝟙 X`, where `X` is
the circle. The circle maps to the nerve of the group `ℤ`, and this map gives every loop a winding
number. All natural numbers `n` occur, since loops in `X` can be composed. The winding number of a
loop is unchanged by a homotopy of maps on `X`, so it can be read off from the image of the loop in
`Y`. But a finite simplicial set has only finitely many edges.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Winding numbers -/

/-- The integers, as a multiplicative group in the universe `u`. -/
private abbrev G : Type u := Multiplicative (ULift.{u} ℤ)
/-- The nerve of the integers. -/
private abbrev BG : SSet.{u} := nerve (SingleObj G.{u})

private instance : BG.{u}.KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun f ↦ ?_⟩⟩
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  exact (isIso_homMk_nerve_iff e).2 inferInstance

/-- The group element of an edge of the nerve. -/
private def groupLabel (e : BG.{u} _⦋1⦌) : G.{u} := by
  let c : ComposableArrows (SingleObj G.{u}) 1 := e
  exact c.hom

private theorem groupLabel_triangle (τ : BG.{u} _⦋2⦌) :
    groupLabel (BG.δ 1 τ) = groupLabel (BG.δ 2 τ) * groupLabel (BG.δ 0 τ) := by
  let c : ComposableArrows (SingleObj G.{u}) 2 := τ
  have h : c.map' 0 2 = c.map' 0 1 ≫ c.map' 1 2 := c.map'_comp 0 1 2
  exact h.trans (mul_comm (G := G.{u}) _ _)

/-- The group element of an edge along a map to the nerve. -/
private def label {Z : SSet.{u}} (g : Z ⟶ BG.{u}) (e : Z _⦋1⦌) : G.{u} :=
  groupLabel (g.app (op ⦋1⦌) e)

private theorem label_comp {Y Z : SSet.{u}} (f : Y ⟶ Z) (g : Z ⟶ BG.{u}) (e : Y _⦋1⦌) :
    label (f ≫ g) e = label g (f.app (op ⦋1⦌) e) := rfl

private theorem label_triangle {Z : SSet.{u}} (g : Z ⟶ BG.{u}) (σ : Z _⦋2⦌) :
    label g (Z.δ 1 σ) = label g (Z.δ 2 σ) * label g (Z.δ 0 σ) := by
  have h (i : Fin 3) : g.app (op ⦋1⦌) (Z.δ i σ) = BG.{u}.δ i (g.app (op ⦋2⦌) σ) :=
    SSet.δ_naturality_apply g i σ
  rw [label, label, label, h, h, h, groupLabel_triangle]

private theorem label_id {Z : SSet.{u}} (g : Z ⟶ BG.{u}) (z : Z _⦋0⦌) :
    label g (Edge.id z).edge = 1 := by
  have h := label_triangle g (Edge.CompStruct.idCompId z).simplex
  rw [Edge.CompStruct.d₀, Edge.CompStruct.d₁, Edge.CompStruct.d₂] at h
  exact mul_eq_left.1 h.symm

/-- Homotopic maps give the same label to a loop, since the group is commutative. -/
private theorem label_eq_of_homotopy {Z : SSet.{u}} {f g : Z ⟶ BG.{u}} (H : SSet.Homotopy f g)
    {z : Z _⦋0⦌} (e : Edge z z) : label f e.edge = label g e.edge := by
  let P : SSet.{u} := Z ⊗ Δ[1]
  let t : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let τ : Edge (v 0) (v 1) := Edge.mk t (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  let σ₁ : P _⦋2⦌ := ((Edge.CompStruct.idComp e).simplex, (Edge.CompStruct.compId τ).simplex)
  let σ₂ : P _⦋2⦌ := ((Edge.CompStruct.compId e).simplex, (Edge.CompStruct.idComp τ).simplex)
  have h₁ : label H.h (e.edge, t) =
      label H.h ((Edge.id z).edge, t) * label H.h (e.edge, (Edge.id (v 1)).edge) := by
    have h := label_triangle H.h σ₁
    have d (i : Fin 3) : P.δ i σ₁ = (Z.δ i (Edge.CompStruct.idComp e).simplex,
      (Δ[1] : SSet.{u}).δ i (Edge.CompStruct.compId τ).simplex) := rfl
    rw [d, d, d] at h
    simp only [Edge.CompStruct.d₀, Edge.CompStruct.d₁, Edge.CompStruct.d₂] at h
    exact h
  have h₂ : label H.h (e.edge, t) =
      label H.h (e.edge, (Edge.id (v 0)).edge) * label H.h ((Edge.id z).edge, t) := by
    have h := label_triangle H.h σ₂
    have d (i : Fin 3) : P.δ i σ₂ = (Z.δ i (Edge.CompStruct.compId e).simplex,
      (Δ[1] : SSet.{u}).δ i (Edge.CompStruct.idComp τ).simplex) := rfl
    rw [d, d, d] at h
    simp only [Edge.CompStruct.d₀, Edge.CompStruct.d₁, Edge.CompStruct.d₂] at h
    exact h
  have hf : label f e.edge = label H.h (e.edge, (Edge.id (v 0)).edge) := by
    exact congrArg (label · e.edge) H.h₀.symm
  have hg : label g e.edge = label H.h (e.edge, (Edge.id (v 1)).edge) := by
    exact congrArg (label · e.edge) H.h₁.symm
  rw [hf, hg]
  rw [h₂, mul_comm] at h₁
  exact mul_left_cancel h₁

/-- Every power of the label of a loop in a quasicategory is the label of a loop. -/
private theorem exists_loop_label_pow {Z : SSet.{u}} [Z.Quasicategory] (g : Z ⟶ BG.{u})
    {z : Z _⦋0⦌} (e : Edge z z) (n : ℕ) :
    ∃ e' : Edge z z, label g e'.edge = label g e.edge ^ n := by
  induction n with
  | zero => exact ⟨Edge.id z, (label_id g z).trans (pow_zero _).symm⟩
  | succ n ih =>
    obtain ⟨e', he'⟩ := ih
    obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom
      (HomotopyCategory.homMk e' ≫ HomotopyCategory.homMk e)
    obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hd.symm
    refine ⟨d, ?_⟩
    have h := label_triangle g t.simplex
    rwa [t.d₀, t.d₁, t.d₂, he', ← pow_succ] at h

/-- If a Kan complex `X` has a loop whose label has infinite order, then `X` is not a retract of a
Kan complex with finitely many edges. -/
private theorem isEmpty_retract_of_label {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [Finite (Y _⦋1⦌)] (g : X ⟶ BG.{u}) {x : X _⦋0⦌} (e : Edge x x)
    (he : Function.Injective fun n : ℕ ↦ label g e.edge ^ n) :
    IsEmpty (Retract (toKanHomotopyCategory.obj X) (toKanHomotopyCategory.obj Y)) := by
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨i, p, ⟨H⟩⟩ := (nonempty_retract_toKanHomotopyCategory_iff X Y).1 ⟨r⟩
  obtain ⟨H'⟩ := KanHomotopyCategory.homotopy_postcomp H g
  choose d hd using exists_loop_label_pow g e
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ ↦ i.app (op ⦋1⦌) (d n).edge
  have key (n : ℕ) : label (p ≫ g) (i.app (op ⦋1⦌) (d n).edge) = label g e.edge ^ n := by
    rw [← hd, ← label_comp, ← Category.assoc, label_eq_of_homotopy H' (d n), Category.id_comp]
  exact hmn (he ((key m).symm.trans ((congrArg _ h).trans (key n))))

/-! ### The circle -/

/-- The simplicial circle `Δ[1]/∂Δ[1]`, obtained by identifying the two ends of `Δ[1]`. -/
@[expose] def simplicialLoopCircle : SSet.{u} :=
  coequalizer (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (stdSimplex.δ 1)

/-- The simplicial circle is finite. -/
instance finite_simplicialLoopCircle : SSet.Finite simplicialLoopCircle.{u} := by
  unfold simplicialLoopCircle
  exact finite_of_epi (coequalizer.π _ _)

/-- The homotopy type of the circle, as an object of the ∞-category of spaces: a Kan complex with a
weak homotopy equivalence from the simplicial circle, by
`exists_geometricWeakEquivalence_circleKan`. -/
def circleKan : KanCat.{u} := ⟨kanReplacement.obj simplicialLoopCircle, kanComplex_kanReplacement _⟩

/-- The Kan complex `circleKan` has the homotopy type of the circle: it receives a weak homotopy
equivalence from the simplicial circle. -/
theorem exists_geometricWeakEquivalence_circleKan :
    ∃ f : simplicialLoopCircle.{u} ⟶ circleKan.{u}.obj, simplicialGeometricWeakEquivalences f :=
  ⟨kanReplacementUnit.app _, simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (anodyneExtensions_kanReplacementUnit _)⟩

/-- The circle is a compact object of the ∞-category of spaces. -/
theorem isCompactObject_circleKan : IsCompactObject.{u + 1, u} (spaces.ofKan circleKan.{u}) :=
  let ⟨f, hf⟩ := exists_geometricWeakEquivalence_circleKan
  isCompactObject_spaces_of_finite _ f hf

/-- **HTT Remark 5.4.1.6**: the finite simplicial set cannot in general be a Kan complex. The circle
is a compact space, but it is not a retract of a finite Kan complex in the homotopy category of
spaces. -/
theorem isEmpty_retract_circleKan_of_finite_kanComplex (Y : SSet.{u}) [Y.KanComplex] [Y.Finite] :
    IsEmpty (Retract (toKanHomotopyCategory.obj circleKan.{u}.obj)
      (toKanHomotopyCategory.obj Y)) := by
  let C := simplicialLoopCircle.{u}
  let X := kanReplacement.obj C
  let : X.KanComplex := kanComplex_kanReplacement _
  let a : G.{u} := Multiplicative.ofAdd (ULift.up 1)
  let π : (Δ[1] : SSet.{u}) ⟶ C := coequalizer.π _ _
  -- The map from the circle to the nerve of `ℤ` which sends the loop to a generator.
  let q : (Δ[1] : SSet.{u}) ⟶ BG :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (show SingleObj.star G.{u} ⟶ SingleObj.star _ from a))
  let g₀ : C ⟶ BG := coequalizer.desc q (by
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl)
  have sq : CommSq g₀ (kanReplacementUnit.app C) (terminal.from BG) (terminal.from X) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨g, hg⟩ : ∃ g : X ⟶ BG, kanReplacementUnit.app C ≫ g = g₀ := by
    have := (anodyneExtensions_kanReplacementUnit C (terminal.from BG) (mem_fibrations _))
    exact ⟨(this.sq_hasLift sq).exists_lift.some.l, (this.sq_hasLift sq).exists_lift.some.fac_left⟩
  let s : X _⦋1⦌ := SSet.yonedaEquiv (π ≫ kanReplacementUnit.app C)
  have hs : X.δ 1 s = X.δ 0 s := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ kanReplacementUnit.app C))
      (coequalizer.condition _ _).symm
  let e : Edge (X.δ 1 s) (X.δ 1 s) := Edge.mk s rfl hs.symm
  refine isEmpty_retract_of_label (X := X) g e fun m n h ↦ ?_
  have ha : label g e.edge = a := by
    have h : g.app (op ⦋1⦌) s = SSet.yonedaEquiv q := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hg]
      exact congrArg SSet.yonedaEquiv (coequalizer.π_desc _ _)
    exact (congrArg groupLabel h).trans
      (congrArg groupLabel ((SSet.yonedaEquiv (X := BG) (n := ⦋1⦌)).apply_symm_apply _))
  have h' : a ^ m = a ^ n := ha ▸ h
  have h'' := congrArg (fun z : G.{u} ↦ (Multiplicative.toAdd z).down) h'
  simpa [a] using h''

end

end HigherToposTheory
