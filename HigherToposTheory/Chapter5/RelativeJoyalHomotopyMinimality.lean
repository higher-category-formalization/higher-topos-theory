module

public import HigherToposTheory.Chapter5.CoherentBoundaryHomotopy
public import HigherToposTheory.Chapter2.MinimalModels
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import HigherToposTheory.Chapter2.JoyalModelCategory
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Raw Joyal relative homotopies give the minimal-model relation

In the proof of (1) ⇒ (2) of
[HTT Proposition 5.4.1.2, April 9, 2017, printed pp. 419–420](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=437),
Lemma 5.4.1.1 counts simplices `Δⁿ → C` modulo homotopy relative to `∂Δⁿ` in the Joyal
model structure, and minimality of `C₀ ⊆ C` is then used to conclude that "no two distinct
elements of `S` are homotopic in `C` relative to `∂Δⁿ`". Minimality
(HTT Definition 2.3.3.1) is phrased with cylinders `B × Δ¹` whose vertex edges are
equivalences. This file proves that the first relation implies the second.

For a monomorphism `i : A ⟶ B`, a quasicategory `X`, `a : A ⟶ X` and maps `f g : B ⟶ X`,
`isHomotopicRelOver_of_relativeLeftHomotopy` turns a relative left homotopy with a categorical
equivalence as cylinder projection into `IsHomotopicRelOver (terminal.from X) i a _ f g`.
The cylinder need not be fibrant. We factor its projection in the Joyal model structure,
extend the homotopy along the trivial cofibration, and lift the two endpoint sections
through the Leibniz cotensor of the trivial fibration against `i`
(`exists_coherentHomotopy_relative_over_of_rlp`). This gives a coherent interval relative
to `A` (`exists_coherentRel_of_relativeLeftHomotopy`), whose forward edge is the required
cylinder. `eq_of_relativeLeftHomotopy_of_range_le_minimalModel` is the boundary case used in
HTT 5.4.1.2.

This follows the sketch on Hub #4091. The endpoint and uncurrying computations are adapted
from Shared `LeanFormalizations.Quasicategories.CoherentRelativeRetraction` and
`LeanFormalizations.Quasicategories.SectionSpaceRestriction`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra
open Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeJoyalHomotopyMinimality

noncomputable section

private theorem point_pre {A B E : SSet.{u}} (i : A ⟶ B) (f : B ⟶ E) :
    functionSpaceDiagramPoint f ≫ (pre i).app E = functionSpaceDiagramPoint (i ≫ f) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply]
    using functionSpaceVertexEquiv_pre i f

private theorem point_post {B E Y : SSet.{u}} (p : E ⟶ Y) (f : B ⟶ E) :
    functionSpaceDiagramPoint f ≫ (ihom B).map p = functionSpaceDiagramPoint (f ≫ p) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply]
    using functionSpaceVertexEquiv_post f p

/-- Two maps that agree along a monomorphism `i` and over a trivial fibration `p` are joined
by a coherent interval that is constant along `i` and lies over the common base map. -/
theorem exists_coherentHomotopy_relative_over_of_rlp
    {A B E Y : SSet.{u}} {i : A ⟶ B} [Mono i] {p : E ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p)
    {a : A ⟶ E} {r : B ⟶ Y} {f g : B ⟶ E}
    (hf : i ≫ f = a) (hg : i ≫ g = a) (hf' : f ≫ p = r) (hg' : g ≫ p = r) :
    ∃ L : B ⊗ coherentIso.{u} ⟶ E,
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ L = f ∧
      lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ L = g ∧
      (i ▷ coherentIso.{u}) ≫ L = fst A coherentIso ≫ a ∧
      L ≫ p = fst B coherentIso ≫ r := by
  let q : MonoidalClosed.internalHom.PullbackObjObj i p :=
    Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  let π : (ihom B).obj E ⟶ q.pt := q.π
  have hq : (monomorphisms SSet.{u}).rlp π :=
    SSet.rlp_monomorphisms_leibnizCotensor hp q
  let pr₁ : q.pt ⟶ (ihom A).obj E := q.fst
  let pr₂ : q.pt ⟶ (ihom B).obj Y := q.snd
  have hfst : π ≫ pr₁ = (pre i).app E := q.π_fst
  have hsnd : π ≫ pr₂ = (ihom B).map p := q.π_snd
  have hEq : functionSpaceDiagramPoint f ≫ π = functionSpaceDiagramPoint g ≫ π := by
    apply q.hom_ext
    · change (functionSpaceDiagramPoint f ≫ π) ≫ pr₁ = (functionSpaceDiagramPoint g ≫ π) ≫ pr₁
      rw [Category.assoc, Category.assoc, hfst, point_pre, point_pre, hf, hg]
    · change (functionSpaceDiagramPoint f ≫ π) ≫ pr₂ = (functionSpaceDiagramPoint g ≫ π) ≫ pr₂
      rw [Category.assoc, Category.assoc, hsnd, point_post, point_post, hf', hg']
  obtain ⟨K, h₀, h₁, hK⟩ :=
    exists_coherentHomotopy_over_of_rlp_monomorphisms hq
      (b := functionSpaceDiagramPoint f ≫ π) rfl hEq.symm
  let z : coherentIso.{u} ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let d := lift z (𝟙 coherentIso.{u})
  let k := d ≫ K
  have hkq : k ≫ π = z ≫ functionSpaceDiagramPoint f ≫ π := by
    simp only [k, d, Category.assoc, hK, CartesianMonoidalCategory.lift_fst_assoc]
  have hkpre : k ≫ (pre i).app E = z ≫ functionSpaceDiagramPoint a := by
    rw [← hfst, ← Category.assoc, hkq, Category.assoc, Category.assoc, hfst, point_pre, hf]
  have hkpost : k ≫ (ihom B).map p = z ≫ functionSpaceDiagramPoint r := by
    rw [← hsnd, ← Category.assoc, hkq, Category.assoc, Category.assoc, hsnd, point_post, hf']
  have endpoint (x : coherentIso.{u} _⦋0⦌) (t : B ⟶ E)
      (ht : lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const x) ≫ K = functionSpaceDiagramPoint t) :
      lift (𝟙 B) (SSet.const x) ≫ uncurry k = t := by
    let e : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const x
    have he : e ≫ d = lift (𝟙 (Δ[0] : SSet.{u})) e := by
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id]
      exact congrArg (fun a ↦ lift a e) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hek : e ≫ k = functionSpaceDiagramPoint t := by
      rw [← Category.assoc, he, ht]
    have hPoint :
        uncurry (functionSpaceDiagramPoint t) = fst B (Δ[0] : SSet.{u}) ≫ t := by
      have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
          𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [hc, Category.id_comp] using
        uncurry_functionSpaceDiagramPoint t (Δ[0] : SSet.{u})
    have hLift : lift (𝟙 B) (SSet.const x) =
        lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ Δ[0]) ≫ (B ◁ e) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [e, SSet.comp_const]
    rw [hLift, Category.assoc, ← uncurry_natural_left, hek, hPoint,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  refine ⟨uncurry k, endpoint _ _ h₀, endpoint _ _ h₁, ?_, ?_⟩
  · rw [← uncurry_pre_app, hkpre]
    exact uncurry_functionSpaceDiagramPoint a coherentIso
  · rw [← uncurry_natural_right, hkpost]
    exact uncurry_functionSpaceDiagramPoint r coherentIso

/-- A raw relative left homotopy into a quasicategory, whose cylinder projection is a
categorical equivalence, yields a coherent interval from `f` to `g` constant along `A`. -/
theorem exists_coherentRel_of_relativeLeftHomotopy
    {A B X : SSet.{u}} [X.Quasicategory] {i : A ⟶ B} [Mono i]
    {a : A ⟶ X} {f g : B ⟶ X}
    (h : CoherentBoundaryHomotopy.RelativeLeftHomotopy SSet.categoricalEquivalences i a f g) :
    ∃ L : B ⊗ coherentIso.{u} ⟶ X,
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ L = f ∧
      lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ L = g ∧
      (i ▷ coherentIso.{u}) ≫ L = fst A coherentIso ≫ a := by
  obtain ⟨P, b, H, hπ, hi₀, hi₁, hbH⟩ := h
  let : ModelCategory SSet.{u} := joyalModelCategory.{u}
  let fac := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) P.π
  let : Cofibration fac.i := ((mem_trivialCofibrations_iff _).1 fac.hi).1
  let : WeakEquivalence fac.i := ((mem_trivialCofibrations_iff _).1 fac.hi).2
  let : Fibration fac.p := (fibration_iff _).2 fac.hp
  let : WeakEquivalence P.π := (weakEquivalence_iff _).2 (by
    rw [joyalModelCategory_classes.{u}.2.1]
    exact hπ)
  let : WeakEquivalence fac.p := weakEquivalence_of_precomp_of_fac fac.fac
  have hp : (monomorphisms SSet.{u}).rlp fac.p := by
    rw [← joyalModelCategory_classes.{u}.1, cofibrations_rlp]
    exact (mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩
  let : Mono fac.i := by
    have hc := (cofibration_iff fac.i).1 inferInstance
    rw [joyalModelCategory_classes.{u}.1] at hc
    exact hc
  have he : categoricalEquivalences fac.i := by
    rw [← joyalModelCategory_classes.{u}.2.1]
    exact (weakEquivalence_iff _).1 inferInstance
  obtain ⟨H', hH'⟩ := extends_of_mono_categoricalEquivalence fac.i he H.h
  have hj₀ : (P.i₀ ≫ fac.i) ≫ fac.p = 𝟙 B := by
    rw [Category.assoc, fac.fac, P.i₀_π]
  have hj₁ : (P.i₁ ≫ fac.i) ≫ fac.p = 𝟙 B := by
    rw [Category.assoc, fac.fac, P.i₁_π]
  have hb₀ : i ≫ P.i₀ ≫ fac.i = b ≫ fac.i := by
    rw [← Category.assoc, hi₀]
  have hb₁ : i ≫ P.i₁ ≫ fac.i = b ≫ fac.i := by
    rw [← Category.assoc, hi₁]
  obtain ⟨L, hL₀, hL₁, hLrel, -⟩ :=
    exists_coherentHomotopy_relative_over_of_rlp hp hb₀ hb₁ hj₀ hj₁
  refine ⟨L ≫ H', ?_, ?_, ?_⟩
  · rw [← Category.assoc, hL₀, Category.assoc, hH', H.h₀]
  · rw [← Category.assoc, hL₁, Category.assoc, hH', H.h₁]
  · rw [← Category.assoc, hLrel]
    simp only [Category.assoc, hH', hbH]

/-- A coherent interval from `f` to `g` constant along `A` restricts along the forward edge of
`coherentIso` to a homotopy relative to `A` in the sense of minimal inner fibrations. -/
theorem isHomotopicRelOver_of_coherentRelativeFamily
    {A B X : SSet.{u}} {i : A ⟶ B} {a : A ⟶ X} {f g : B ⟶ X}
    (L : B ⊗ coherentIso.{u} ⟶ X)
    (h₀ : lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ L = f)
    (h₁ : lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ L = g)
    (hrel : (i ▷ coherentIso.{u}) ≫ L = fst A coherentIso ≫ a) :
    IsHomotopicRelOver (terminal.from X) i a (f ≫ terminal.from X) f g := by
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let F := (B ◁ j) ≫ L
  have end₀ : (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) ≫ (B ◁ j) =
      lift (𝟙 B) (SSet.const coherentIso.x₀) := by
    change lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ (B ◁ j) = _
    rw [CartesianMonoidalCategory.lift_whiskerLeft]
    congr 1
  have end₁ : (SSet.ι₁ : B ⟶ B ⊗ Δ[1]) ≫ (B ◁ j) =
      lift (𝟙 B) (SSet.const coherentIso.x₁) := by
    change lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ (B ◁ j) = _
    rw [CartesianMonoidalCategory.lift_whiskerLeft]
    congr 1
  apply (isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _).2
  refine ⟨F, ?_, ?_, ?_, fun x ↦ ?_⟩
  · dsimp only [F]
    rw [← Category.assoc, end₀, h₀]
  · dsimp only [F]
    rw [← Category.assoc, end₁, h₁]
  · dsimp only [F]
    calc
      (i ▷ Δ[1]) ≫ (B ◁ j) ≫ L = (A ◁ j) ≫ ((i ▷ coherentIso) ≫ L) := by
        simp only [whisker_exchange_assoc]
      _ = fst A Δ[1] ≫ a := by
        rw [hrel, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · let γ : coherentIso.{u} ⟶ X := lift (SSet.const x) (𝟙 coherentIso.{u}) ≫ L
    have hEdge : j ≫ γ = lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ F := by
      have e₁ : j ≫ lift (SSet.const x) (𝟙 coherentIso.{u}) = lift (SSet.const x) j := by
        rw [CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
      have e₂ : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ (B ◁ j) =
          lift (SSet.const x) j := by
        simp only [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
      dsimp only [γ, F]
      rw [← Category.assoc, e₁, ← Category.assoc, e₂]
    refine ⟨(coherentIso.invStructHom.map γ).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, cylinderEdge, ← hEdge, SSet.yonedaEquiv_comp]
    dsimp only [j]
    rw [Equiv.apply_symm_apply]

/-- A raw relative left homotopy in the Joyal model structure, from `f` to `g` relative to a
monomorphism `i : A ⟶ B`, gives the homotopy relation of minimal inner fibrations over the
point. -/
theorem isHomotopicRelOver_of_relativeLeftHomotopy
    {A B X : SSet.{u}} [X.Quasicategory] {i : A ⟶ B} [Mono i]
    {a : A ⟶ X} {f g : B ⟶ X}
    (h : CoherentBoundaryHomotopy.RelativeLeftHomotopy SSet.categoricalEquivalences i a f g) :
    IsHomotopicRelOver (terminal.from X) i a (f ≫ terminal.from X) f g := by
  obtain ⟨L, h₀, h₁, hrel⟩ := exists_coherentRel_of_relativeLeftHomotopy h
  exact isHomotopicRelOver_of_coherentRelativeFamily L h₀ h₁ hrel

/-- The boundary case: Joyal homotopy relative to `∂Δⁿ` gives `σ ∼ σ'`. -/
theorem isHomotopicRelBoundary_of_relativeLeftHomotopy
    {X : SSet.{u}} [X.Quasicategory] {n : ℕ} {σ σ' : (Δ[n] : SSet.{u}) ⟶ X}
    (h : CoherentBoundaryHomotopy.RelativeLeftHomotopy
      SSet.categoricalEquivalences (boundary n).ι ((boundary n).ι ≫ σ) σ σ') :
    IsHomotopicRelBoundary (terminal.from X) σ σ' :=
  isHomotopicRelOver_of_relativeLeftHomotopy h

/-- In the proof of HTT 5.4.1.2 (1) ⇒ (2): two simplices of the minimal model that are Joyal
homotopic relative to `∂Δⁿ` are equal. -/
theorem eq_of_relativeLeftHomotopy_of_range_le_minimalModel
    {X : SSet.{u}} [X.Quasicategory] [InnerFibration (terminal.from X)] {n : ℕ}
    {σ σ' : (Δ[n] : SSet.{u}) ⟶ X}
    (h : CoherentBoundaryHomotopy.RelativeLeftHomotopy
      SSet.categoricalEquivalences (boundary n).ι ((boundary n).ι ≫ σ) σ σ')
    (hσ : Subcomplex.range σ ≤ minimalModel (terminal.from X))
    (hσ' : Subcomplex.range σ' ≤ minimalModel (terminal.from X)) : σ = σ' :=
  (isHomotopicRelBoundary_of_relativeLeftHomotopy h).eq_of_range_le_minimalModel hσ hσ'

end

end HigherToposTheory.RelativeJoyalHomotopyMinimality
