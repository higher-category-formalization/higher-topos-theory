module

public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
public import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction

/-!
# The space of composites of a given pair

[HTT Remark 2.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=118),
April 2017, printed p. 100. Composition in a quasicategory has a contractible
space of choices. We use the actual fiber of restriction along the middle
horn inclusion. A compatible family is a family of actual filling triangles,
and the composite is restriction to the remaining edge.

The space of composites is a case of the simplicial set `fillerSpace S p` of
the maps `D ⟶ Y` that restrict to `p` on a subcomplex `S` of `D`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Fillers of a map on a subcomplex -/

section FillerSpace

variable {D Y K : SSet.{u}} (S : D.Subcomplex)

/-- The simplicial set of maps `D ⟶ Y` which restrict to `p` on the subcomplex `S`. -/
abbrev fillerSpace (p : (S : SSet.{u}) ⟶ Y) : SSet.{u} :=
  pullback ((pre S.ι).app Y) (functionSpaceDiagramPoint p)

private theorem standardPoint_eq_const (v : K ⟶ Δ[0]) :
    v = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Maps from `K` to the space of fillers of `p` are the maps `D ⊗ K ⟶ Y` which on `S ⊗ K` are the
projection to `S` followed by `p`. -/
def fillerFamilyEquiv (p : (S : SSet.{u}) ⟶ Y) : (K ⟶ fillerSpace S p) ≃
    {q : D ⊗ K ⟶ Y // S.ι ▷ K ≫ q = fst (S : SSet.{u}) K ≫ p} where
  toFun a := ⟨uncurry (a ≫ pullback.fst _ _), by
    rw [← uncurry_pre_app, Category.assoc, pullback.condition, ← Category.assoc,
      standardPoint_eq_const (a ≫ pullback.snd _ _), uncurry_functionSpaceDiagramPoint]⟩
  invFun q := pullback.lift (curry q.val) (stdSimplex.isTerminalObj₀.from K) (by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, q.property,
      standardPoint_eq_const (stdSimplex.isTerminalObj₀.from K), uncurry_functionSpaceDiagramPoint])
  left_inv a := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · rw [pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv q := by
    apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = q.val
    rw [pullback.lift_fst, uncurry_curry]

end FillerSpace

/-! ### Composites -/

/-- The original restriction from triangles to composable pairs. -/
abbrev compositionHornRestriction (C : SSet.{u}) :
    (ihom (Δ[2] : SSet.{u})).obj C ⟶ (ihom (horn.{u} 2 1).toSSet).obj C :=
  (pre (horn.{u} 2 1).ι).app C

/-- The strict space of filling triangles of the given composable pair. -/
abbrev compositionFillerSpace {C : SSet.{u}} (p : (horn.{u} 2 1).toSSet ⟶ C) : SSet.{u} :=
  pullback (compositionHornRestriction C) (functionSpaceDiagramPoint p)

/-- The composite of a filling triangle is its edge opposite the middle vertex. -/
def compositionFillerOuterEdge {C : SSet.{u}} (p : (horn.{u} 2 1).toSSet ⟶ C) :
    compositionFillerSpace p ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst _ _ ≫ (pre (stdSimplex.δ (1 : Fin 3))).app C

/-- Maps from a parameter into the composite space are exactly families of
triangles that restrict to the fixed pair throughout the parameter. -/
def compositionFillerFamilyEquiv {C U : SSet.{u}} (p : (horn.{u} 2 1).toSSet ⟶ C) :
    (U ⟶ compositionFillerSpace p) ≃
      {q : (Δ[2] : SSet.{u}) ⊗ U ⟶ C //
        ((horn.{u} 2 1).ι ▷ U) ≫ q = fst (horn.{u} 2 1).toSSet U ≫ p} :=
  fillerFamilyEquiv (horn.{u} 2 1) p

/-- The composite of a parameterized triangle is the actual restriction
of the family to the opposite edge. -/
theorem uncurry_compositionFillerOuterEdge {C U : SSet.{u}}
    (p : (horn.{u} 2 1).toSSet ⟶ C) (a : U ⟶ compositionFillerSpace p) :
    uncurry (a ≫ compositionFillerOuterEdge p) =
      (stdSimplex.δ (1 : Fin 3) ▷ U) ≫ (compositionFillerFamilyEquiv p a).val := by
  simp only [compositionFillerOuterEdge, ← Category.assoc, uncurry_pre_app]
  rfl

private theorem diagramPoint_pre {A B C : SSet.{u}} (i : A ⟶ B) (g : B ⟶ C) :
    functionSpaceDiagramPoint g ≫ (pre i).app C = functionSpaceDiagramPoint (i ≫ g) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_pre i g

/-- A specified filling triangle determines its literal vertex in the
space of composites. -/
def compositionFillerPoint {C : SSet.{u}} {p : (horn.{u} 2 1).toSSet ⟶ C}
    (q : (Δ[2] : SSet.{u}) ⟶ C) (hq : (horn.{u} 2 1).ι ≫ q = p) :
    (Δ[0] : SSet.{u}) ⟶ compositionFillerSpace p :=
  pullback.lift (functionSpaceDiagramPoint q) (𝟙 _) (by
    rw [compositionHornRestriction, diagramPoint_pre, hq, Category.id_comp])

/-- Reading the composite at the specified vertex returns the actual
opposite edge of its original triangle. -/
@[reassoc]
theorem compositionFillerPoint_outerEdge {C : SSet.{u}} {p : (horn.{u} 2 1).toSSet ⟶ C}
    (q : (Δ[2] : SSet.{u}) ⟶ C) (hq : (horn.{u} 2 1).ι ≫ q = p) :
    compositionFillerPoint q hq ≫ compositionFillerOuterEdge p =
      functionSpaceDiagramPoint (stdSimplex.δ (1 : Fin 3) ≫ q) := by
  rw [compositionFillerOuterEdge, ← Category.assoc, compositionFillerPoint,
    pullback.lift_fst, diagramPoint_pre]

/-- Joyal's characterization expressed on the original filling families.
For a family of composable pairs on `V`, every family of filling triangles
already prescribed on a subobject `U` extends over `V`. -/
theorem quasicategory_iff_extend_composition_families (C : SSet.{u}) :
    C.Quasicategory ↔ ∀ {U V : SSet.{u}} (i : U ⟶ V) [Mono i]
      (H : (horn.{u} 2 1).toSSet ⊗ V ⟶ C) (Q : (Δ[2] : SSet.{u}) ⊗ U ⟶ C),
      ((horn.{u} 2 1).ι ▷ U) ≫ Q = ((horn.{u} 2 1).toSSet ◁ i) ≫ H →
      ∃ F : (Δ[2] : SSet.{u}) ⊗ V ⟶ C,
        ((Δ[2] : SSet.{u}) ◁ i) ≫ F = Q ∧ ((horn.{u} 2 1).ι ▷ V) ≫ F = H := by
  rw [quasicategory_iff_trivialKanFibrations_pre_horn, trivialKanFibrations_eq_rlp_monomorphisms]
  constructor
  · intro h U V i hi H Q he
    have w : curry Q ≫ compositionHornRestriction C = i ≫ curry H := by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry, he]
    let sq : CommSq (curry Q) i (compositionHornRestriction C) (curry H) := ⟨w⟩
    obtain ⟨L⟩ := ((h i hi).sq_hasLift sq).exists_lift
    refine ⟨uncurry L.l, ?_, ?_⟩
    · rw [← uncurry_natural_left, L.fac_left, uncurry_curry]
    · rw [← uncurry_pre_app, L.fac_right, uncurry_curry]
  · intro h U V i hi
    let : Mono i := hi
    apply HasLiftingProperty.mk
    intro a b sq
    have he : ((horn.{u} 2 1).ι ▷ U) ≫ uncurry a = ((horn.{u} 2 1).toSSet ◁ i) ≫ uncurry b := by
      rw [← uncurry_pre_app, ← uncurry_natural_left, sq.w]
    obtain ⟨F, hF₀, hF₁⟩ := h i (uncurry b) (uncurry a) he
    exact ⟨⟨⟨curry F, by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, hF₀], by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry, hF₁]⟩⟩⟩

/-- The strict fiber over each composable pair is Kan and its terminal map
is a simplicial homotopy equivalence. -/
theorem compositionFillerSpace_contractible {C : SSet.{u}} [C.Quasicategory]
    (p : (horn.{u} 2 1).toSSet ⟶ C) :
    (compositionFillerSpace p).KanComplex ∧
      HasSimplicialHomotopyInverse (terminal.from (compositionFillerSpace p)) := by
  have hp : trivialKanFibrations (compositionHornRestriction C) :=
    (quasicategory_iff_trivialKanFibrations_pre_horn C).1 inferInstance
  have hpull : trivialKanFibrations
      (pullback.snd (compositionHornRestriction C) (functionSpaceDiagramPoint p)) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hterminal : trivialKanFibrations (terminal.from (compositionFillerSpace p)) := by
    rw [show terminal.from (compositionFillerSpace p) = pullback.snd _ _ ≫ terminal.from Δ[0] from
      terminalIsTerminal.hom_ext _ _]
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact trivialKanFibrations.comp_mem _ _ hpull (trivialKanFibrations.of_isIso _)
  refine ⟨?_, hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations
    hp (functionSpaceDiagramPoint p)⟩
  change Fibration (terminal.from (compositionFillerSpace p))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hterminal
  exact hterminal j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)

end

end HigherToposTheory
