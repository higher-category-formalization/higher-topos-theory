module

import HigherToposTheory.Chapter7.ContractibleFiberSummands
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import HigherToposTheory.Chapter2.InfinityColimits
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import all LeanFormalizations.Quasicategories.JoinExtensions

/-! Witnesses for `rlp_monomorphisms_summandPrecompositionMap`.

* In a contractible Kan complex (the map to the point is a trivial Kan fibration) every
  undercategory is contractible, so every vertex of it is initial. Hence for *every* arrow `f`
  and every target `y` the summand hypothesis holds for the summand of all components, and
  precomposition with `f` is a trivial Kan fibration. The same holds for the reduction
  `rlp_monomorphisms_summandPrecompositionMap_of_existsUnique` with any union of components
  `P` that meets the image of every undercategory mapping space over the target.
* The nerve `coherentIso` of the walking isomorphism is such a Kan complex. Its forward edge
  `coherentIso.hom` is a non-identity equivalence: its endpoints are different vertices.
* In every quasicategory, the identity arrow of a vertex `c` satisfies the hypothesis for the
  summand of all components, because the identity is initial in `C_{c/}`. -/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (componentSubcomplex IsInitial isInitial_iff_boundary
  boundaryFirstVertex leftMappingSpace_terminal_rlp_of_isInitial
  isInitial_pointUndercategoryIdentity)
open HigherToposTheory
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial

namespace HigherToposTheoryExamples.ContractibleFiberSummands

universe u

noncomputable section

private theorem rlp_terminal_of_iso {A B : SSet.{u}} (e : A ≅ B)
    (h : (monomorphisms SSet.{u}).rlp (terminal.from A)) :
    (monomorphisms SSet.{u}).rlp (terminal.from B) := by
  rw [show terminal.from B = e.inv ≫ terminal.from A from terminal.hom_ext _ _]
  exact RespectsIso.precomp _ e.inv _ h

private theorem componentSubcomplex_true {X : SSet.{u}} :
    componentSubcomplex (fun _ : π₀ X ↦ True) = ⊤ := by
  ext d x
  simp [componentSubcomplex]

/-- In a contractible simplicial set every vertex is initial: every boundary extends. -/
theorem isInitial_of_rlp_terminal {X : SSet.{u}}
    (hX : (monomorphisms SSet.{u}).rlp (terminal.from X)) (x : X _⦋0⦌) : IsInitial X x := by
  rw [isInitial_iff_boundary]
  intro n a _
  have := hX _ (monomorphisms.infer_property (∂Δ[n + 1]).ι)
  have sq : CommSq a (∂Δ[n + 1]).ι (terminal.from X) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- A nonempty simplicial set all of whose vertices are initial is contractible. -/
theorem rlp_terminal_of_forall_isInitial {X : SSet.{u}} (x₀ : X _⦋0⦌)
    (hX : ∀ x, IsInitial X x) : (monomorphisms SSet.{u}).rlp (terminal.from X) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  match n with
  | 0 =>
    refine ⟨⟨{ l := SSet.const x₀, fac_left := ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
    ext
  | n + 1 =>
    obtain ⟨l, hl⟩ := (isInitial_iff_boundary.1 (hX (a.app _ (boundaryFirstVertex n)))) n a rfl
    exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Every undercategory of a point of a contractible quasicategory is contractible. -/
theorem rlp_terminal_simplicialUndercategory {C : SSet.{u}}
    (hC : (monomorphisms SSet.{u}).rlp (terminal.from C)) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    (monomorphisms SSet.{u}).rlp (terminal.from (simplicialUndercategory p)) := by
  obtain ⟨x, rfl⟩ : ∃ x, (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) = p :=
    ⟨SSet.yonedaEquiv p, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  have hx := (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x).1
    (isInitial_of_rlp_terminal hC x)
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at hx
  rw [show terminal.from (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) =
    simplicialUndercategoryProjection _ ≫ terminal.from C from terminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hx hC

/-- **Witness for an arbitrary arrow.** In a contractible quasicategory, for every arrow `f`
and every target `y`, the summand hypothesis of `rlp_monomorphisms_summandPrecompositionMap`
holds for the summand of all components, so precomposition with `f` is a trivial Kan
fibration. -/
theorem rlp_monomorphisms_summandPrecompositionMap_of_contractible {C : SSet.{u}}
    [C.Quasicategory] (hC : (monomorphisms SSet.{u}).rlp (terminal.from C))
    (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C) :
    (monomorphisms SSet.{u}).rlp (summandPrecompositionMap f y (fun _ ↦ True)) := by
  refine rlp_monomorphisms_summandPrecompositionMap _ _ _ (fun g h hy ↦ ?_)
  rw [undercategorySummand, componentSubcomplex_true]
  refine rlp_terminal_of_iso (Subcomplex.topIso _).symm ?_
  exact leftMappingSpace_terminal_rlp_of_isInitial _ _
    (isInitial_of_rlp_terminal (rlp_terminal_simplicialUndercategory hC _) _)

/-- A contractible simplicial set has a vertex. -/
theorem nonempty_of_rlp_terminal {X : SSet.{u}}
    (hX : (monomorphisms SSet.{u}).rlp (terminal.from X)) : Nonempty (X _⦋0⦌) := by
  have := hX _ (monomorphisms.infer_property (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
  have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨SSet.yonedaEquiv sq.lift⟩

/-- A contractible simplicial set has at most one component. -/
theorem subsingleton_π₀_of_rlp_terminal {X : SSet.{u}}
    (hX : (monomorphisms SSet.{u}).rlp (terminal.from X)) : Subsingleton (π₀ X) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  obtain ⟨e, h₁, h₀⟩ := (isInitial_of_rlp_terminal hX a).exists_hom b
  exact π₀.sound (Edge.mk e h₁ h₀)

/-- **Witness for the reduction to Proposition 7.2.2.12.** In a contractible quasicategory, for
every arrow `f` and target `y`, the undercategory mapping spaces are homotopically discrete with
a single component, so the hypotheses of
`rlp_monomorphisms_summandPrecompositionMap_of_existsUnique` hold for the summand of all
components. -/
theorem rlp_monomorphisms_summandPrecompositionMap_of_existsUnique_contractible {C : SSet.{u}}
    [C.Quasicategory] (hC : (monomorphisms SSet.{u}).rlp (terminal.from C))
    (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C) :
    (monomorphisms SSet.{u}).rlp (summandPrecompositionMap f y (fun _ ↦ True)) := by
  have hM (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f) :=
    leftMappingSpace_terminal_rlp_of_isInitial _ (sliceArrow f g h)
      (isInitial_of_rlp_terminal (rlp_terminal_simplicialUndercategory hC _) (sliceArrow f f rfl))
  refine rlp_monomorphisms_summandPrecompositionMap_of_existsUnique f y _
    (fun g h _ c ↦ ?_) (fun g h hy ↦ ?_)
  · have := subsingleton_π₀_of_rlp_terminal (hM g h)
    rw [show (· = c) = fun _ ↦ True from
      funext fun d ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩,
      componentSubcomplex_true]
    exact rlp_terminal_of_iso (Subcomplex.topIso _).symm (hM g h)
  · have := subsingleton_π₀_of_rlp_terminal (hM g h)
    obtain ⟨v⟩ := nonempty_of_rlp_terminal (hM g h)
    exact ⟨π₀.mk v, trivial, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- **Witness for the reduction with an arbitrary summand.** In a contractible quasicategory,
for every arrow `f`, target `y` and union of components `P` that meets the image of every
undercategory mapping space `Map_{C_{x/}}(f, g)` with `g` ending at `y`, the hypotheses of
`rlp_monomorphisms_summandPrecompositionMap_of_existsUnique` hold for `P`. -/
theorem rlp_monomorphisms_summandPrecompositionMap_of_existsUnique_contractible_of_exists
    {C : SSet.{u}} [C.Quasicategory] (hC : (monomorphisms SSet.{u}).rlp (terminal.from C))
    (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C) (P : π₀ (CompositionSpace f y) → Prop)
    (hP : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y), ∃ c, P (undercategoryComponentMap f y g h hy c)) :
    (monomorphisms SSet.{u}).rlp (summandPrecompositionMap f y P) := by
  have hM (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f) :=
    leftMappingSpace_terminal_rlp_of_isInitial _ (sliceArrow f g h)
      (isInitial_of_rlp_terminal (rlp_terminal_simplicialUndercategory hC _) (sliceArrow f f rfl))
  refine rlp_monomorphisms_summandPrecompositionMap_of_existsUnique f y P
    (fun g h _ c ↦ ?_) (fun g h hy ↦ ?_)
  · have := subsingleton_π₀_of_rlp_terminal (hM g h)
    rw [show (· = c) = fun _ ↦ True from
      funext fun d ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩,
      componentSubcomplex_true]
    exact rlp_terminal_of_iso (Subcomplex.topIso _).symm (hM g h)
  · have := subsingleton_π₀_of_rlp_terminal (hM g h)
    obtain ⟨c, hc⟩ := hP g h hy
    exact ⟨c, hc, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- The nerve of the walking isomorphism is contractible: every object of the walking
isomorphism is initial. -/
theorem rlp_terminal_coherentIso :
    (monomorphisms SSet.{u}).rlp (terminal.from coherentIso.{u}) := by
  refine rlp_terminal_of_forall_isInitial coherentIso.x₀ (fun x ↦ ?_)
  rw [← nerveEquiv.symm_apply_apply x]
  exact (isInitial_nerve_iff_nonempty_isInitial _).2 ⟨Limits.IsInitial.ofUnique _⟩

/-- The forward edge of the walking isomorphism, as an arrow. -/
abbrev isoArrow : ArrowShape.{u} ⟶ coherentIso.{u} :=
  arrowCone (SSet.yonedaEquiv.symm coherentIso.hom.edge)

/-- The forward edge of the walking isomorphism is not an identity: its endpoints differ. -/
theorem sourcePoint_isoArrow_ne_targetPoint :
    sourcePoint ≫ isoArrow.{u} ≠ targetPoint ≫ isoArrow.{u} := by
  intro h
  change sourcePoint ≫ arrowShapeIso.hom ≫ _ = targetPoint ≫ arrowShapeIso.hom ≫ _ at h
  rw [sourcePoint_arrowShapeIso_assoc, targetPoint_arrowShapeIso_assoc] at h
  rw [Edge.δ_one_yonedaEquiv_symm, Edge.δ_zero_yonedaEquiv_symm] at h
  have h₀ : coherentIso.x₀.{u} = coherentIso.x₁ := SSet.yonedaEquiv.symm.injective h
  have h₁ := congrArg nerveEquiv h₀
  simp [coherentIso.x₀, coherentIso.x₁, nerveEquiv, WalkingIso.zero, WalkingIso.one] at h₁

/-- **Non-identity equivalence witness.** Precomposition with the forward edge of the walking
isomorphism, restricted to the summand of all components, is a trivial Kan fibration for
every target. -/
theorem rlp_monomorphisms_summandPrecompositionMap_isoArrow
    (y : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) :
    (monomorphisms SSet.{u}).rlp (summandPrecompositionMap isoArrow y (fun _ ↦ True)) :=
  rlp_monomorphisms_summandPrecompositionMap_of_contractible rlp_terminal_coherentIso _ y

/-- The same statement, as a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_summandPrecompositionMap_isoArrow
    (y : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (summandPrecompositionMap isoArrow y (fun _ ↦ True)) :=
  LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_summandPrecompositionMap_isoArrow y)

section Identity

variable {C : SSet.{u}} [C.Quasicategory]

/-- The vertex of `C_{c/}` given by the constant arrow at `c` is initial. -/
private theorem isInitial_vertexEquiv_symm_const (c : C _⦋0⦌) (p : (Δ[0] : SSet.{u}) ⟶ C)
    (hp : p = SSet.const c) (g : ArrowShape.{u} ⟶ C) (hg : g = SSet.const c)
    (h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ g = p) :
    IsInitial _ ((simplicialUndercategoryVertexEquiv p).symm ⟨g, h⟩) := by
  subst hp hg
  have hv : (simplicialUndercategoryVertexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).symm
      ⟨SSet.const c, h⟩ = LeanFormalizations.Quasicategories.pointUndercategoryIdentity c := by
    apply Under.UnderMorphism.ext
    rw [simplicialUndercategoryVertexEquiv_symm_apply,
      ← simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
    rfl
  rw [hv]
  exact isInitial_pointUndercategoryIdentity c

/-- **Identity witness.** Precomposition with the identity of `c`, restricted to the summand
of all components, is a trivial Kan fibration for every target of every quasicategory. -/
theorem rlp_monomorphisms_summandPrecompositionMap_const (c : C _⦋0⦌)
    (y : (Δ[0] : SSet.{u}) ⟶ C) :
    (monomorphisms SSet.{u}).rlp
      (summandPrecompositionMap (SSet.const c : ArrowShape.{u} ⟶ C) y (fun _ ↦ True)) := by
  refine rlp_monomorphisms_summandPrecompositionMap _ _ _ (fun g h hy ↦ ?_)
  rw [undercategorySummand, componentSubcomplex_true]
  refine rlp_terminal_of_iso (Subcomplex.topIso _).symm ?_
  exact leftMappingSpace_terminal_rlp_of_isInitial _ _
    (isInitial_vertexEquiv_symm_const c _ (SSet.comp_const _ _) _ rfl _)

end Identity

end

end HigherToposTheoryExamples.ContractibleFiberSummands
