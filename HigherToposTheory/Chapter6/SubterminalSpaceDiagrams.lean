module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.SubterminalPresheaves

import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Diagrams of spaces with contractible or empty values

A diagram of spaces all of whose values are contractible or empty is a subterminal object of the
quasicategory of diagrams
([HTT Definition 5.5.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=511)). We give limit
criteria for such diagrams and the property of subterminal objects used with effective epimorphisms.

## Main results

- `isLimitDiagram_of_forall_isFinal`: a cone whose values are all final objects is a limit diagram,
  in any quasicategory.
- `isLimitDiagram_of_isEmpty_value`: a cone of spaces is a limit diagram if some value of its base
  is empty.
- `isTruncatedObject_functionSpace_of_forall` and `isFinal_functionSpace_of_forall`: being
  subterminal, or final, is detected on the values of a diagram.
- `nonempty_edge_functionSpace_of_cylinder`: a map `D ⊗ Δ¹ ⟶ C` gives a morphism in `Fun(D, C)`.
- `nonempty_vertex_of_isFinal_spaces` and `subsingleton_π₀_of_isFinal_spaces`: a final object of
  `spaces` is nonempty and has only one path component.
- `IsEffectiveEpimorphism.nonempty_edge_of_isTruncatedObject`: if `c → d` is an effective
  epimorphism, every subterminal object which receives a morphism from `c` receives one from `d`.

The index `D` of the diagrams is any simplicial set in the universe of `spaces.{u}`, not necessarily
the lift of one in the universe `u`. The presheaves on small quasicategories, and their subterminal
objects, are in `SubterminalPresheaves`. Several private lemmas of that module are stated for a
general index and are used here through `import all`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A map between simplicial sets which both lift against all monomorphisms over the point is a
homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_of_rlp_terminal {A B : SSet.{u}} (f : A ⟶ B)
    (hA : (monomorphisms SSet.{u}).rlp (terminal.from A))
    (hB : (monomorphisms SSet.{u}).rlp (terminal.from B)) : HasSimplicialHomotopyInverse f := by
  have := hA (⊥ : B.Subcomplex).ι (monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι (terminal.from A)
    (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨H, h₀, h₁, -⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hA
    (f := f ≫ sq.lift) (g := 𝟙 A) rfl (terminalIsTerminal.hom_ext _ _)
  obtain ⟨H', h₀', h₁', -⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hB
    (f := sq.lift ≫ f) (g := 𝟙 B) rfl (terminalIsTerminal.hom_ext _ _)
  exact ⟨sq.lift, ⟨homotopyOfCoherentCylinder H h₀ h₁⟩, ⟨homotopyOfCoherentCylinder H' h₀' h₁'⟩⟩

/-- If a map `p` pulled back along `b : B ⟶ S` is a trivial fibration, then the simplicial set of
sections of `p` over `b` lifts against all monomorphisms over the point. -/
private theorem rlp_terminal_sectionSpace {E S B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (h : (monomorphisms SSet.{u}).rlp (pullback.snd p b)) :
    (monomorphisms SSet.{u}).rlp (terminal.from (sectionSpace p b)) := by
  intro K L i hi
  let : Mono i := hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hf := (sectionSpaceHomEquiv p b K f).property
  let φ : B ⊗ K ⟶ pullback p b := pullback.lift (sectionSpaceHomEquiv p b K f).val (fst B K) hf
  have hBi : Mono (B ◁ i) := by
    change Mono ((tensorLeft B).map i)
    infer_instance
  have := h (B ◁ i) hBi
  have sq' : CommSq φ (B ◁ i) (pullback.snd p b) (fst B L) :=
    ⟨by simp only [φ, pullback.lift_snd, whiskerLeft_fst]⟩
  let l : L ⟶ sectionSpace p b := (sectionSpaceHomEquiv p b L).symm
    ⟨sq'.lift ≫ pullback.fst p b, by
      rw [Category.assoc, pullback.condition, sq'.fac_right_assoc]⟩
  refine CommSq.HasLift.mk' ⟨l, ?_, terminalIsTerminal.hom_ext _ _⟩
  apply (sectionSpaceHomEquiv p b K).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
  change B ◁ i ≫ sq'.lift ≫ pullback.fst p b = _
  rw [sq'.fac_left_assoc, pullback.lift_fst]

/-- The projection `C_{y/} ⟶ C`, pulled back along a diagram `b` of final objects, is a trivial
fibration: its fibers are the spaces of maps from `y` to a final object. -/
private theorem rlp_pullback_snd_undercategory {B C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌)
    (b : B ⟶ C) (h : ∀ z, IsFinal C (b.app (op ⦋0⦌) z)) :
    (monomorphisms SSet.{u}).rlp
      (pullback.snd
        (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) b) := by
  let p := simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _
    ((isLeftFibration_iff_leftFibrations _).2
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback p b) hp)) fun t ↦ ?_
  let x := b.app (op ⦋0⦌) (SSet.yonedaEquiv t)
  have ht : t ≫ b = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  let e : pullback (pullback.snd p b) t ≅ leftMappingSpace y x :=
    pullbackLeftPullbackSndIso p b t ≪≫ pullback.congrHom rfl ht ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace y x
  apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [show terminal.from (pullback (pullback.snd p b) t) = e.hom ≫ terminal.from _ from
    terminalIsTerminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    ((monomorphisms SSet.{u}).rlp.of_isIso _)
    (leftMappingSpace_terminal_rlp_of_isFinal y x (h _))

/-- **Cones of final objects are limits.** Let `q : K◁ ⟶ C` be a cone in a quasicategory such that
the value at every vertex, including the cone point, is a final object. Then `q` is a limit
diagram. No size condition on `K` is needed. -/
theorem isLimitDiagram_of_forall_isFinal {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) (h : ∀ z, IsFinal C (q.app (op ⦋0⦌) z)) :
    IsLimitDiagram q := by
  rw [isLimitDiagram_iff_representableSectionRestriction]
  exact fun y ↦ hasSimplicialHomotopyInverse_of_rlp_terminal _
    (rlp_terminal_sectionSpace _ q (rlp_pullback_snd_undercategory y q h))
    (rlp_terminal_sectionSpace _ _ (rlp_pullback_snd_undercategory y _ fun _ ↦ h _))

/-! ### Maps from the point -/

/-- **Points of a Kan complex as edges of `spaces`.** An object of the quasicategory of spaces
receives an edge from the one-point space exactly when the underlying Kan complex is nonempty. -/
theorem nonempty_edge_onePointSpace_iff (x : spaces.{u} _⦋0⦌) :
    Nonempty (SSet.Edge (spaces.ofKan onePointSpace.{u}) x) ↔
      Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌) := by
  constructor
  · rintro ⟨e⟩
    refine presheaves.spaceNonempty_of_edge e ?_
    rw [spaces.vertexEquiv_ofKan]
    exact ⟨PUnit.unit⟩
  · rintro ⟨v⟩
    let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
    let g : onePointSpace.{u}.obj ⟶ (spaces.vertexEquiv x).obj :=
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm v
    exact ⟨(spacesEdge g).ofEq rfl (spaces.ofKan_vertexEquiv x)⟩

/-- A final object of `spaces` has a point. -/
theorem nonempty_vertex_of_isFinal_spaces {t : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t) :
    Nonempty ((spaces.vertexEquiv t).obj _⦋0⦌) := by
  obtain ⟨e, h₁, h₀⟩ := ht.exists_hom (spaces.ofKan onePointSpace)
  exact (nonempty_edge_onePointSpace_iff t).1 ⟨SSet.Edge.mk e h₁ h₀⟩

/-- A final object of `spaces` has at most one path component. By
`nonempty_vertex_of_isFinal_spaces` it has exactly one. -/
theorem subsingleton_π₀_of_isFinal_spaces {t : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t) :
    Subsingleton (π₀ (spaces.vertexEquiv t).obj) := by
  let : (spaces.vertexEquiv t).obj.KanComplex := (spaces.vertexEquiv t).property
  have h := (isTruncatedObject_neg_two_iff_isFinal t).2 ht
  rw [← spaces.ofKan_vertexEquiv t] at h
  have hW := (isTruncatedObject_spaces_iff (-2) (spaces.vertexEquiv t).obj).1 h
  simp only [IsHomotopyTruncated, le_refl, ↓reduceIte] at hW
  have : Subsingleton (ZerothHomotopy |(spaces.vertexEquiv t).obj|) := hW.1.injective.subsingleton
  exact (realizationComponentEquiv _).subsingleton

/-- A vertex of the undercategory `C_{y/}` over `x` gives an edge from `y` to `x`. -/
private theorem nonempty_edge_simplicialUndercategoryProjection {C : SSet.{u}} [C.Quasicategory]
    (y : C _⦋0⦌) (e : (simplicialUndercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Nonempty (SSet.Edge y ((simplicialUndercategoryProjection (SSet.const y)).app (op ⦋0⦌) e)) := by
  let i := simplicialUndercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨a, ha₁, ha₀⟩ := (isInitial_pointUndercategoryIdentity y).exists_hom (i.hom.app (op ⦋0⦌) e)
  let E := (SSet.Edge.mk a ha₁ ha₀).map (joinExtensionsProjection (SSet.const y))
  exact ⟨E.ofEq (joinExtensionsProjection_app_identity y) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialUndercategoryIsoShared_projection _) (op ⦋0⦌)) e)⟩

/-- A section over `b` of the projection from pointed spaces picks a point in every value. -/
private theorem isEmpty_sectionSpace_pointedSpaces {B : SSet.{u + 1}} (b : B ⟶ spaces.{u})
    (z : B _⦋0⦌) (hz : IsEmpty ((spaces.vertexEquiv (b.app (op ⦋0⦌) z)).obj _⦋0⦌)) :
    IsEmpty ((sectionSpace pointedSpacesProjection.{u} b) _⦋0⦌) := by
  suffices h : ∀ a : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u},
      a = SSet.const (spaces.ofKan onePointSpace) →
      IsEmpty ((sectionSpace (simplicialUndercategoryProjection a) b) _⦋0⦌) from
    h _ (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm
  rintro a rfl
  refine ⟨fun σ ↦ not_nonempty_iff.2 hz ?_⟩
  let s := sectionSpaceHomEquiv _ b _ (SSet.yonedaEquiv.symm σ)
  let w : (B ⊗ (Δ[0] : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌ := (z, stdSimplex.obj₀Equiv.symm 0)
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app s.property (op ⦋0⦌)) w
  obtain ⟨e⟩ := nonempty_edge_simplicialUndercategoryProjection _ (s.val.app (op ⦋0⦌) w)
  exact (nonempty_edge_onePointSpace_iff _).1 ⟨e.ofEq rfl hw⟩

/-- **A cone over a diagram with an empty value.** Let `q : K◁ ⟶ spaces` be a cone such that the
Kan complex at some vertex `k` of `K` is empty. Then `q` is a limit diagram. The Kan complex at the
cone point is automatically empty, since it maps to the one at `k`. -/
theorem isLimitDiagram_of_isEmpty_value {K : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ spaces.{u})
    (k : K _⦋0⦌) (hk : IsEmpty ((spaces.vertexEquiv
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)).obj _⦋0⦌)) :
    IsLimitDiagram q := by
  rw [isLimitDiagram_iff_pointedSectionRestriction]
  let r := sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection.{u} q
  have h₀ := isEmpty_sectionSpace_pointedSpaces (simplicialLeftConeDiagram.app K ≫ q) k hk
  have h (n : SimplexCategoryᵒᵖ) : IsEmpty ((sectionSpace pointedSpacesProjection.{u}
      (simplicialLeftConeDiagram.app K ≫ q)).obj n) :=
    ⟨fun x ↦ h₀.false ((sectionSpace _ _).map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩
  have h' (n : SimplexCategoryᵒᵖ) : IsEmpty ((sectionSpace pointedSpacesProjection.{u} q).obj n) :=
    ⟨fun x ↦ (h n).false (r.app n x)⟩
  have (n : SimplexCategoryᵒᵖ) : IsIso (r.app n) := (isIso_iff_bijective _).2
    ⟨fun x ↦ ((h' n).false x).elim, fun x ↦ ((h n).false x).elim⟩
  have : IsIso r := NatIso.isIso_of_isIso_app r
  exact hasSimplicialHomotopyInverse_of_isIso r

/-! ### Subterminal and final diagrams -/

/-- Evaluating the vertex of `Fun(D, C)` given by a diagram returns the value of the diagram. -/
theorem evalAtVertex_functionSpaceVertexEquiv {D C : SSet.{u}} (g : D ⟶ C) (s : D _⦋0⦌) :
    (evalAtVertex s C).app (op ⦋0⦌) (functionSpaceVertexEquiv D C g) = g.app (op ⦋0⦌) s := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv D C g),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex]
  have he : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv D C g)) =
      fst _ (Δ[0] : SSet.{u}) ≫ g := by
    have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [hδ, Category.id_comp] using uncurry_functionSpaceDiagramPoint g Δ[0]
  rw [he, lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]

/-- `Fun(D, spaces)` has a final object whose values are final. -/
private theorem exists_isFinal_functionSpace (D : SSet.{u + 1}) :
    ∃ T : ((ihom D).obj spaces.{u}) _⦋0⦌, IsFinal _ T ∧
      ∀ s, IsFinal spaces.{u} ((evalAtVertex s spaces.{u}).app (op ⦋0⦌) T) := by
  let I : SSet.{u + 1} := ↑(⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
  let p : I ⟶ (ihom D).obj spaces.{u} := SSet.Subcomplex.isInitialBot.to _
  obtain ⟨a, ha⟩ := presheaves.finiteLimits_functorSpace D finite_bot_subcomplex p
  have := isIso_simplicialOvercategoryProjection_of_isInitial SSet.Subcomplex.isInitialBot p
  have hT := ha.map_iso (asIso (simplicialOvercategoryProjection p))
  exact ⟨_, hT, fun s ↦ (presheaves.isLeftExact_value _ s).isFinal_image hT⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Subterminal diagrams are detected pointwise.** A diagram `g : D ⟶ spaces` whose values are
all subterminal, that is, empty or contractible, is a subterminal object of `Fun(D, spaces)`. No
size condition on `D` is needed. For presheaves on a small quasicategory see
`presheaves.isTruncatedObject_of_subterminalValues`. -/
theorem isTruncatedObject_functionSpace_of_forall {D : SSet.{u + 1}} (g : D ⟶ spaces.{u})
    (hg : ∀ s, IsTruncatedObject (-1) (g.app (op ⦋0⦌) s)) :
    IsTruncatedObject (-1) (functionSpaceVertexEquiv D spaces.{u} g) := by
  obtain ⟨T, hT, hTs⟩ := exists_isFinal_functionSpace D
  let f := presheaves.edgeToFinal hT (functionSpaceVertexEquiv D spaces.{u} g)
  have hSelf : IsLimitDiagram (selfPullbackCone f) := by
    apply limitDiagram_of_pointwise
    intro s
    rw [presheaves.selfPullbackCone_map]
    refine (presheaves.selfPullbackCone_limit_iff _
      (presheaves.finiteLimits_spaces finite_horn₂₂ _)).2 ?_
    refine (isTruncatedObject_source_iff_isTruncatedMorphism
      (isTruncatedObject_of_isFinal _ (hTs s)) _).1 ?_
    exact (evalAtVertex_functionSpaceVertexEquiv g s).symm ▸ hg s
  exact (isTruncatedObject_source_iff_isTruncatedMorphism
    (isTruncatedObject_of_isFinal _ hT) f).2
    ((presheaves.selfPullbackCone_limit_iff f
      (presheaves.finiteLimits_functorSpace _ finite_horn₂₂ _)).1 hSelf)

set_option backward.isDefEq.respectTransparency false in
/-- **Final diagrams are detected pointwise.** A diagram `g : D ⟶ spaces` whose values are all
final, that is, contractible, is a final object of `Fun(D, spaces)`. -/
theorem isFinal_functionSpace_of_forall {D : SSet.{u + 1}} (g : D ⟶ spaces.{u})
    (hg : ∀ s, IsFinal spaces.{u} (g.app (op ⦋0⦌) s)) :
    IsFinal ((ihom D).obj spaces.{u}) (functionSpaceVertexEquiv D spaces.{u} g) := by
  obtain ⟨T, hT, hTs⟩ := exists_isFinal_functionSpace D
  let f := presheaves.edgeToFinal hT (functionSpaceVertexEquiv D spaces.{u} g)
  have : IsIso (HomotopyCategory.homMk f) := by
    refine (PointwiseIsomorphisms.isIso_homMk_iff f).2 fun s ↦ ?_
    refine (isTruncatedMorphism_neg_two_iff_isIso (f.map (evalAtVertex s spaces.{u}))).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism
        (isTruncatedObject_of_isFinal _ (hTs s)) _).1 ?_)
    exact (evalAtVertex_functionSpaceVertexEquiv g s).symm ▸
      (isTruncatedObject_neg_two_iff_isFinal _).2 (hg s)
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_iff_of_iso
    (asIso (HomotopyCategory.homMk f)) _).2 ((isTruncatedObject_neg_two_iff_isFinal _).2 hT))

/-! ### Morphisms of diagrams -/

private theorem curry_fst_eq {D C : SSet.{u}} (g : D ⟶ C) :
    SSet.yonedaEquiv (curry (fst D (Δ[0] : SSet.{u}) ≫ g)) = functionSpaceVertexEquiv D C g := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_curry]
  have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (by simpa only [hδ, Category.id_comp] using uncurry_functionSpaceDiagramPoint g Δ[0] :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv D C g)) = _).symm

private theorem whiskerLeft_δ_eq (D : SSet.{u}) :
    D ◁ stdSimplex.δ (1 : Fin 2) = fst D (Δ[0] : SSet.{u}) ≫ ι₀ ∧
      D ◁ stdSimplex.δ (0 : Fin 2) = fst D (Δ[0] : SSet.{u}) ≫ ι₁ := by
  have hδ₁ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have hδ₀ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  constructor <;> apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const]
    exact (congrArg (snd D _ ≫ ·) hδ₁).trans (SSet.comp_const _ _)
  · simp
  · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const]
    exact (congrArg (snd D _ ≫ ·) hδ₀).trans (SSet.comp_const _ _)

/-- A cylinder `D ⊗ Δ¹ ⟶ C` is a morphism of `Fun(D, C)` between its two ends. -/
theorem nonempty_edge_functionSpace_of_cylinder {D C : SSet.{u}}
    (H : D ⊗ (Δ[1] : SSet.{u}) ⟶ C) {g₀ g₁ : D ⟶ C} (h₀ : ι₀ ≫ H = g₀) (h₁ : ι₁ ≫ H = g₁) :
    Nonempty (SSet.Edge (functionSpaceVertexEquiv D C g₀) (functionSpaceVertexEquiv D C g₁)) := by
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv (curry H)) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_fst_eq, ← curry_natural_left, ← h₀,
      (whiskerLeft_δ_eq D).1, Category.assoc]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_fst_eq, ← curry_natural_left, ← h₁,
      (whiskerLeft_δ_eq D).2, Category.assoc]

/-- A diagram extends to the right cone with any final object as cone point. -/
theorem exists_rightCone_of_isFinal {K C : SSet.{u}} [C.Quasicategory] (d : K ⟶ C) {z : C _⦋0⦌}
    (hz : IsFinal C z) : ∃ q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ q = d ∧ simplicialJoinInr K Δ[0] ≫ q = SSet.const z := by
  have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection z).1 hz
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have := h _ (monomorphisms.infer_property (initial.to K))
  have sq : CommSq (initial.to _) (initial.to K)
    (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) d :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let c := simplicialOvercategoryHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) K sq.lift
  exact ⟨c.val, by rw [← simplicialOvercategoryProjection_homEquiv, sq.fac_right], c.property⟩

/-! ### Subterminal objects and effective epimorphisms -/

/-- An object of a full subcategory is `k`-truncated if it is so in the ambient quasicategory. -/
theorem IsTruncatedObject.of_fullSubcategory {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {k : ℤ} {c : (fullSubcategory C P : SSet.{u}) _⦋0⦌}
    (hc : IsTruncatedObject k c.val) : IsTruncatedObject k c := by
  intro d
  have := isIso_rightMappingSpaceMap_fullSubcategory_ι P d c
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso d c).hom) k).2
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory C P).ι d c)) k).2
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso d.val c.val).hom) k).1
    (hc d.val)

/-- Objects of a full subcategory are joined by an edge if they are so in the ambient
simplicial set. -/
theorem nonempty_edge_fullSubcategory {C : SSet.{u}} {P : ObjectProperty C.HomotopyCategory}
    {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌} (h : Nonempty (SSet.Edge x.val y.val)) :
    Nonempty (SSet.Edge x y) := by
  obtain ⟨e⟩ := h
  have he : e.edge ∈ (fullSubcategory C P).obj (op ⦋1⦌) :=
    (mem_fullSubcategory_obj_one P e.edge).2
      ⟨e.src_eq.symm ▸ (mem_fullSubcategory_obj_zero P x.val).1 x.property,
        e.tgt_eq.symm ▸ (mem_fullSubcategory_obj_zero P y.val).1 y.property⟩
  exact ⟨SSet.Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩

/-- **Maps out of the target of an effective epimorphism into a subterminal object.** Let
`f : c → d` be an effective epimorphism and let `y` be a `(-1)`-truncated object. Then `d` has a
morphism to `y` as soon as `c` has one. Indeed `d` is the colimit of a Čech nerve of `f`, all of
whose terms map to `c`, and the maps to `y` are unique up to a contractible choice. The ambient
quasicategory is arbitrary. -/
theorem IsEffectiveEpimorphism.nonempty_edge_of_isTruncatedObject {C : SSet.{u}} [C.Quasicategory]
    {c d y : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f)
    (hy : IsTruncatedObject (-1) y) (hc : Nonempty (SSet.Edge c y)) : Nonempty (SSet.Edge d y) := by
  obtain ⟨V, hV, hres⟩ := hf
  obtain ⟨g⟩ := hc
  have h₀ : V.forget.app (op ⦋0⦌) (CechTruncation.degreeVertex 0) = c := by
    rw [← hV.degree_zero, ← CechTruncation.const_degreeVertex_zero_comp_forget, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have h := nonempty_rightMappingSpace_apex_of_isColimitDiagram hres hy fun k ↦ by
    rw [nonempty_rightMappingSpace_iff_nonempty_edge]
    obtain ⟨e⟩ := CechTruncation.nonempty_edge_degreeVertex_zero k
    rw [augmentedSimplicialObjectConeEquiv_inl]
    exact ⟨((e.map V.forget).ofEq rfl h₀).comp g⟩
  rw [nonempty_rightMappingSpace_iff_nonempty_edge, augmentedSimplicialObjectConeEquiv_inr] at h
  have h₁ : SSet.yonedaEquiv V.augmentationVertex = d := by
    rw [← hV.augmentation, AugmentedSimplicialObjectIn.augmentationVertex, SSet.yonedaEquiv_comp]
    rfl
  exact h₁ ▸ h

end

end HigherToposTheory
