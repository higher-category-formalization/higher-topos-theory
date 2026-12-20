import HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-! The projection `Δ¹ → Δ⁰` preserves all mapping spaces into the terminal
vertex of `Δ¹`. It loses the empty mapping space from vertex 1 to vertex 0.
The chosen Kan extension into the nerve of the codiscrete category on
`Bool` has component `false ⟶ true` at the terminal vertex. -/

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace LeftKanExtensionAtObjectExample

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev P := (Δ[0] : SSet.{0})
private abbrev D := nerve (Codiscrete Bool)
private abbrev collapse : I ⟶ P := stdSimplex.isTerminalObj₀.from I
private abbrev vertex (a : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm a

private def arrow : I ⟶ D :=
  (codiscreteNerveHomEquivVertices I Bool).symm (fun x ↦
    Codiscrete.mk (stdSimplex.obj₀Equiv x == (1 : Fin 2)))

private abbrev F : LeftExtensionCylinder collapse ⟶ D :=
  LeftExtensionCylinder.projection collapse ≫ arrow

private def extension : LeftExtension collapse (LeftExtensionCylinder.sourceIn collapse ≫ F) :=
  LeftExtension.cylinderEquiv.symm ⟨F, rfl⟩

private theorem extension_toCylinder : extension.toCylinder = F := by
  rw [← LeftExtension.cylinderEquiv_apply_val]
  exact congrArg (fun w : {d : LeftExtensionCylinder collapse ⟶ D //
      LeftExtensionCylinder.sourceIn collapse ≫ d = LeftExtensionCylinder.sourceIn collapse ≫ F} ↦ w.val)
    (Equiv.apply_symm_apply LeftExtension.cylinderEquiv ⟨F, rfl⟩)

private theorem extension_isLeftKan : extension.IsLeftKan := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let q := factorizationData innerAnodyneExtensions innerFibrations
    (LeftExtensionCylinder.projection collapse)
  let : InnerFibration q.p := ⟨q.hp⟩
  let : q.Z.Quasicategory := quasicategory_of_innerFibration q.p
  have hi : Mono q.i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ q.hi)
  have ht := rlp_terminal_from_nerveCodiscrete Bool
  let sq : CommSq extension.toCylinder q.i (terminal.from D) (terminal.from q.Z) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((ht _ hi).sq_hasLift sq).exists_lift
  refine ⟨⟨q.Z, inferInstance, q.p, q.i, q.hi.categoricalEquivalence, q.fac,
    l.l, l.fac_left, fun x ↦ ?_⟩⟩
  exact (isRelativeColimitDiagram_terminal_iff _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations
      (by rwa [trivialKanFibrations_eq_rlp_monomorphisms]) _)

private theorem mappingIntoLast (a : I _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap collapse a (vertex 1))) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have hp (v : I _⦋0⦌) : collapse.app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  have h₁ := isTerminal_rightMappingSpace_stdSimplex (Fin.le_last i)
  have h₂ : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (collapse.app (op ⦋0⦌) (vertex i)) (collapse.app (op ⦋0⦌) (vertex 1))) := by
    rw [hp, hp]
    exact isTerminal_rightMappingSpace_stdSimplex (le_refl (0 : Fin 1))
  have := isIso_of_isTerminal h₁ h₂
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap collapse (vertex i) (vertex 1))
  infer_instance

-- At the other object the mapping space can be empty even though its image has a vertex.
example : ¬ IsIso (toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap collapse (vertex 1) (vertex 0))) := by
  intro h
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : P.Quasicategory := quasicategory_stdSimplex 0
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (vertex 1) (vertex 0)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (collapse.app (op ⦋0⦌) (vertex 1)) (collapse.app (op ⦋0⦌) (vertex 0))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  obtain ⟨g, _, _⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 h
  have hp (v : I _⦋0⦌) : collapse.app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  have hv : Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace
      (collapse.app (op ⦋0⦌) (vertex 1)) (collapse.app (op ⦋0⦌) (vertex 0))) _⦋0⦌) := by
    rw [hp, hp]
    exact (nonempty_rightMappingSpace_stdSimplex_vertices_iff _ _).2 (le_refl (0 : Fin 1))
  obtain ⟨v⟩ := hv
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    ((nonempty_rightMappingSpace_stdSimplex_vertices_iff _ _).1 ⟨g.app (op ⦋0⦌) v⟩)

private theorem component_eq_arrow : extension.componentMap (vertex 1) = arrow := by
  rw [LeftExtension.componentMap_eq, ← LeftExtension.prismIn_toCylinder, extension_toCylinder,
    F, LeftExtensionCylinder.prismIn_projection_assoc,
    IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

-- The specified component has distinct endpoints and is invertible.
example :
    codiscreteNerveHomEquivVertices I Bool (extension.componentMap (vertex 1)) (vertex 0) =
      Codiscrete.mk false ∧
    codiscreteNerveHomEquivVertices I Bool (extension.componentMap (vertex 1)) (vertex 1) =
      Codiscrete.mk true ∧
    IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (SSet.yonedaEquiv (extension.componentMap (vertex 1))))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [component_eq_arrow, arrow, Equiv.apply_symm_apply, vertex, Equiv.apply_symm_apply]
    rfl
  · rw [component_eq_arrow, arrow, Equiv.apply_symm_apply, vertex, Equiv.apply_symm_apply]
    rfl
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : P.Quasicategory := quasicategory_stdSimplex 0
  exact extension.isIso_component_of_isLeftKan extension_isLeftKan (vertex 1) mappingIntoLast

end

end LeftKanExtensionAtObjectExample
