module

import all HigherToposTheory.Chapter6.EtaleRepresentability.PrismLifting
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChosenSection
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.EtaleRepresentability.EndpointComparison
import all HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import all HigherToposTheory.Chapter6.EtaleRepresentability.FiberDetection
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers

section
/-! HTT 6.3.5.25, pp. 630–631. Read the lifted triangle in the homotopy
category of arrows. The endpoint identifications leave the chosen simplices
of the comparison and of the Cartesian square unchanged. -/

open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe v

namespace HigherToposTheory.EtaleRepresentabilityAssembly

variable {C D : SSet.{v}} (R : C ⟶ D) {p : (Δ[1] : SSet.{v}) ⟶ D}
    {ρ α : (Δ[1] : SSet.{v}) ⟶ C}

/-- Whiskering the class of B gives the class of the literal postcomposition,
with both endpoints identified. This also applies to evaluation at a vertex. -/
private theorem whiskerEdge25 (B : Edge (triangleVertex25 ρ) (triangleVertex25 α)) :
    natTransWhiskerRight R rfl rfl (homMk B) =
      homMk ((B.map (GenericLift.post R)).ofEq
        (functionSpaceVertexEquiv_post ρ R) (functionSpaceVertexEquiv_post α R)) := by
  unfold natTransWhiskerRight
  rw [mapHomotopyCategory_map_homMk]
  exact EtaleRepresentableUniversal.eqToHom_homMk_eqToHom
    (B.map (GenericLift.post R)) _ rfl _ _

/-- Use the very triangle returned by `GenericLift.withBottom` to factor the
given square through the chart in the form required for transport. -/
private theorem whiskerTriangle25
    (c : Edge (triangleVertex25 p) (triangleVertex25 (ρ ≫ R)))
    (s : Edge (triangleVertex25 p) (trianglePost25 R α))
    (B : Edge (triangleVertex25 ρ) (triangleVertex25 α))
    (τ : Edge.CompStruct (chartForLift25 R c) (B.map (GenericLift.post R)) s) :
    homMk c ≫ natTransWhiskerRight R rfl rfl (homMk B) =
      homMk (s.ofEq rfl (functionSpaceVertexEquiv_post α R)) := by
  rw [whiskerEdge25 R B]
  apply HomotopyCategory.homMk_comp_homMk
  exact τ.ofEq rfl rfl rfl

/-- Identifying the target of the chosen square preserves its Cartesian class. -/
private theorem whiskerCartesian25
    (s : Edge (triangleVertex25 p) (trianglePost25 R α))
    (hs : IsCartesianHom (arrowEndpoint D 1) (homMk s)) :
    IsCartesianHom (arrowEndpoint D 1)
      (homMk (s.ofEq rfl (functionSpaceVertexEquiv_post α R))) := by
  suffices ∀ {w} (e : trianglePost25 R α = w),
      IsCartesianHom (arrowEndpoint D 1) (homMk (s.ofEq rfl e)) from
    this (functionSpaceVertexEquiv_post α R)
  rintro _ rfl
  exact hs


end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
/-! HTT 6.3.5.25, pp. 630–631. Pass the lifted comparison to the vertex
calculation with the chosen section and the same two Cartesian squares. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

variable {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
  {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
  {T : X _⦋0⦌} {η : Edge (smallToLargeSheavesObj.{u} X T)
    ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))}

/-- The comparison factors the chosen fiber square through the tautological
chart. Its bottom edge is the very equivalence specifying the section. -/
private theorem genericJoin25 (ht : IsFinal X T)
    (d : EtaleFiberData α hX (smallToLargeSheavesObj X T) η) (f : X.Edge d.repObj T)
    (g₀ : Edge (pasteObj25 hX T) (edgeTgt α)) (hi : IsIso (homMk g₀))
    (hη : homMk η = pasteUnit25 hX T ≫ (mapHomotopyCategory (lTopSheafRestriction hX)).map
      (homMk g₀)) :
    let R := lTopSheafRestriction hX
    let D := (largeSheaves.{u} X : SSet.{u + 2})
    ∃ (B : Edge (triangleVertex25 (pasteRep25 hX f)) (triangleVertex25 α))
      (s' : functorHomotopyObj (pasteLeft25 f) ⟶ functorHomotopyObj (α ≫ R)),
      IsIso (homMk (B.map (arrowEndpoint _ 1))) ∧
      pasteChart25 hX f ≫ natTransWhiskerRight R rfl rfl (homMk B) = s' ∧
      IsCartesianHom (arrowEndpoint D 1) (pasteChart25 hX f) ∧
      IsCartesianHom (arrowEndpoint D 1) s' ∧
      eqToHom (congrArg HomotopyCategory.mk (triangleLeft25 f).symm) ≫
        evalNatTrans s' (stdSimplex.obj₀Equiv.symm 1) ≫
        eqToHom (congrArg (fun x ↦ HomotopyCategory.mk (R.app (op ⦋0⦌) x))
          (edge_δ_zero α).symm) = homMk η ∧
      (B.map (arrowEndpoint _ 1)).edge = g₀.edge := by
  intro R D
  obtain ⟨c, hc, s, hcart, _, _, _, heval, B, τ, hB, hbottom⟩ :=
    genericAssemble25 ht d f g₀ hi hη
  refine ⟨B, homMk (s.ofEq rfl (functionSpaceVertexEquiv_post α R)), hB, ?_,
    pasteCartesian25 hX f, whiskerCartesian25 R s hcart, heval, hbottom⟩
  rw [← hc]
  exact whiskerTriangle25 R c s B τ


end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.EtaleRepresentableUniversal (IsRepresentableByEtaleMorphism)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

/-- HTT 6.3.5.25, p. 631. Evaluating the chosen square and then taking
either horizontal edge tests the same equivalence as evaluating that edge.
The endpoint identifications leave the underlying simplex unchanged. -/
private theorem isIso_evaluatedEndpoint_iff {C D : SSet.{u}}
    {ρ α : (Δ[1] : SSet.{u}) ⟶ C}
    (B : Edge (functionSpaceVertexEquiv _ _ ρ) (functionSpaceVertexEquiv _ _ α))
    (E : C ⟶ D) (i : Fin 2) :
    let b := (B.map (GenericLift.post E)).ofEq
      (functionSpaceVertexEquiv_post ρ E) (functionSpaceVertexEquiv_post α E)
    IsIso (homMk (b.map (arrowEndpoint D i))) ↔
      IsIso (homMk ((B.map (arrowEndpoint C i)).map E)) := by
  intro b
  apply UniversalToposSheafMorphisms.isIso_homMk_of_edge_eq
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i E) (op ⦋1⦌)) B.edge


/-- HTT 6.3.5.25, p. 631. Apply the fiber test to the actual evaluated
comparison at each topos. Its lower edge is already an equivalence by
functoriality, so the test supplies the upper equivalences needed to
transport the given étale presentation. -/
private theorem representedOfEvaluatedEndpoints25
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (B : Edge (functionSpaceVertexEquiv _ _ ρ) (functionSpaceVertexEquiv _ _ α))
    (hρ : IsRepresentableByEtaleMorphism ρ)
    (h1 : IsIso (homMk (B.map (arrowEndpoint _ 1))))
    (detect : ∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
      let E := lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1}
      let b := (B.map (GenericLift.post E)).ofEq
        (functionSpaceVertexEquiv_post ρ E) (functionSpaceVertexEquiv_post α E)
      IsIso (homMk (b.map (arrowEndpoint _ 1))) →
        IsIso (homMk (b.map (arrowEndpoint _ 0)))) :
    IsRepresentableByEtaleMorphism α := by
  refine representedOfVertexEquivalences25 B hρ h1 ?_
  intro v
  let E := lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1}
  refine (isIso_evaluatedEndpoint_iff B E 0).mp (detect v
    ((isIso_evaluatedEndpoint_iff B E 1).mpr ?_))
  rw [← mapHomotopyCategory_map_homMk]
  exact @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory E) _ h1


end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.EtaleRepresentableUniversal (IsRepresentableByEtaleMorphism evalNatTrans)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

/-- HTT 6.3.5.25, p. 631. At each topos the two Cartesian faces over the
specified point identify the fibers of the upper map of the evaluated B.
These fiber comparisons transport the étale presentation along B. -/
private theorem representedOfTerminalTests25
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (B : Edge (functionSpaceVertexEquiv _ _ ρ) (functionSpaceVertexEquiv _ _ α))
    (hρ : IsRepresentableByEtaleMorphism ρ)
    (h1 : IsIso (homMk (B.map (arrowEndpoint _ 1))))
    (hp : ∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
      let E := lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1}
      let b := (B.map (GenericLift.post E)).ofEq
        (functionSpaceVertexEquiv_post ρ E) (functionSpaceVertexEquiv_post α E)
      ∀ y : (spaces.vertexEquiv (edgeVertex (α ≫ E) 1)).obj _⦋0⦌,
        ∃ (q : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1})
          (K : functorHomotopyObj q ⟶ functorHomotopyObj (ρ ≫ E)),
          IsFinal spaces.{u + 1} (edgeVertex q 1) ∧
          IsCartesianHom (arrowEndpoint spaces.{u + 1} 1) K ∧
          IsCartesianHom (arrowEndpoint spaces.{u + 1} 1) (K ≫ homMk b) ∧
          ∀ m, spacesπ₀.map (evalNatTrans (K ≫ homMk b) (stdSimplex.obj₀Equiv.symm 1)) m =
            π₀.mk y) :
    IsRepresentableByEtaleMorphism α := by
  refine representedOfEvaluatedEndpoints25 B hρ h1 ?_
  intro v E b hb
  exact terminalArrowCriterion (@terminalFiberWitness.{u + 1}) b hb (hp v)


end HigherToposTheory.EtaleGroupoidResolution

end
