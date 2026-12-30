module

import all HigherToposTheory.Chapter6.EtaleRepresentability.EndpointComparison
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalEvaluation
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.EtaleRepresentability.IdentityMark
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricAction
import all HigherToposTheory.Chapter6.EtaleRepresentability.ComparisonTransport
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChosenPoint
import all HigherToposTheory.Chapter6.EtaleRepresentability.ComparisonArrow
import all HigherToposTheory.Chapter6.EtaleRepresentability.PrismLifting

section
open CategoryTheory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport (evalLargeSheaf)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

/-- Restrict the comparison of evaluations to the given arrow. -/
private theorem terminalComparisonIso {C D : SSet.{u}} [D.Quasicategory]
    {F E : C ⟶ D} (H : SSet.Homotopy F E) (hi : ∀ x, IsIso (homMk (homEdge H x)))
    (a : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (natTransHom (homotopyPrecomp a H)) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have h := isIso_homMk_of_homEdge (homotopyPrecomp a H) (fun x ↦ by
    rw [homEdge_homotopyPrecomp]
    exact hi _)
  exact isIso_homMk_of_edge_eq _ (natTransEdge (homotopyPrecomp a H)) rfl h


variable {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {p : (Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (B : functorHomotopyObj ρ ⟶ functorHomotopyObj α)
    (c : functorHomotopyObj p ⟶ functorHomotopyObj (ρ ≫ lTopSheafRestriction f.targetTopos))
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction f.targetTopos))
    (h : c ≫ natTransWhiskerRight (lTopSheafRestriction f.targetTopos) rfl rfl B = s)
    (hρ : IsUniversalLTopSheafMorphism ρ) (hα : IsUniversalLTopSheafMorphism α)
    (hc : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) c)
    (hs : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) s)
    (V : Y _⦋0⦌)

include h hρ hα hc hs

/-- HTT 6.3.5.25, p. 631. Change evaluation on both Cartesian faces.
The outer face retains the class of the transported square s, with the
same comparison B as its second factor under the new evaluation. -/
private theorem lTopTerminalCartesianFaces
    {E : (lTopSheaves.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    (H : SSet.Homotopy (lTopSheafRestriction f.sourceTopos ≫ evalLargeSheaf Y V) E)
    (hi : ∀ x, IsIso (homMk (homEdge H x))) :
    let L := (largeGeometricMorphism f).inverseImage
    let θ := lTopBaseChangeComparisonHomotopy f
    let ev := evalLargeSheaf Y V
    let K := natTransWhiskerRight L rfl rfl c ≫ natTransHom (homotopyPrecomp ρ θ)
    let K' := natTransWhiskerRight ev rfl rfl K ≫ natTransHom (homotopyPrecomp ρ H)
    let b := natTransWhiskerRight E rfl rfl B
    let π := arrowEndpoint spaces.{u + 1} 1
    IsCartesianHom π K' ∧ IsCartesianHom π (K' ≫ b) ∧
      K' ≫ b = natTransWhiskerRight ev rfl rfl
        (natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α θ)) ≫
          natTransHom (homotopyPrecomp α H) := by
  intro L θ ev K K' b π
  have : ((ihom (Δ[1] : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : InnerFibration π := arrowTarget_innerFibration
  obtain ⟨left, outer⟩ := lTopTransportCartesianFacesAt f B c s h hρ hα hc hs V
  have eq := lTopArrowTransport f B c s h
  have w := arrowTransport (lTopSheafRestriction f.sourceTopos) ev E H B K _ eq
  refine ⟨(IsCartesianHom.comp_iff (isCartesianHom_of_isIso
    (terminalComparisonIso H hi ρ))).2 left, ?_, w⟩
  rw [w, ← eq, natTransWhiskerRight_comp ev rfl rfl rfl]
  exact (IsCartesianHom.comp_iff (isCartesianHom_of_isIso (terminalComparisonIso H hi α))).2 outer


open EtaleRepresentabilityAssembly.MarkDirect (slice explicitEvaluation explicitEvaluation_isIso)

/-- Evaluate at the actual LTop vertex v using the supplied slice isomorphism.
The class on the right uses this very identification on the target of α. -/
private theorem lTopVertexCartesianFaces {v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (iY : HomotopyCategory.mk (slice f.sourceTopos V) ≅ HomotopyCategory.mk v) :
    let E := lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1}
    let H := explicitEvaluation f.sourceTopos V iY
    let L := (largeGeometricMorphism f).inverseImage
    let θ := lTopBaseChangeComparisonHomotopy f
    let ev := evalLargeSheaf Y V
    let K := natTransWhiskerRight L rfl rfl c ≫ natTransHom (homotopyPrecomp ρ θ)
    let K' := natTransWhiskerRight ev rfl rfl K ≫ natTransHom (homotopyPrecomp ρ H)
    let b := natTransWhiskerRight E rfl rfl B
    let π := arrowEndpoint spaces.{u + 1} 1
    IsCartesianHom π K' ∧ IsCartesianHom π (K' ≫ b) ∧
      K' ≫ b = natTransWhiskerRight ev rfl rfl
        (natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α θ)) ≫
          natTransHom (homotopyPrecomp α H) :=
  lTopTerminalCartesianFaces f B c s h hρ hα hc hs V
    (explicitEvaluation f.sourceTopos V iY) (explicitEvaluation_isIso f.sourceTopos V iY)


end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open HigherToposTheory.EtaleRepresentableUniversal (evalNatTrans)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

local notation "mk₀" => SSet.HomotopyCategory.mk

/-- Move the point test through the two endpoint identifications of the bottom
component. The tested point belongs to the literal target of the component. -/
private theorem vertexPointOfComponent {a t b c z : spaces.{u} _⦋0⦌}
    (ha : a = t) (hz : z = c) (φ : mk₀ t ⟶ mk₀ z)
    (r : Edge a b) (k : Edge b c)
    (he : eqToHom (congrArg mk₀ ha) ≫ φ ≫ eqToHom (congrArg mk₀ hz) = homMk r ≫ homMk k)
    (ht : IsFinal spaces.{u} a)
    (y : (spaces.vertexEquiv z).obj _⦋0⦌)
    (hy : ∀ pt, mapπ₀ (spacesHom k).hom (mapπ₀ (spacesHom r).hom pt) =
      π₀.mk (cast (congrArg (fun x ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hz) y)) :
    IsFinal spaces.{u} t ∧ ∀ m : π₀ (spaces.vertexEquiv t).obj, spacesπ₀.map φ m = π₀.mk y := by
  subst t c
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at he
  refine ⟨ht, fun m ↦ ?_⟩
  rw [he, Functor.map_comp]
  have hm := hy m
  rw [← spacesπ₀_map_homMk, ← spacesπ₀_map_homMk] at hm
  exact hm


open LargeUniverseToposSheaves LTopUniversalSheafMorphisms
open EtaleRepresentabilityTransport (edgeTgt evalLargeSheaf isFinal_evalLargeSheaf)
open EtaleRepresentabilityAssembly (EtaleFiberData EtaleTransportData)
open EtaleRepresentabilityAssembly.MarkDirect (slice explicitEvaluation)

/-- HTT 6.3.5.25, p. 631. Evaluate over the selected point using the same
slice identification on the two Cartesian faces and on the bottom map. -/
private theorem lTopVertexPoint
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : Edge tX ((lTopSheafRestriction f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    {d : EtaleFiberData α f.targetTopos tX η} (tr : EtaleTransportData α f d)
    {p : (Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (B : functorHomotopyObj ρ ⟶ functorHomotopyObj α)
    (c : functorHomotopyObj p ⟶ functorHomotopyObj (ρ ≫ lTopSheafRestriction f.targetTopos))
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction f.targetTopos))
    (h : c ≫ natTransWhiskerRight (lTopSheafRestriction f.targetTopos) rfl rfl B = s)
    (hρ : IsUniversalLTopSheafMorphism ρ) (hα : IsUniversalLTopSheafMorphism α)
    (hc : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) c)
    (hsCart : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) s)
    (hp : edgeVertex p 1 = tX)
    (hs : eqToHom (congrArg mk₀ hp.symm) ≫ evalNatTrans s (stdSimplex.obj₀Equiv.symm 1) ≫
      eqToHom (congrArg (fun x ↦ mk₀ ((lTopSheafRestriction f.targetTopos).app (op ⦋0⦌) x))
        (edge_δ_zero α).symm) = homMk η)
    (V : Y _⦋0⦌) {v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (iY : mk₀ (slice f.sourceTopos V) ≅ mk₀ v) :
    let E := lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1}
    let H := explicitEvaluation f.sourceTopos V iY
    let L := (largeGeometricMorphism f).inverseImage
    let θ := lTopBaseChangeComparisonHomotopy f
    let ev := evalLargeSheaf Y V
    let K := natTransWhiskerRight L rfl rfl c ≫ natTransHom (homotopyPrecomp ρ θ)
    let K' := natTransWhiskerRight ev rfl rfl K ≫ natTransHom (homotopyPrecomp ρ H)
    let b := natTransWhiskerRight E rfl rfl B
    let π := arrowEndpoint spaces.{u + 1} 1
    ∀ y : (spaces.vertexEquiv (E.app (op ⦋0⦌) (edgeVertex α 1))).obj _⦋0⦌,
      (∀ pt, mapπ₀ (spacesHom (homEdge H (edgeTgt α))).hom
        (mapπ₀ (spacesHom (tr.botComp.map ev)).hom pt) =
          π₀.mk (cast (congrArg (fun x ↦ (spaces.vertexEquiv (E.app (op ⦋0⦌) x)).obj _⦋0⦌)
            (edge_δ_zero α).symm) y)) →
      IsFinal spaces.{u + 1} (edgeVertex ((p ≫ L) ≫ ev) 1) ∧
      IsCartesianHom π K' ∧ IsCartesianHom π (K' ≫ b) ∧
      ∀ m, spacesπ₀.map (evalNatTrans (K' ≫ b) (stdSimplex.obj₀Equiv.symm 1)) m = π₀.mk y := by
  intro E H L θ ev K K' b π y hy
  obtain ⟨left, outer, eq⟩ := lTopVertexCartesianFaces f B c s h hρ hα hc hsCart V iY
  have hb := lTopBottomComponent f tr V H s hp hs
  obtain ⟨ht, hpt⟩ := vertexPointOfComponent
    (congrArg ((L ≫ ev).app (op ⦋0⦌)) hp.symm)
    (congrArg (E.app (op ⦋0⦌)) (edge_δ_zero α).symm)
    (evalNatTrans (K' ≫ b) (stdSimplex.obj₀Equiv.symm 1))
    (tr.botComp.map ev) (homEdge H (edgeTgt α))
    (by rw [eq]; exact hb) (isFinal_evalLargeSheaf Y V tr.isFinal_LtX) y hy
  exact ⟨ht, left, outer, hpt⟩


/-- Remove the endpoint identifications in `evalNatTrans` for the literal
arrow-category projection used by the prism. -/
private theorem vertexPointUncast {a t z c : spaces.{u} _⦋0⦌}
    (ha : a = t) (hz : z = c) (φ : mk₀ a ⟶ mk₀ z)
    (y : (spaces.vertexEquiv z).obj _⦋0⦌)
    (ht : IsFinal spaces.{u} t)
    (hm : ∀ m, spacesπ₀.map (eqToHom (congrArg mk₀ ha.symm) ≫ φ ≫
      eqToHom (congrArg mk₀ hz)) m =
        π₀.mk (cast (congrArg (fun x ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hz) y)) :
    IsFinal spaces.{u} a ∧ ∀ m, spacesπ₀.map φ m = π₀.mk y := by
  subst t c
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  exact ⟨ht, hm⟩


open EtaleRepresentableUniversal (eval_functorHomotopyObj)

/-- The pointwise premise for the prism, before choosing the edge for b.
The same K and b occur in both Cartesianity and the point test. -/
private theorem prismVertexPoint {p ρ α : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (K : functorHomotopyObj p ⟶ functorHomotopyObj ρ)
    (b : functorHomotopyObj ρ ⟶ functorHomotopyObj α) :
    let π := arrowEndpoint spaces.{u} 1
    let one : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    ∀ y : (spaces.vertexEquiv (π.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ α))).obj _⦋0⦌,
      (IsFinal spaces.{u} (edgeVertex p 1) ∧
       IsCartesianHom π K ∧ IsCartesianHom π (K ≫ b) ∧
       ∀ m, spacesπ₀.map (evalNatTrans (K ≫ b) one) m =
         π₀.mk (cast (congrArg (fun x ↦ (spaces.vertexEquiv x).obj _⦋0⦌)
           (eval_functorHomotopyObj α one)) y)) →
      IsFinal spaces.{u} (π.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ p)) ∧
      IsCartesianHom π K ∧ IsCartesianHom π (K ≫ b) ∧
      ∀ m, spacesπ₀.map ((mapHomotopyCategory π).map (K ≫ b)) m = π₀.mk y := by
  intro π one y h
  obtain ⟨ht, left, outer, hm⟩ := h
  obtain ⟨ht', hm'⟩ := vertexPointUncast (eval_functorHomotopyObj p one)
    (eval_functorHomotopyObj α one) ((mapHomotopyCategory π).map (K ≫ b)) y ht hm
  exact ⟨ht', left, outer, hm'⟩


end HigherToposTheory.EtaleGroupoidResolution

end

section
/-! HTT 6.3.5.25, p. 631. At each test point use the geometric leg of
the identification fixed before taking the fiber. The same identification
of the target slice supplies the evaluation and the point calculation. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.SliceClassification (homEdge)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk

/-- Select the transported fiber and the slice identification for the
specified point. Evaluation sends the transported terminal object to a
final space and every component of that space to the component of y. -/
private theorem genericSelect25 {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (T : X _⦋0⦌) (ht : IsFinal X T)
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (g : Edge (rep hX) (edgeTgt α)) (hu : IsUniversalLTopSheafMorphism α)
    (hg : IsIso (homMk g))
    (i : mk₀ (lTopVertexOf hX) ≅ mk₀ (MarkDirect.slice hX T))
    (b : mk₀ (rep hX) ≅ mk₀ (rep hX)) (mark : JointCone.IdentityMark hX T ht i b)
    (legs : ∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌), ∀ y,
      let point := fixedTargetPoint (α := α) hX T g hg v y
      let f := point.choose
      let e := point.choose_spec.choose
      ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅ mk₀ v,
        i.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌} (htX : IsFinal _ tX)
    {η : Edge tX ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData α hX tX η)
    (hη : homMk (correctedSection hX ht htX b) ≫ homMk (g.map (lTopSheafRestriction hX)) =
      homMk η)
    (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (y : (spaces.vertexEquiv ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌)
      (edgeTgt α).val)).obj _⦋0⦌) :
    let point := fixedTargetPoint (α := α) hX T g hg v y
    let f := point.choose
    let V := f.inverseImage.app (op ⦋0⦌) T
    let ev := evalLargeSheaf (catInfinity.vertexEquiv v.val).1 V
    let L := (largeGeometricMorphism f).inverseImage
    ∃ (tr : EtaleTransportData α f d) (iY : mk₀ (MarkDirect.slice f.sourceTopos V) ≅ mk₀ v),
      let H := MarkDirect.explicitEvaluation f.sourceTopos V iY
      IsFinal spaces.{u + 1} (ev.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
      ∀ pt, mapπ₀ (spacesHom (homEdge H (edgeTgt α))).hom
        (mapπ₀ (spacesHom (tr.botComp.map ev)).hom pt) = π₀.mk y := by
  intro point f V ev L
  let e := point.choose_spec.choose
  let tr := (EtaleFiberData.transportWithPaste (α := α) hu f htX d).choose
  obtain ⟨iY, leg⟩ := legs v y
  refine ⟨tr, iY, ?_⟩
  intro H
  exact ⟨isFinal_evalLargeSheaf _ V tr.isFinal_LtX,
    bottomOnTargetFor hX ht htX b g hη d v f e H tr y point.choose_spec.choose_spec.2
      (mark htX v f e iY leg)⟩


end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleRepresentableUniversal (evalNatTrans)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk

/-- The test on one point of a diagram in spaces, phrased on the class of
the comparison to allow rewriting by `whiskerEdge25`. -/
private abbrev terminalPointTest25 {r a : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (b : functorHomotopyObj r ⟶ functorHomotopyObj a)
    (y : (spaces.vertexEquiv (edgeVertex a 1)).obj _⦋0⦌) : Prop :=
  ∃ (q : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (K : functorHomotopyObj q ⟶ functorHomotopyObj r),
    IsFinal spaces.{u} (edgeVertex q 1) ∧
    IsCartesianHom (arrowEndpoint spaces.{u} 1) K ∧
    IsCartesianHom (arrowEndpoint spaces.{u} 1) (K ≫ b) ∧
    ∀ m, spacesπ₀.map (evalNatTrans (K ≫ b) (stdSimplex.obj₀Equiv.symm 1)) m = π₀.mk y


/-- The chart supplied by the geometric leg has the required terminal
object and Cartesian composite, with the prescribed point at its bottom. -/
private theorem pointTestOfLeg25
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : Edge tX ((lTopSheafRestriction f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    {d : EtaleFiberData α f.targetTopos tX η} (tr : EtaleTransportData α f d)
    {p : (Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (B : functorHomotopyObj ρ ⟶ functorHomotopyObj α)
    (c : functorHomotopyObj p ⟶ functorHomotopyObj (ρ ≫ lTopSheafRestriction f.targetTopos))
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction f.targetTopos))
    (h : c ≫ natTransWhiskerRight (lTopSheafRestriction f.targetTopos) rfl rfl B = s)
    (hρ : IsUniversalLTopSheafMorphism ρ) (hα : IsUniversalLTopSheafMorphism α)
    (hc : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) c)
    (hsCart : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) s)
    (hp : edgeVertex p 1 = tX)
    (hs : eqToHom (congrArg mk₀ hp.symm) ≫ evalNatTrans s (stdSimplex.obj₀Equiv.symm 1) ≫
      eqToHom (congrArg (fun x ↦ mk₀ ((lTopSheafRestriction f.targetTopos).app (op ⦋0⦌) x))
        (edge_δ_zero α).symm) = homMk η)
    (V : Y _⦋0⦌) {v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (iY : mk₀ (MarkDirect.slice f.sourceTopos V) ≅ mk₀ v) :
    let E := lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1}
    let H := MarkDirect.explicitEvaluation f.sourceTopos V iY
    let ev := evalLargeSheaf Y V
    ∀ y : (spaces.vertexEquiv (edgeVertex (α ≫ E) 1)).obj _⦋0⦌,
      (∀ pt, mapπ₀ (spacesHom (homEdge H (edgeTgt α))).hom
        (mapπ₀ (spacesHom (tr.botComp.map ev)).hom pt) =
          π₀.mk (cast (congrArg (fun x ↦ (spaces.vertexEquiv (E.app (op ⦋0⦌) x)).obj _⦋0⦌)
            (edge_δ_zero α).symm) y)) →
      terminalPointTest25 (natTransWhiskerRight E rfl rfl B) y := by
  intro E H ev y hy
  let L := (largeGeometricMorphism f).inverseImage
  let K := natTransWhiskerRight L rfl rfl c ≫ natTransHom
    (homotopyPrecomp ρ (lTopBaseChangeComparisonHomotopy f))
  let K' := natTransWhiskerRight ev rfl rfl K ≫ natTransHom (homotopyPrecomp ρ H)
  exact ⟨(p ≫ L) ≫ ev, K',
    lTopVertexPoint f tr B c s h hρ hα hc hsCart hp hs V iY y hy⟩


/-- HTT 6.3.5.25, p. 631. For the given comparison at v, select the geometric
leg over each point of its evaluated target. The endpoint identification is
used only for the selection. The two Cartesian faces test the original y. -/
private theorem genericPointTest25 {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (T : X _⦋0⦌) (ht : IsFinal X T)
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (g : Edge (rep hX) (edgeTgt α)) (hα : IsUniversalLTopSheafMorphism α)
    (hg : IsIso (homMk g))
    (i : mk₀ (lTopVertexOf hX) ≅ mk₀ (MarkDirect.slice hX T))
    (a : mk₀ (rep hX) ≅ mk₀ (rep hX)) (mark : JointCone.IdentityMark hX T ht i a)
    (legs : ∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌), ∀ y,
      let point := fixedTargetPoint (α := α) hX T g hg v y
      let f := point.choose
      let e := point.choose_spec.choose
      ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅ mk₀ v,
        i.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌} (htX : IsFinal _ tX)
    {η : Edge tX ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData α hX tX η)
    (hη : homMk (correctedSection hX ht htX a) ≫ homMk (g.map (lTopSheafRestriction hX)) =
      homMk η)
    {p : (Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (B : Edge (functionSpaceVertexEquiv _ _ ρ) (functionSpaceVertexEquiv _ _ α))
    (c : functorHomotopyObj p ⟶ functorHomotopyObj (ρ ≫ lTopSheafRestriction hX))
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction hX))
    (h : c ≫ natTransWhiskerRight (f := ρ) (g := α) (lTopSheafRestriction hX)
      rfl rfl (homMk B) = s)
    (hρ : IsUniversalLTopSheafMorphism ρ)
    (hc : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) c)
    (hsCart : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) s)
    (hp : edgeVertex p 1 = tX)
    (hs : eqToHom (congrArg mk₀ hp.symm) ≫ evalNatTrans s (stdSimplex.obj₀Equiv.symm 1) ≫
      eqToHom (congrArg (fun x ↦ mk₀ ((lTopSheafRestriction hX).app (op ⦋0⦌) x))
        (edge_δ_zero α).symm) = homMk η)
    (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    let E := lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1}
    let b := (B.map (GenericLift.post E)).ofEq
      (functionSpaceVertexEquiv_post ρ E) (functionSpaceVertexEquiv_post α E)
    ∀ y : (spaces.vertexEquiv (edgeVertex (α ≫ E) 1)).obj _⦋0⦌,
      terminalPointTest25 (r := ρ ≫ E) (a := α ≫ E) (homMk b) y := by
  intro E b y
  let y' := cast (congrArg (fun x ↦ (spaces.vertexEquiv (E.app (op ⦋0⦌) x)).obj _⦋0⦌)
    (edge_δ_zero α).symm) y
  let f := (fixedTargetPoint (α := α) hX T g hg v y').choose
  let V := f.inverseImage.app (op ⦋0⦌) T
  obtain ⟨tr, iY, _, hy⟩ := genericSelect25 (α := α) hX T ht g hα hg i a mark legs htX d hη v y'
  have hb := whiskerEdge25 (ρ := ρ) (α := α) E B
  rw [show homMk b = _ from hb.symm]
  exact pointTestOfLeg25 (ρ := ρ) (α := α) (p := p) (v := v) f tr (homMk B) c s h
    hρ hα hc hsCart hp hs V iY y hy


end HigherToposTheory.EtaleGroupoidResolution

end
