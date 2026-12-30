module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCoherentKanDiagonals
public import HigherToposTheory.Chapter6.PullbackStableSaturationRepresentedComponents

/-!
# Locality of the terminal attachment stage

The actual extension triangles at the terminal vertex supply the native
component surjectivity for every compact generator. The comparison with
represented components lets the iterated codiagonal criterion apply at
that same vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PullbackStableSaturation

open ContinuousOrdinalDiagrams DiagonalTransport

/-- The terminal vertex of the actual regular attachment tower is local for
the original compact family. The compactness premise refers to the apex
of each supplied self-pushout. -/
theorem isLocal_terminalAttachmentStage
    {C : SSet.{max u w}} [C.Quasicategory] {I : Type (max u w)}
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {S : Set ((Δ[1] : SSet.{max u w}) ⟶ C)}
    (s : I → ((Δ[1] : SSet.{max u w}) ⟶ C)) (x : C _⦋0⦌)
    (hs : ∀ i, CompactGenerators.{max u w,w,w} κ S (s i))
    (hRep : ∀ f, CompactGenerators.{max u w,w,w} κ S f →
      ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (s i)) ≅ HomotopyCategory.mk (arrowVertex f)))
    (hColim : ∀ p : (Λ[2, 0] : SSet.{max u w}) ⟶ C, ∃ c, IsInfinityColimit p c)
    (hCompact : ∀ (f : (Δ[1] : SSet.{max u w}) ⟶ C)
      (F : (Δ[1] : SSet.{max u w}) ⟶ (ihom Δ[1]).obj C),
      HasCompactEndpoints.{max u w,w,w} κ f → IsColimitDiagram (arrowCoherentPushoutSquare F) →
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f → F ≫ arrowEndpoint C 0 = f →
      IsKappaCompactObject.{max u w,w,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1)) :
    letI := regularAttachmentBot.{u,w} κ
    letI : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∀ (D : LocalAttachmentTower.{max u w,w} (J := RegularAttachmentStages.{u,w} κ) s x),
      IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{u,w} κ)).hom ≫ D.diagram) →
      LocalEquivalences.IsLocal {f | CompactGenerators.{max u w,w,w} κ S f}
        (SSet.yonedaEquiv (stagePoint (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D.diagram)) := by
  let := regularAttachmentBot.{u,w} κ
  let : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  intro D hD
  apply isLocal_compactGenerators_of_surjective_components _ hColim hCompact
  intro f hf
  exact surjective_representedEdge_components_of_nativePrecomposition _ f
    (exists_terminal_nativePrecomposition_surjective_components hκ s x hs hRep D hD f hf)

end HigherToposTheory.PullbackStableSaturation
