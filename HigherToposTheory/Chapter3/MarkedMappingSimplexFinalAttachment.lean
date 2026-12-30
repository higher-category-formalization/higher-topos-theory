module

public import HigherToposTheory.Chapter3.MarkedAttachmentVertexCalculation
public import HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import all HigherToposTheory.Chapter3.CocartesianSliceExponentials

/-!
# The actual final attachment of a marked mapping simplex

The unmarked pushout is the one already used for the slice exponential.
The marking on the overlap is induced from the mapping simplex, and a
marked edge outside the old face has a degenerate coordinate in the
final fiber.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

variable {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
  {K : SSet.{u}} (j : K ⟶ Δ[n])

private abbrev lastValue := D.obj (op (Fin.last n))
private abbrev projection := cartesianMappingSimplexProjection D
private abbrev oldPart := (markedCartesianMappingSimplex D).comap (pullback.fst (projection D) j)

set_option backward.isDefEq.respectTransparency false in
private def toOld : flat.obj (lastValue D) ⊗ sharp.obj K ⟶ oldPart D j :=
  ⟨CocartesianSliceExponentials.finalProductRestriction D j, fun {e} he ↦ by
    change (e ≫ CocartesianSliceExponentials.finalProductRestriction D j) ≫
      pullback.fst (projection D) j ∈ (markedCartesianMappingSimplex D).marked
    rw [Category.assoc, CocartesianSliceExponentials.finalProductRestriction_fst, ← Category.assoc]
    exact (markedCartesianMappingSimplexFinalProductMap D).map_mem
      ((flat.obj (lastValue D) ◁ sharp.map j).map_mem he)⟩

/-- The restricted marked mapping simplex, viewed over the original base. -/
def markedMappingSimplexOldPart : MarkedSSetOver (Δ[n] : SSet.{u}) :=
  MarkedSSetOver.mk (oldPart D j) (pullback.fst (projection D) j ≫ projection D)

/-- Inclusion of the old part of the actual marked mapping simplex. -/
def markedMappingSimplexOldPartInclusion :
    markedMappingSimplexOldPart D j ⟶ markedCartesianMappingSimplexOver D :=
  Over.homMk ((markedCartesianMappingSimplex D).comapHom _) rfl

/-- The marked final-value product over the full simplex. -/
@[expose] def markedMappingSimplexFinalProduct : MarkedSSetOver (Δ[n] : SSet.{u}) :=
  (markedAttachmentProduct (flat.obj (D.obj (op (Fin.last n))))).obj
    (MarkedSSetOver.mk (sharp.obj _) (𝟙 (Δ[n] : SSet.{u})))

/-- The canonical product map in the attachment. -/
def markedMappingSimplexFinalProductToSimplex :
    markedMappingSimplexFinalProduct D ⟶ markedCartesianMappingSimplexOver D :=
  Over.homMk (markedCartesianMappingSimplexFinalProductMap D) (by
    apply MarkedSSet.hom_ext
    change cartesianMappingSimplexFinalProductMap D ≫ projection D =
      snd _ _ ≫ 𝟙 (Δ[n] : SSet.{u})
    rw [cartesianMappingSimplexFinalProductMap_projection, Category.comp_id])

/-- The inclusion between the two actual terms of the attachment product. -/
def markedMappingSimplexFinalProductInclusion :
    (markedAttachmentProduct (flat.obj (D.obj (op (Fin.last n))))).obj
      (MarkedSSetOver.mk (sharp.obj K) j) ⟶
      markedMappingSimplexFinalProduct D :=
  (markedAttachmentProduct (flat.obj (lastValue D))).map
    (Over.homMk (sharp.map j) (MarkedSSet.hom_ext (show j ≫ 𝟙 _ = j from Category.comp_id _)))

/-- The overlap maps to the restricted mapping simplex by the final
transition at the last vertex of each simplex. -/
def markedMappingSimplexFinalProductToOldPart :
    (markedAttachmentProduct (flat.obj (D.obj (op (Fin.last n))))).obj
      (MarkedSSetOver.mk (sharp.obj K) j) ⟶
      markedMappingSimplexOldPart D j :=
  Over.homMk (toOld D j) (by
    apply MarkedSSet.hom_ext
    change CocartesianSliceExponentials.finalProductRestriction D j ≫
        pullback.fst (projection D) j ≫ projection D = snd _ _ ≫ j
    rw [pullback.condition, CocartesianSliceExponentials.finalProductRestriction_snd_assoc])

set_option backward.isDefEq.respectTransparency false in
private theorem markedEdge_mem_old_or_finalProduct
    (hface : stdSimplex.face {Fin.last n}ᶜ ≤ Subcomplex.range j)
    (e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D)
    (he : e ∈ (markedCartesianMappingSimplex D).marked) :
    (∃ a ∈ (oldPart D j).marked, a ≫ pullback.fst (projection D) j = e) ∨
      ∃ a ∈ (flat.obj (lastValue D) ⊗ sharp.obj Δ[n]).marked,
        a ≫ cartesianMappingSimplexFinalProductMap D = e := by
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  let e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D := SSet.yonedaEquiv.symm ⟨f, x⟩
  let z := stdSimplex.objEquiv.{u}.symm f
  change e ∈ (markedCartesianMappingSimplex D).marked at he
  have he' : SSet.yonedaEquiv e = ⟨f, x⟩ := Equiv.apply_symm_apply _ _
  have hz : SSet.yonedaEquiv (e ≫ projection D) = z := by
    rw [SSet.yonedaEquiv_comp, he']
    rfl
  by_cases h : z ∈ (Subcomplex.range j).obj (op ⦋1⦌)
  · left
    obtain ⟨w, hw⟩ := h
    let b : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm w
    have eq : e ≫ projection D = b ≫ j := by
      apply SSet.yonedaEquiv.injective
      rw [hz, SSet.yonedaEquiv_comp, show SSet.yonedaEquiv b = w from Equiv.apply_symm_apply _ _]
      exact hw.symm
    let a := pullback.lift e b eq
    have ha : a ≫ pullback.fst (projection D) j = e := pullback.lift_fst _ _ _
    exact ⟨a, show a ≫ pullback.fst (projection D) j ∈ (markedCartesianMappingSimplex D).marked
      from ha.symm ▸ he, ha⟩
  · right
    have hi : mappingSimplexLastVertex f = Fin.last n := by
      have hLast := CocartesianSliceExponentials.lastVertex_eq_last_of_outside_range hface z h
      simpa only [z, Equiv.apply_symm_apply] using hLast
    have hx : x ∈ (D.obj (op (mappingSimplexLastVertex f))).degenerate 1 :=
      (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D f x).1 he
    have lastCoordinate {i : Fin (n + 1)} (hi : i = Fin.last n)
        (x : (D.obj (op i)) _⦋1⦌) (hx : x ∈ (D.obj (op i)).degenerate 1) :
        ∃ y : (lastValue D) _⦋1⦌, y ∈ (lastValue D).degenerate 1 ∧
          (D.map (homOfLE (Fin.le_last i)).op).app _ y = x := by
      subst i
      refine ⟨x, hx, ?_⟩
      rw [show (homOfLE (Fin.le_last (Fin.last n))).op = 𝟙 _ from Subsingleton.elim _ _, D.map_id]
      rfl
    obtain ⟨y, hy, hyx⟩ := lastCoordinate hi x hx
    let a : (Δ[1] : SSet.{u}) ⟶ lastValue D ⊗ Δ[n] := SSet.yonedaEquiv.symm (y, z)
    have ha : SSet.yonedaEquiv a = (y, z) := Equiv.apply_symm_apply _ _
    refine ⟨a, ?_, ?_⟩
    · apply (mem_tensorObj_marked_iff _ _ _).2
      refine ⟨?_, trivial⟩
      have hfst : SSet.yonedaEquiv (a ≫ fst (lastValue D) (Δ[n] : SSet.{u})) = y := by
        rw [SSet.yonedaEquiv_comp, ha]
        rfl
      obtain ⟨v, hv⟩ := (isDegenerateEdge_iff_mem_degenerate _).2 (hfst.symm ▸ hy)
      exact ⟨v, hv.symm⟩
    · change a ≫ cartesianMappingSimplexFinalProductMap D = e
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, ha, cartesianMappingSimplexFinalProductMap_app, he']
      dsimp only [z]
      exact congrArg (Sigma.mk f) hyx

/-- The four literal marked objects in the final-fiber attachment form a
pushout in the marked slice. For the last coface the range hypothesis is
the equality between the coface range and the opposite face. -/
theorem isPushout_markedMappingSimplexFinalAttachment [Mono j]
    (hface : stdSimplex.face {Fin.last n}ᶜ ≤ Subcomplex.range j) :
    IsPushout (markedMappingSimplexFinalProductToOldPart D j)
      (markedMappingSimplexFinalProductInclusion D j) (markedMappingSimplexOldPartInclusion D j)
      (markedMappingSimplexFinalProductToSimplex D) := by
  let a := markedMappingSimplexFinalProductToOldPart D j
  let b := markedMappingSimplexFinalProductInclusion D j
  let c := markedMappingSimplexOldPartInclusion D j
  let d := markedMappingSimplexFinalProductToSimplex D
  have h : IsPushout a.left b.left c.left d.left := by
    apply MarkedSSet.isPushout_of_isPushout_hom
    · exact CocartesianSliceExponentials.isPushout_finalProductRestriction D j hface
    · intro e he
      exact (markedEdge_mem_old_or_finalProduct D j hface e he).imp id Or.inl
  refine ⟨⟨Over.OverMorphism.ext h.w⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s k h₁ h₂ ↦ ?_)⟩⟩
  · let eq : a.left ≫ s.inl.left = b.left ≫ s.inr.left := congrArg Over.Hom.left s.condition
    refine Over.homMk (h.desc s.inl.left s.inr.left eq) (h.hom_ext ?_ ?_)
    · rw [← Category.assoc, h.inl_desc]
      exact (Over.w s.inl).trans (Over.w c).symm
    · rw [← Category.assoc, h.inr_desc]
      exact (Over.w s.inr).trans (Over.w d).symm
  · apply Over.OverMorphism.ext
    exact h.inl_desc _ _ _
  · apply Over.OverMorphism.ext
    exact h.inr_desc _ _ _
  · apply Over.OverMorphism.ext
    exact h.hom_ext ((congrArg Over.Hom.left h₁).trans (h.inl_desc _ _ _).symm)
      ((congrArg Over.Hom.left h₂).trans (h.inr_desc _ _ _).symm)

/-- The original straightening sends the literal attachment square to a
pushout, before choosing any projective model structure. -/
theorem isPushout_straightenedMarkedMappingSimplexFinalAttachment [Mono j]
    (hface : stdSimplex.face {Fin.last n}ᶜ ≤ Subcomplex.range j) :
    IsPushout
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexFinalProductToOldPart D j))
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexFinalProductInclusion D j))
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexOldPartInclusion D j))
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexFinalProductToSimplex D)) :=
  (isPushout_markedMappingSimplexFinalAttachment D j hface).map
    (coherentMarkedStraighteningFunctor (𝟙 _))

/-- Once the two sharp comparison maps are evaluated in the objectwise weak
class, a Cartesian equivalence on the straightened sharp-simplex leg
gives a Cartesian equivalence on the actual final-value attachment leg. -/
theorem absoluteCartesianEquivalences_straightening_finalAttachment
    {m : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (j : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (b : coherentRealization.obj (Δ[n] : SSet.{u}))
    (hEval : ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
      (p : F ⟶ G), MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations _ p →
        absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component p b))
    (hBase : absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map
        (sliceCell (sharp.map j) (𝟙 (Δ[n] : SSet.{u})))) b)) :
    absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexFinalProductInclusion D j)) b) := by
  let A := flat.obj (lastValue D)
  let W := absoluteCartesianEquivalences.{u}
  let X := MarkedSSetOver.mk (sharp.obj Δ[m]) j
  let Y := MarkedSSetOver.mk (sharp.obj Δ[n]) (𝟙 _)
  let f : X ⟶ Y := Over.homMk (sharp.map j) (MarkedSSet.hom_ext (Category.comp_id _))
  have hmap : absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor (𝟙 _)).map f) b) := by
    let d := sliceCell (sharp.map j) (𝟙 (Δ[n] : SSet.{u}))
    let e : X ≅ MarkedSSetOver.mk (sharp.obj Δ[m]) ((sharp.map j).hom ≫ 𝟙 _) :=
      Over.isoMk (Iso.refl _) (by
        apply MarkedSSet.hom_ext
        change 𝟙 _ ≫ (j ≫ 𝟙 _) = j
        simp)
    let L := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))) ⋙
      MarkedSimplicialPresheafDiagram.evaluate b
    have eq : e.hom ≫ d = f := Over.OverMorphism.ext (Category.id_comp _)
    change W (L.map f)
    rw [← eq, CategoryTheory.Functor.map_comp]
    exact W.comp_mem _ _ (isCartesianEquivalence_of_isIso (overPointFunctor.map (L.map e.hom))) hBase
  let l := markedStraighteningAttachmentProductComparison A X b
  let r := markedStraighteningAttachmentProductComparison A Y b
  let g := MarkedSimplicialPresheafDiagram.component
    ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexFinalProductInclusion D j)) b
  have hl : W l := absoluteCartesianEquivalences_markedStraighteningSharpProduct A j b hEval
  have hr : W r := absoluteCartesianEquivalences_markedStraighteningSharpProduct A (𝟙 _) b hEval
  have hs := markedStraighteningAttachmentProductComparison_naturality A f b
  have hProduct := absolute_whiskerLeft (markedStraighteningAttachmentParameter A b) hmap
  change W g
  exact W.of_postcomp g r hr (hs.symm ▸ W.comp_mem _ _ hl hProduct)

end

end HigherToposTheory
