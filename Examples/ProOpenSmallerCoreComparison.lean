module

import HigherToposTheory.Chapter7.ProOpenChosenApexBaseChange
import all Examples.ProOpenCollapseUnit
import all Examples.ProOpenInverseImage
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-! The actual neighbourhood trace on the prime core of the lifted `Spec ℤ`. -/

open CategoryTheory MonoidalCategory Opposite Set SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.ProOpenSheafRestriction.SmallerCoreExamples

open CollapseUnitExamples InverseImageExamples
open LeanFormalizations.Quasicategories (IsFinal)

noncomputable section

private abbrev outer := liftedSpecZFilter 2
private abbrev genericOpen := outer.trace (primeOpen 2)

private def inner : CompactOpenFilter outer.core where
  carrier := {V | IsOpen V ∧ IsCompact V ∧ (genericOpen.1 : Set outer.core) ⊆ V}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2.1
  nonempty := ⟨_, genericOpen.1.isOpen, genericOpen.2, subset_rfl⟩
  inter_mem U hU V hV :=
    ⟨hU.1.inter hV.1, QuasiSeparatedSpace.inter_isCompact U V hU.1 hU.2.1 hV.1 hV.2.1,
      subset_inter hU.2.2 hV.2.2⟩
  mem_of_subset _ hU _ hVo hVc hUV := ⟨hVo, hVc, hU.2.2.trans hUV⟩

private theorem inner_core : inner.core = (genericOpen.1 : Set outer.core) :=
  subset_antisymm (inner.core_subset ⟨genericOpen.1.isOpen, genericOpen.2, subset_rfl⟩)
    fun _ hx ↦ inner.mem_core.2 fun _ hV ↦ hV.2.2 hx

private theorem whole_le_trace (V : CompactOpen outer.core)
    (hV : genericOpen ≤ V) : (⊤ : CompactOpen inner.core) ≤ inner.trace V := by
  intro x _
  have hx := (congrArg (fun S : Set outer.core ↦ x.val ∈ S) inner_core).mp x.property
  exact hV hx

/-- The smaller core is nonempty and proper. Its two original ambient stages have different
images in the intermediate neighbourhood index, and that actual map is cofinal. -/
example :
    inner.core.Nonempty ∧ inner.core ≠ univ ∧
      ∃ U V : outer.ambientNbhds inner ⊤,
        U.1 = primeOpen 2 ∧ V.1 = primeOpen 3 ∧
        outer.traceNbhds inner ⊤ U ≠ outer.traceNbhds inner ⊤ V ∧
        IsCofinal (nerveMap (outer.traceNbhds inner ⊤).monotone.functor.op) := by
  have h₂ := trace_primeOpen_ne_top 2
  have h₃ := trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide)
  have htop : outer.trace (primeOpen 3) = ⊤ := Subtype.ext h₃
  refine ⟨?_, ?_,
    ⟨primeOpen 2, whole_le_trace _ le_rfl⟩,
    ⟨primeOpen 3, whole_le_trace _ (htop.symm ▸ le_top)⟩, rfl, rfl, ?_,
    outer.isCofinal_traceNbhds inner ⊤⟩
  · rw [inner_core]
    exact trace_primeOpen_has_generic 2
  · intro h
    exact h₂ (SetLike.coe_injective (inner_core.symm.trans h))
  · intro h
    exact h₂ ((congrArg (fun x : outer.coreNbhds inner ⊤ ↦ x.1.1) h).trans h₃)

private theorem nestedPrimeTwo_final :
    IsFinal spaces.{0}
      (sheafValue ((sheafPullback (outer.nestedInclusion inner)).app (op ⦋0⦌) (primeSheaf 2)) ⊤) := by
  have hW : (primeOpen 2).1.comap (outer.nestedInclusion inner) = ⊤ :=
    top_unique (whole_le_trace genericOpen le_rfl)
  obtain ⟨i⟩ := ClosedSubtoposPullback.nonempty_iso_sheafPullback_openSubterminal
    (outer.nestedInclusion inner) (primeOpen 2).1
  rw [hW] at i
  have hi := (mapHomotopyCategory (sheafEvaluation spaces.{0} (⊤ : Opens inner.core))).mapIso i.symm
  have heq (A : (sheavesOfSpace inner.core spaces.{0} : SSet.{1}) _⦋0⦌) :
      (mapHomotopyCategory (sheafEvaluation spaces.{0} (⊤ : Opens inner.core))).obj
        (HomotopyCategory.mk A) = HomotopyCategory.mk (sheafValue A ⊤) := by
    rw [mapHomotopyCategory_obj_mk, sheafEvaluation_app_vertex, sheafValue, sheafDiagram]
  exact isFinal_of_nonempty_iso (isFinal_sheafValue_openSubterminal (X := inner.core) le_rfl)
    ⟨eqToIso (heq _).symm ≪≫ hi ≪≫ eqToIso (heq _)⟩

/-- For the (D(2)) subterminal, the two original stages have different section behaviour.
The coherent comparison still has the actual direct chosen value at the smaller core. -/
example (η : AdjunctionUnitTransformation (sheafPullback outer.inclusion)
    (sheafDirectImage outer.inclusion spaces.{0})) :
    let J := nerve (outer.ambientNbhds inner ⊤)ᵒᵖ
    let J' := nerve (outer.coreNbhds inner ⊤)ᵒᵖ
    let t := simplicialRightConeFunctor.map (outer.neighborhoodTrace inner ⊤)
    ∃ (q : simplicialRightCone J ⟶ spaces.{0}) (r : simplicialRightCone J' ⟶ spaces.{0})
      (H : SSet.Homotopy q (t ≫ r)),
      (simplicialRightConeDiagram.app J ▷ (Δ[1] : SSet.{1})) ≫ H.h =
        (outer.ambientNeighborhoodUnit inner η (primeSheaf 2) ⊤).h ∧
      IsFinal spaces.{0} (colimitConeApex q) ∧
      Nonempty ((sheafSections (primeSheaf 2) (primeOpen 2).1) _⦋0⦌) ∧
      ¬ Nonempty ((sheafSections (primeSheaf 2) (primeOpen 3).1) _⦋0⦌) := by
  obtain ⟨q, r, H, hH, -, -, hq, -⟩ := outer.exists_nestedCoconePrism inner η (primeSheaf 2) ⊤
  refine ⟨q, r, H, hH, hq.symm ▸ nestedPrimeTwo_final,
    nonempty_sheafSections_openSubterminal_iff.2 le_rfl, ?_⟩
  intro hs
  have hle := nonempty_sheafSections_openSubterminal_iff.1 hs
  have h₃ : outer.trace (primeOpen 3) = ⊤ :=
    Subtype.ext (trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide))
  have hTop := top_unique (h₃ ▸ outer.trace.monotone hle)
  exact trace_primeOpen_ne_top 2 (congrArg Subtype.val hTop)

/-- The original nested collage compares colimits of the lifted Spec ℤ subterminal,
with distinct ambient stages at D(2) and D(3) and a constant apex. -/
example :
    let J := nerve (outer.ambientNbhds inner ⊤)ᵒᵖ
    let J' := nerve (outer.coreNbhds inner ⊤)ᵒᵖ
    let t := simplicialRightConeFunctor.map (outer.neighborhoodTrace inner ⊤)
    ∃ (U V : outer.ambientNbhds inner ⊤)
      (q : simplicialRightCone J ⟶ spaces.{0}) (r : simplicialRightCone J' ⟶ spaces.{0})
      (H : SSet.Homotopy q (t ≫ r)),
      (outer.traceNbhds inner ⊤ U).1 ≠ (outer.traceNbhds inner ⊤ V).1 ∧
      IsColimitDiagram q ∧ IsColimitDiagram r ∧
      (SliceClassification.homEdge H (simplicialRightConeVertex J)).edge =
        (SSet.Edge.id (q.app (op ⦋0⦌) (simplicialRightConeVertex J))).edge := by
  let F₀ := compactOpensInclusion SpecZ ≫ sheafDiagram (primeSheaf 2)
  have h₃ : outer.trace (primeOpen 3) = ⊤ :=
    Subtype.ext (trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide))
  let U : outer.ambientNbhds inner ⊤ := ⟨primeOpen 2, whole_le_trace _ le_rfl⟩
  let V : outer.ambientNbhds inner ⊤ := ⟨primeOpen 3, whole_le_trace _ (h₃.symm ▸ le_top)⟩
  obtain ⟨q, r, hq, hr, -, -, H, -, ha⟩ := outer.exists_nestedCollageCoconeComparison inner ⊤ F₀
  refine ⟨U, V, q, r, H, ?_, hq, hr, ha⟩
  intro h
  exact trace_primeOpen_ne_top 2 (congrArg Subtype.val (h.trans h₃))

/-- On the D(2) subterminal the specified outer unit induces a colimit equivalence, and
the ambient D(3) stage still has no sections. -/
example (η : AdjunctionUnitTransformation (sheafPullback outer.inclusion)
    (sheafDirectImage outer.inclusion spaces.{0})) (hη : η.IsUnit) :
    let J := nerve (outer.ambientNbhds inner ⊤)ᵒᵖ
    let J' := nerve (outer.coreNbhds inner ⊤)ᵒᵖ
    let t := simplicialRightConeFunctor.map (outer.neighborhoodTrace inner ⊤)
    ∃ (q : simplicialRightCone J ⟶ spaces.{0}) (r : simplicialRightCone J' ⟶ spaces.{0})
      (H : SSet.Homotopy q (t ≫ r)),
      IsIso (HomotopyCategory.homMk (SliceClassification.homEdge H (simplicialRightConeVertex J))) ∧
      ¬ Nonempty ((sheafSections (primeSheaf 2) (primeOpen 3).1) _⦋0⦌) := by
  obtain ⟨q, r, H, -, -, -, -, -, -, h⟩ :=
    outer.exists_nestedPrismEquivalence inner (primeSheaf 2) ⊤ η hη
  refine ⟨q, r, H, h, ?_⟩
  intro hs
  have hle := nonempty_sheafSections_openSubterminal_iff.1 hs
  have h₃ : outer.trace (primeOpen 3) = ⊤ :=
    Subtype.ext (trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide))
  have hTop := top_unique (h₃ ▸ outer.trace.monotone hle)
  exact trace_primeOpen_ne_top 2 (congrArg Subtype.val hTop)

/-- For the D(2) subterminal the prism at the two chosen values has apex inverse to the
comparison of the specified units. The original D(3) neighborhood still has no sections. -/
example (η : AdjunctionUnitTransformation (sheafPullback outer.inclusion)
    (sheafDirectImage outer.inclusion spaces.{0})) (hη : η.IsUnit)
    (ζ : AdjunctionUnitTransformation (sheafPullback inner.inclusion)
      (sheafDirectImage inner.inclusion spaces.{0})) (hζ : ζ.IsUnit)
    (ε : AdjunctionUnitTransformation (sheafPullback (outer.nestedInclusion inner))
      (sheafDirectImage (outer.nestedInclusion inner) spaces.{0})) (hε : ε.IsUnit) :
    let F := primeSheaf 2
    let J := nerve (outer.ambientNbhds inner ⊤)ᵒᵖ
    let J' := nerve (outer.coreNbhds inner ⊤)ᵒᵖ
    let c := simplicialRightConeFunctor.map (outer.neighborhoodTrace inner ⊤)
    let M := sheafPullback (outer.nestedInclusion inner)
    let L := sheafPullback outer.inclusion ≫ sheafPullback inner.inclusion
    ∃ (α : SSet.Homotopy L M) (q : simplicialRightCone J ⟶ spaces.{0})
      (r : simplicialRightCone J' ⟶ spaces.{0}),
      let v := simplicialRightConeVertex J
      ∃ (hq : q.app (op ⦋0⦌) v = sheafValue (M.app (op ⦋0⦌) F) ⊤)
        (hr : (c ≫ r).app (op ⦋0⦌) v = sheafValue (L.app (op ⦋0⦌) F) ⊤)
        (H : SSet.Homotopy q (c ≫ r)),
        IsColimitDiagram q ∧ IsColimitDiagram (c ≫ r) ∧
        (simplicialRightConeDiagram.app J ▷ (Δ[1] : SSet.{1})) ≫ H.h =
          (outer.ambientNeighborhoodUnit inner η F ⊤).h ∧
        HomotopyCategory.homMk ((SliceClassification.homEdge H v).ofEq hq hr) ≫
          HomotopyCategory.homMk (sheafValueMap (SliceClassification.homEdge α F) ⊤) = 𝟙 _ ∧
        ¬ Nonempty ((sheafSections F (primeOpen 3).1) _⦋0⦌) := by
  obtain ⟨θ, α, -, -, -, -, -, hApex⟩ :=
    outer.exists_nestedPullbackComparison_chosenApex inner hη hζ hε
  obtain ⟨q, r, H, hq, hr, hqColim, hrColim, hH, h⟩ := hApex (primeSheaf 2) ⊤
  refine ⟨α, q, r, hq, hr, H, hqColim, hrColim, hH, h, ?_⟩
  intro hs
  have hle := nonempty_sheafSections_openSubterminal_iff.1 hs
  have h₃ : outer.trace (primeOpen 3) = ⊤ :=
    Subtype.ext (trace_primeOpen_eq_top 2 3 Nat.prime_three (by decide))
  have hTop := top_unique (h₃ ▸ outer.trace.monotone hle)
  exact trace_primeOpen_ne_top 2 (congrArg Subtype.val hTop)

end

end HigherToposTheory.ProOpenSheafRestriction.SmallerCoreExamples
