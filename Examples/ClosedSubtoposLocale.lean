module

import HigherToposTheory.Chapter2.NCategoryMappingBoundaries
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter7.ClosedSubtoposLocale

/-!
# The locale of a closed subtopos: a moving example

HTT Corollary 7.3.2.9, locale part. `C` is the nerve of the powerset of `Bool`, a finite-limit
fixture whose subterminal classes are identified with the locale `Set Bool` by an explicit order
isomorphism `e`. Closing off `{false}`, the closed complement has locale `{V : {false} ⊆ V}`,
and `closedComplementLocaleOrderIso` sends the two classes `{false}` and `univ` of the closed
complement to the two distinct points of that interval.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.ClosedComplementLocality
open scoped Simplicial

noncomputable section

namespace ClosedSubtoposLocaleExample

private abbrev C := nerve (Set Bool)

private def vertex (s : Set Bool) : C _⦋0⦌ := nerveEquiv.symm s

private theorem subterminal (s : Set Bool) : IsTruncatedObject (-1) (vertex s) := by
  intro Z
  let := rightMappingSpace_kanComplex Z (vertex s)
  apply (isHomotopyTruncated_iff_exists_simplex_extension (-1)).2
  intro m hm
  exact (isNCategory_zero_nerve (Set Bool)).rightMappingSpace_boundary_surjective _ _ m (by omega)

private theorem finiteLimits : AdmitsFiniteColimits C.op := by
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro K _ p
  let s := sInf (Set.range (posetNerveEval p))
  let a : (Δ[0] : SSet) ⟶ C := SSet.const (vertex s)
  let legs : { legs : ((Δ[0] : SSet) ⟶ C) × (K ⟶ C) //
      ∀ x y, posetNerveEval legs.1 x ≤ posetNerveEval legs.2 y } :=
    ⟨(a, p), fun _ y ↦ show s ≤ posetNerveEval p y from sInf_le ⟨y, rfl⟩⟩
  let q := (nervePosetJoinHomEquiv Δ[0] K (Set Bool)).symm legs
  have hbase : simplicialJoinInr Δ[0] K ≫ q = p := nervePosetJoinHomEquiv_symm_inr legs
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hbase⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  rw [hc, isLimitDiagram_nerve_iff, hbase]
  have ha : leftConeApex q = s := by
    change posetNerveEval (simplicialJoinInl Δ[0] K ≫ q) (stdSimplex.obj₀Equiv.symm 0) = s
    rw [nervePosetJoinHomEquiv_symm_inl legs]
    exact nerveEquiv.apply_symm_apply s
  rw [ha]
  exact isGLB_sInf _

private def supported (s : Set Bool) : SubterminalVertices C := ⟨vertex s, subterminal s⟩

private def cut : SubterminalVertices C := supported {false}

private theorem arrows_iff (s t : Set Bool) :
    Nonempty (HomotopyCategory.mk (vertex s) ⟶ HomotopyCategory.mk (vertex t)) ↔ s ⊆ t := by
  rw [nonempty_homotopyHom_iff_nonempty_edge]
  constructor
  · rintro ⟨e⟩
    have h := leOfHom (nerve.homEquiv e)
    simpa only [vertex, Equiv.apply_symm_apply] using h
  · intro h
    exact ⟨nerve.edgeMk (homOfLE h)⟩

private def above (s : Set Bool) (hs : {false} ⊆ s) :
    SubterminalVertices (closedComplement cut.val : SSet) :=
  let localVertex : (closedComplement cut.val : SSet) _⦋0⦌ :=
    ⟨vertex s, (mem_closedComplement_iff _ _).2
      ((isTrivialOn_iff_of_subterminal (subterminal s)).2 ((arrows_iff {false} s).2 hs))⟩
  ⟨localVertex, (isSubterminal_closedComplement_iff _ finiteLimits localVertex).2 (subterminal s)⟩

private def low := above {false} (by intro x hx; exact hx)
private def high := above Set.univ (Set.subset_univ _)

/-- The locale `Set Bool` embeds in `Sub(1_C)`. -/
private def toClasses : Set Bool ↪o SubterminalClasses C :=
  OrderEmbedding.ofMapLEIff (fun s ↦ subterminalClass (supported s)) fun s t ↦
    (subterminalClass_le_iff _ _).trans (arrows_iff s t)

private theorem toClasses_surjective : Function.Surjective toClasses := by
  intro W
  obtain ⟨V, rfl⟩ := subterminalClass_surjective C W
  refine ⟨nerveEquiv V.val, ?_⟩
  change subterminalClass (supported _) = subterminalClass V
  congr 1
  exact Subtype.ext (nerveEquiv.symm_apply_apply V.val)

/-- The identification of the locale of `C` with `Set Bool`. -/
private def e : SubterminalClasses C ≃o Set Bool :=
  (OrderIso.ofSurjective toClasses toClasses_surjective).symm

private theorem e_supported (s : Set Bool) : e (subterminalClass (supported s)) = s :=
  (OrderIso.ofSurjective toClasses toClasses_surjective).symm_apply_apply s

/-- The locale of the closed complement of `{false}` is `{V : {false} ⊆ V}`; the classes of
`{false}` and `univ` in the closed complement go to the two distinct points `{false}` and
`univ` of that interval. -/
example :
    ((closedComplementLocaleOrderIso finiteLimits e cut (subterminalClass low)).val : Set Bool) =
      {false} ∧
    ((closedComplementLocaleOrderIso finiteLimits e cut (subterminalClass high)).val : Set Bool) =
      Set.univ ∧
    closedComplementLocaleOrderIso finiteLimits e cut (subterminalClass low) <
      closedComplementLocaleOrderIso finiteLimits e cut (subterminalClass high) := by
  have hlow : ((closedComplementLocaleOrderIso finiteLimits e cut (subterminalClass low)).val :
      Set Bool) = {false} := by
    rw [closedComplementLocaleOrderIso_apply]
    exact e_supported {false}
  have hhigh : ((closedComplementLocaleOrderIso finiteLimits e cut (subterminalClass high)).val :
      Set Bool) = Set.univ := by
    rw [closedComplementLocaleOrderIso_apply]
    exact e_supported Set.univ
  refine ⟨hlow, hhigh, ?_⟩
  rw [← Subtype.coe_lt_coe, hlow, hhigh]
  exact Set.ssubset_univ_iff.2 fun h ↦ by
    simpa using (Set.ext_iff.1 h true).2 trivial

/-- An element of the locale which is not above `{false}` is excluded: `{true}` is not in the
locale of the closed complement. -/
example : ({true} : Set Bool) ∉ Set.Ici (e (subterminalClass cut)) := by
  rw [show e (subterminalClass cut) = {false} from e_supported {false}]
  intro h
  simpa using h (show false ∈ ({false} : Set Bool) from rfl)

end ClosedSubtoposLocaleExample
