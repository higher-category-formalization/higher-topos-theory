module

public import HigherToposTheory.Chapter5.PresheafCompactObjects

/-!
# Examples and sharpness controls for compact presheaves and Yoneda left adjoints

Concrete instantiations of **HTT Proposition 5.3.4.17** and **HTT Proposition 5.3.4.18**
(`HigherToposTheory.Chapter5.PresheafCompactObjects`):

1. **Positive witness for 5.3.4.17**: in `printedPresheaves Δ[0]`, the representable presheaf at
   the unique vertex of `Δ[0]` is `ℵ₀`-compact, and therefore arises as a retract of a finite
   colimit of representables.
2. **Positive witness for 5.3.4.18**: `Δ[0]` is a small idempotent-complete `ℵ₀`-closed
   quasicategory, so `printedYonedaToKappaCompact Δ[0] Cardinal.isRegular_aleph0` admits a left
   adjoint.
3. **Sharpness negative control for 5.3.4.18**: the empty simplicial set `⊥ ⊆ Δ[0]` is a small
   idempotent-complete quasicategory, but it fails to be `ℵ₀`-closed (the empty diagram has no
   colimit cone in `⊥`). By Proposition 5.3.4.18, `printedYonedaToKappaCompact ⊥ hκ` does not
   possess a left adjoint.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (Idem IsKappaSmall simplicialJoinInl)
open scoped Cardinal Simplicial

universe u

namespace HigherToposTheory.Examples.PresheafCompactObjects

noncomputable section

/-- The point `Δ[0]` is `κ`-closed for every regular cardinal `κ`: every diagram `p : K ⟶ Δ[0]`
extends uniquely to `simplicialRightCone K ⟶ Δ[0]`, which is a colimit because `Δ[0]` is
terminal. -/
theorem isKappaClosed_point {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaClosed (Δ[0] : SSet.{u}) κ := by
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  refine ⟨inferInstance, hκ, fun {K} _ p ↦ ?_⟩
  let q : simplicialRightCone K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have hq : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q = p :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict, trivialKanFibrations_iff]
  intro n
  refine ⟨fun {f g} sq ↦ ⟨⟨{
    l := (simplicialUndercategoryHomEquiv q Δ[n]).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    fac_left := by
      apply (simplicialUndercategoryHomEquiv q (boundary n : SSet.{u})).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := by
      apply (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ q) Δ[n]).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩⟩

/-- The point `Δ[0]` is idempotent complete (every `Idem ⟶ Δ[0]` extends uniquely to `IdemPlus`). -/
theorem isIdempotentComplete_point : IsIdempotentComplete (Δ[0] : SSet.{u}) := fun _ ↦
  ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- **Positive witness for HTT Proposition 5.3.4.18**: for every `u`-small regular cardinal `κ`,
the corestricted Yoneda embedding `L.obj Δ[0] ⟶ P_κ(Δ[0])` admits a left adjoint. -/
theorem exists_leftAdjoint_printedYonedaToKappaCompact_point {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    ∃ L : (presheafKappaCompactObjects (Δ[0] : SSet.{u}) κ : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}),
      IsQuasicategoryLeftAdjoint L (printedYonedaToKappaCompact (Δ[0] : SSet.{u}) hκ) :=
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  (isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact (Δ[0] : SSet.{u})
    isIdempotentComplete_point hκ).1 (isKappaClosed_point hκ)

/-- **Positive witness for HTT Proposition 5.3.4.17**: the representable presheaf at the unique
vertex of `Δ[0]` is `ℵ₀`-compact and therefore is a retract of a finite colimit of representables
in `printedPresheaves Δ[0]`. -/
theorem point_representable_retract_of_finite_colimit :
    ∃ (K : SSet.{u}) (_ : IsKappaSmall K Cardinal.aleph0.{u}) (p : K ⟶ (Δ[0] : SSet.{u}))
      (q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶
        printedPresheaves (Δ[0] : SSet.{u})),
      simplicialRightConeDiagram.app _ ≫ q =
        (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding (Δ[0] : SSet.{u}) ∧
        IsColimitDiagram q ∧
        Nonempty (Retract
          (SSet.HomotopyCategory.mk
            (printedYonedaVertex (A := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
          (SSet.HomotopyCategory.mk (colimitConeApex q))) :=
  (isKappaCompactObject_printedPresheaves_iff (Δ[0] : SSet.{u}) Cardinal.isRegular_aleph0
    (printedYonedaVertex (stdSimplex.obj₀Equiv.symm 0))).1
    (isKappaCompactObject_printedYonedaVertex Cardinal.isRegular_aleph0 _)

/-- The empty simplicial set as the bottom subcomplex of `Δ[0]`. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

private theorem emptySSet_isEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj d) :=
  ⟨fun x ↦ x.property⟩

/-- The empty simplicial set is vacuously a quasicategory. -/
theorem quasicategory_emptySSet : emptySSet.{u}.Quasicategory :=
  ⟨fun _ _ f _ _ ↦ (emptySSet_isEmpty (op ⦋0⦌)).elim
    (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩)⟩

/-- The empty simplicial set is vacuously idempotent complete. -/
theorem isIdempotentComplete_emptySSet : IsIdempotentComplete emptySSet.{u} := fun F ↦
  (emptySSet_isEmpty (op ⦋0⦌)).elim (F.app (op ⦋0⦌) (nerveVertex (SingleObj.star _)))

/-- The empty simplicial set is NOT `κ`-closed for any regular cardinal `κ`: the empty diagram
`emptySSet ⟶ emptySSet` is `κ`-small but admits no cocone in `emptySSet`. -/
theorem not_isKappaClosed_emptySSet {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ¬ IsKappaClosed emptySSet.{u} κ := by
  intro hClosed
  have hEmptyN : IsEmpty emptySSet.{u}.N := ⟨fun x ↦ (emptySSet_isEmpty (op ⦋x.dim⦌)).elim x.simplex⟩
  have hSmall : HasCardinalLT emptySSet.{u}.N κ := by
    rw [HasCardinalLT, Cardinal.mk_eq_zero]
    simpa only [Cardinal.lift_zero] using Cardinal.lift_lt.2 hκ.pos
  obtain ⟨c, _, _⟩ := hClosed.exists_colimitDiagram hSmall (𝟙 emptySSet.{u})
  exact (emptySSet_isEmpty (op ⦋0⦌)).elim
    (c.app (op ⦋0⦌) (simplicialRightConeVertex emptySSet.{u}))

/-- **Sharpness negative control for HTT Proposition 5.3.4.18**: dropping `IsKappaClosed` fails.
The empty quasicategory `emptySSet` is small and idempotent complete, yet for every regular
cardinal `κ`, `printedYonedaToKappaCompact emptySSet hκ` admits NO left adjoint. -/
theorem not_exists_leftAdjoint_printedYonedaToKappaCompact_emptySSet {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    ¬ ∃ L : (presheafKappaCompactObjects emptySSet.{u} κ : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj emptySSet.{u},
      IsQuasicategoryLeftAdjoint L (printedYonedaToKappaCompact emptySSet.{u} hκ) := by
  let : emptySSet.{u}.Quasicategory := quasicategory_emptySSet
  intro hAdj
  exact not_isKappaClosed_emptySSet hκ
    ((isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact emptySSet.{u}
      isIdempotentComplete_emptySSet hκ).2 hAdj)

end

end HigherToposTheory.Examples.PresheafCompactObjects
