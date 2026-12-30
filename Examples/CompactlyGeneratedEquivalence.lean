module

public import Examples.FiniteColimitsNotIdempotentComplete
public import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence
public import HigherToposTheory.Chapter5.IndIdempotentCompletion
public import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.ZeroToposClassification
import LeanFormalizations.Quasicategories.CardinalSmallness

/-!
# Examples and negative controls for HTT Proposition 5.5.7.8

We test both clauses of HTT Proposition 5.5.7.8
(`HigherToposTheory.CompactlyGeneratedEquivalence.proposition_5_5_7_8`) and its `κ > ω`
specialization (`mem_essImage_compactObjectsFunctor_iff_of_aleph0_lt`, HTT Remark 5.5.7.9) on
concrete Book objects:

1. **Moving positive witness (`BoolX = nerve (ULift (Set (Fin 2)))` and `lowerMap ≠ 𝟙 BoolX`):**
   - `BoolX` is `ω`-compactly generated (`isCompactlyGenerated_boolX`), and `lowerMap : BoolX ⟶ BoolX`
     (`S ↦ S ∩ {0}`) is a non-identity morphism in `Pr^L_ω` (following the Boolean-lattice Galois
     connection of `Examples/CompactlyGeneratedCategories.lean`).
   - Clause (1): `isFullyFaithful_compactObjectsFunctor` and
     `categoricalEquivalences_restrictToCompact` apply at `(BoolX, BoolX)`, and `restrictToCompact`
     sends the vertex representing `lowerMap` to a non-identity morphism `BoolX^ω ⟶ BoolX^ω`
     (`restrictToCompact_lowerMap_ne_id`).
   - Clause (2): `BoolX` viewed as an object of `\widehat{Cat}_∞^{Rex(ω)}` (and of
     `\widehat{Cat}_∞^{Rex(ℵ₁)}`) is essentially small and idempotent complete, hence belongs to
     the essential image of `θ = compactObjectsFunctor` (`mem_essImage_catRexKappaBoolX`,
     `mem_essImage_catRexKappaBoolX_aleph1`).

2. **Negative control dropping idempotent completeness at `κ = ω` (`EvenSpacesLift`):**
   - Lifting `FiniteColimitsNotIdempotentCompleteExample.EvenSpaces.{0}` (spaces whose total mod 2
     cohomology has finite even dimension) along `SSet.uliftFunctor.{2, 1}` yields an essentially
     `1`-small object of `\widehat{Cat}_∞^{Rex(ω)}` at `u = 1` which is not idempotent complete.
   - By `mem_essImage_compactObjectsFunctor_iff` and
     `exists_categoricalEquivalence_kappaCompactObjects_iff`, `EvenSpacesLift` does **not** lie
     in the essential image of `θ` at `κ = ω` (`not_mem_essImage_evenSpacesLift`), showing that
     idempotent completeness cannot be omitted when `κ = ω` (contrasting with `κ > ω`, where
     `mem_essImage_compactObjectsFunctor_iff_of_aleph0_lt` removes it).

3. **Negative control dropping essential smallness (`nerve (Type u)`):**
   - For every universe `u` and every regular cardinal `κ : Cardinal.{u}`, `nerve (Type u)` is
     presentable, hence admits all `κ`-small colimits and is idempotent complete, giving an object
     of `\widehat{Cat}_∞^{Rex(κ)}`.
   - Since `nerve (Type u)` is not essentially `u`-small
     (`not_isEssentiallySmallQuasicategory_nerve_type`), `mem_essImage_compactObjectsFunctor_iff`
     and `mem_essImage_compactObjectsFunctor_iff_of_aleph0_lt` show it does **not** belong to the
     essential image of `θ` for any regular `κ` (`not_mem_essImage_nerveType`, including `κ > ω`).
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CompactlyGeneratedEquivalence
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open FiniteColimitsNotIdempotentCompleteExample
open LeanFormalizations.Quasicategories
open scoped Simplicial Cardinal

universe u

namespace HigherToposTheory.Examples.CompactlyGeneratedEquivalence

noncomputable section

/-! ### 1. Moving positive witness: `BoolX = nerve (ULift (Set (Fin 2)))` and `lowerMap ≠ 𝟙 BoolX` -/

/-- The four-element Boolean lattice lifted to `Type 1`. -/
abbrev BoolLattice : Type 1 := ULift.{1, 0} (Set (Fin 2))

/-- Its nerve, a quasicategory in `SSet.{1}`. -/
abbrev BoolX : SSet.{1} := nerve BoolLattice

/-- `BoolX` as a vertex of `Cat_∞`. -/
abbrev BoolXQ : SmallQuasicategory.{1} := ⟨BoolX, inferInstance⟩

/-- Intersection with `{0}` on `BoolLattice`. -/
def lower (S : BoolLattice) : BoolLattice := ⟨S.down ∩ {0}⟩

/-- Union with `{1}` on `BoolLattice`. -/
def upper (T : BoolLattice) : BoolLattice := ⟨T.down ∪ {1}⟩

private theorem gc_lower_upper : GaloisConnection lower upper := by
  intro S T
  change S.down ∩ {0} ⊆ T.down ↔ S.down ⊆ T.down ∪ {1}
  constructor
  · intro h x hx
    by_cases h0 : x = 0
    · exact Or.inl (h ⟨hx, h0⟩)
    · exact Or.inr (show x = 1 by omega)
  · rintro h x ⟨hx, rfl⟩
    rcases h hx with h' | h'
    · exact h'
    · exact absurd h' (by decide)

/-- The non-identity endomorphism `BoolX ⟶ BoolX` induced by `S ↦ S ∩ {0}`. -/
def lowerMap : BoolX ⟶ BoolX := nerveMap gc_lower_upper.monotone_l.functor

private theorem hasCardinalLT_boolLattice : HasCardinalLT BoolLattice Cardinal.aleph0.{0} := by
  have hFin : HasCardinalLT (Set (Fin 2)) Cardinal.aleph0.{0} := by
    rw [HasCardinalLT]
    exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite (Set (Fin 2)))
  exact hFin.of_injective ULift.down ULift.down_injective

private theorem isKappaAccessible_boolX :
    IsKappaAccessibleQuasicategory.{1, 0, 0} BoolX Cardinal.aleph0 :=
  isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0
    (show HasCardinalLT (Set (Fin 2)) Cardinal.aleph0.{0} by
      rw [HasCardinalLT]
      exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite (Set (Fin 2))))
    (categoricalEquivalences.of_isIso (𝟙 BoolX))

private theorem admitsSmallColimits_boolX : AdmitsSmallColimits.{0, 1} BoolX := by
  have hCol : HasSmallColimits BoolX := (hasSmallColimits_nerve_iff (U := BoolLattice)).2 fun s ↦
    ⟨ULift.up (sSup (ULift.down '' s)),
      fun t ht ↦ (le_sSup ⟨t, ht, rfl⟩ : t.down ≤ sSup (ULift.down '' s)),
      fun t ht ↦ (sSup_le fun _ ⟨r, hr, hrt⟩ ↦ hrt ▸ ht hr : sSup (ULift.down '' s) ≤ t.down)⟩
  intro K _ d
  exact hCol K d

/-- `BoolX` is `ω`-compactly generated. -/
theorem isCompactlyGenerated_boolX : IsCompactlyGeneratedQuasicategory.{0, 1} BoolX :=
  ⟨⟨⟨locallySmall_of_isKappaAccessible isKappaAccessible_boolX, _, isKappaAccessible_boolX⟩,
    admitsSmallColimits_boolX⟩, isKappaAccessible_boolX⟩

private theorem isCompact_boolX (x : BoolX _⦋0⦌) :
    IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 x :=
  isKappaCompactObject_of_smallPoset hasCardinalLT_boolLattice
    (hasKappaFilteredColimits_nerve Cardinal.isRegular_aleph0 hasCardinalLT_boolLattice)
    (categoricalEquivalences.of_isIso (𝟙 BoolX)) x

private theorem preservesSmallColimits_lowerMap : PreservesSmallColimits.{0} lowerMap := by
  intro K _ q hq
  let q' : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ BoolX := q
  have hq' : IsColimitDiagram q' := hq
  change IsColimitDiagram (q' ≫ lowerMap)
  rw [isColimitDiagram_nerve_iff] at hq' ⊢
  have h := gc_lower_upper.isLUB_l_image hq'
  rw [← Set.range_comp] at h
  exact h

/-- `BoolX` admits `κ`-small colimits for every regular cardinal `κ : Cardinal.{0}`. -/
theorem hasKappaSmallColimits_boolX {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    HasKappaSmallColimits BoolX κ :=
  ((isKappaClosed_iff_shared BoolX κ).1
    ⟨inferInstance, hκ, fun {K} hK d ↦ by
      have : FunctorToTypes.Small.{0} K := small_of_isKappaSmall hκ hK
      obtain ⟨q, hq, hcol⟩ := admitsSmallColimits_boolX d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩).2.2

/-- `BoolX` as an object of `\widehat{Cat}_∞^{Rex(κ)}` for any regular `κ : Cardinal.{0}`. -/
def catRexKappaBoolX {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    (catRexKappa.{0, 1} κ : SSet.{2}).HomotopyCategory :=
  HomotopyCategory.mk
    ⟨catInfinity.vertexEquiv.symm BoolXQ,
      (mem_catInfinitySubcategory_zero_iff
        (fun C _ ↦ preservesKappaSmallColimits_id C.1 κ) _).2 (by
          rw [Equiv.apply_symm_apply]
          exact hasKappaSmallColimits_boolX hκ)⟩

/-- `BoolX` is essentially `0`-small. -/
theorem isEssentiallySmallQuasicategory_boolX : IsEssentiallySmallQuasicategory.{0} BoolX :=
  ⟨BoolX, fun ⟨n⟩ ↦ small_of_injective
      (f := fun (c : ComposableArrows BoolLattice n.len) (i : Fin (n.len + 1)) ↦ (c.obj i).down)
      (fun _ _ h ↦
        CategoryTheory.Functor.ext (fun i ↦ ULift.ext (congrFun h i))
          (fun _ _ _ ↦ Subsingleton.elim _ _)),
    inferInstance, 𝟙 BoolX, categoricalEquivalences.id_mem _⟩

/-- `BoolX` is idempotent complete (every `ω`-compactly generated quasicategory has small
`ω`-filtered colimits, hence is idempotent complete). -/
theorem isIdempotentComplete_boolX : IsIdempotentComplete BoolX :=
  isIdempotentComplete_of_hasSmallKappaFilteredColimits isCompactlyGenerated_boolX.2.1

/-- **HTT Proposition 5.5.7.8 (clause 1, moving witness):**
Restriction to compact objects `prLKappaFunSubcomplex BoolX BoolX ω ⟶ kappaRexFunSubcomplex BoolX^ω BoolX^ω ω`
is a categorical equivalence. -/
theorem restrictToCompact_boolX_categoricalEquivalence :
    categoricalEquivalences
      (restrictToCompact Cardinal.aleph0.{0} isCompactlyGenerated_boolX isCompactlyGenerated_boolX) :=
  categoricalEquivalences_restrictToCompact isCompactlyGenerated_boolX isCompactlyGenerated_boolX

/-- The vertex of `prLKappaFunSubcomplex BoolX BoolX ω` representing the non-identity morphism
`lowerMap : BoolX ⟶ BoolX`. -/
def lowerMapPrLVertex : (prLKappaFunSubcomplex BoolX BoolX Cardinal.aleph0.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨(BoolX.functionSpaceVertexEquiv BoolX) lowerMap,
    (mem_fullSubcategory_obj_zero _ _).2 (by
      change PreservesSmallColimits.{0}
          ((BoolX.functionSpaceVertexEquiv BoolX).symm ((BoolX.functionSpaceVertexEquiv BoolX) lowerMap)) ∧
        ∀ x, IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} x →
          IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0}
            (((BoolX.functionSpaceVertexEquiv BoolX).symm ((BoolX.functionSpaceVertexEquiv BoolX) lowerMap)).app (op ⦋0⦌) x)
      rw [Equiv.symm_apply_apply]
      exact ⟨preservesSmallColimits_lowerMap, fun x _ ↦ isCompact_boolX _⟩)⟩

/-- `restrictToCompact` sends `lowerMap` to a non-identity endomorphism of `BoolX^ω`. -/
theorem restrictToCompact_lowerMap_ne_id :
    let : (kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}).Quasicategory :=
      quasicategory_kappaCompactObjects.{0, 1}
    ((kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}).functionSpaceVertexEquiv
      (kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1})).symm
      (((restrictToCompact Cardinal.aleph0.{0} isCompactlyGenerated_boolX isCompactlyGenerated_boolX).app
        (op ⦋0⦌) lowerMapPrLVertex).val) ≠
      𝟙 (kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}) := by
  intro _ hEq
  let iX := (kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0}).ι
  let g := ((kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}).functionSpaceVertexEquiv
    (kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1})).symm
    (((restrictToCompact Cardinal.aleph0.{0} isCompactlyGenerated_boolX isCompactlyGenerated_boolX).app
      (op ⦋0⦌) lowerMapPrLVertex).val)
  have hPost : g ≫ iX = iX ≫ lowerMap := by
    apply ((kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}).functionSpaceVertexEquiv BoolX).injective
    have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) lowerMapPrLVertex)
      (restrictToCompact_ι_post Cardinal.aleph0.{0} isCompactlyGenerated_boolX isCompactlyGenerated_boolX)
    have hL : (((ihom (kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1})).map iX).app
        (op ⦋0⦌))
        (((restrictToCompact Cardinal.aleph0.{0} isCompactlyGenerated_boolX isCompactlyGenerated_boolX).app
          (op ⦋0⦌) lowerMapPrLVertex).val) =
        ((kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}).functionSpaceVertexEquiv BoolX) (g ≫ iX) := by
      have hg : (((restrictToCompact Cardinal.aleph0.{0} isCompactlyGenerated_boolX isCompactlyGenerated_boolX).app
          (op ⦋0⦌) lowerMapPrLVertex).val) =
          ((kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}).functionSpaceVertexEquiv _) g :=
        (Equiv.apply_symm_apply _ _).symm
      rw [hg]
      exact functionSpaceVertexEquiv_post g iX
    have hR : ((MonoidalClosed.pre iX).app BoolX).app (op ⦋0⦌) ((BoolX.functionSpaceVertexEquiv BoolX) lowerMap) =
        ((kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}).functionSpaceVertexEquiv BoolX)
          (iX ≫ lowerMap) :=
      functionSpaceVertexEquiv_pre iX lowerMap
    exact hL.symm.trans (h1.trans hR)
  have hId : iX ≫ lowerMap = iX := by
    dsimp only [g] at hPost
    rw [← hPost, hEq, Category.id_comp]
  let pt : (kappaCompactObjects.{1, 0, 0} BoolX Cardinal.aleph0.{0} : SSet.{1}) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ (⟨{1}⟩ : BoolLattice),
      (mem_kappaCompactObjects_obj_zero _).2 (isCompact_boolX _)⟩
  have hpt := congrArg (fun m ↦ nerveEquiv (m.app (op ⦋0⦌) pt)) hId
  change (⟨{1} ∩ {0}⟩ : BoolLattice) = ⟨{1}⟩ at hpt
  have h2 : ({1} ∩ {0} : Set (Fin 2)) = {1} := congrArg ULift.down hpt
  have h1 : (1 : Fin 2) ∈ ({1} ∩ {0} : Set (Fin 2)) := by
    rw [h2]; rfl
  exact absurd h1.2 (by decide)

/-- **HTT Proposition 5.5.7.8 (combined statement at `κ = ω`):**
`θ : Pr^L_ω ⟶ \widehat{Cat}_∞^{Rex(ω)}` is fully faithful and `BoolX` belongs to its essential
image. -/
theorem mem_essImage_catRexKappaBoolX :
    SimplicialMap.IsFullyFaithful
        (compactObjectsFunctor.{0} Cardinal.aleph0.{0} Cardinal.isRegular_aleph0) ∧
      (mapHomotopyCategory
        (compactObjectsFunctor.{0} Cardinal.aleph0.{0} Cardinal.isRegular_aleph0)).essImage
        (catRexKappaBoolX Cardinal.isRegular_aleph0) := by
  have ⟨hFF, hEss⟩ := proposition_5_5_7_8.{0} Cardinal.aleph0.{0} Cardinal.isRegular_aleph0
  refine ⟨hFF, (hEss (catRexKappaBoolX Cardinal.isRegular_aleph0)).2 ?_⟩
  change IsEssentiallySmallQuasicategory.{0}
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm BoolXQ)).1 ∧
    IsIdempotentComplete (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm BoolXQ)).1
  rw [Equiv.apply_symm_apply]
  exact ⟨isEssentiallySmallQuasicategory_boolX, isIdempotentComplete_boolX⟩

/-- **HTT Proposition 5.5.7.8 + Remark 5.5.7.9 (`κ = ℵ₁ > ω`):**
At `κ = ℵ₁ > ω`, essential smallness alone places `BoolX` in the essential image of `θ`. -/
theorem mem_essImage_catRexKappaBoolX_aleph1 :
    let hReg : (Cardinal.aleph.{0} 1).IsRegular := Cardinal.isRegular_aleph_one
    (mapHomotopyCategory (compactObjectsFunctor.{0} (Cardinal.aleph.{0} 1) hReg)).essImage
      (catRexKappaBoolX hReg) := by
  have hReg : (Cardinal.aleph.{0} 1).IsRegular := Cardinal.isRegular_aleph_one
  have hω : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.2 (by norm_num)
  rw [mem_essImage_compactObjectsFunctor_iff_of_aleph0_lt (Cardinal.aleph.{0} 1) hReg hω]
  change IsEssentiallySmallQuasicategory.{0}
    (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm BoolXQ)).1
  rw [Equiv.apply_symm_apply]
  exact isEssentiallySmallQuasicategory_boolX

/-! ### 2. Negative control at `κ = ω`: dropping idempotent completeness (`EvenSpacesLift`) -/

/-- The universe-`2` lift of `EvenSpaces.{0}`, an essentially `1`-small quasicategory with finite
colimits which is not idempotent complete. -/
abbrev EvenSpacesLift : SSet.{2} := (SSet.uliftFunctor.{2, 1}).obj EvenSpaces.{0}

private local instance : EvenSpacesLift.Quasicategory :=
  (quasicategory_ulift_iff EvenSpaces.{0}).2 inferInstance

theorem hasKappaSmallColimits_evenSpacesLift :
    HasKappaSmallColimits EvenSpacesLift Cardinal.aleph0.{1} :=
  ((isKappaClosed_iff_shared EvenSpacesLift Cardinal.aleph0.{1}).1
    (isKappaClosed_aleph0_evenSpaces.{0, 1}.uliftFunctor)).2.2

theorem isEssentiallySmallQuasicategory_evenSpacesLift :
    IsEssentiallySmallQuasicategory.{1} EvenSpacesLift :=
  ⟨EvenSpacesLift, fun _ ↦ small_of_injective ULift.down_injective, inferInstance,
    𝟙 EvenSpacesLift, categoricalEquivalences.id_mem _⟩

theorem not_isIdempotentComplete_evenSpacesLift : ¬ IsIdempotentComplete EvenSpacesLift := fun h ↦
  ModTwoParity.not_isIdempotentComplete_evenSpaces.{0}
    ((isIdempotentComplete_ulift_iff EvenSpaces.{0}).1 h)

/-- `EvenSpacesLift` as an object of `\widehat{Cat}_∞^{Rex(ω)}` at smallness universe `1`. -/
def catRexKappaEvenSpacesLift :
    (catRexKappa.{1, 2} Cardinal.aleph0.{1} : SSet.{3}).HomotopyCategory :=
  HomotopyCategory.mk
    ⟨catInfinity.vertexEquiv.symm ⟨EvenSpacesLift, inferInstance⟩,
      (mem_catInfinitySubcategory_zero_iff
        (fun C _ ↦ preservesKappaSmallColimits_id C.1 Cardinal.aleph0.{1}) _).2 (by
          rw [Equiv.apply_symm_apply]
          exact hasKappaSmallColimits_evenSpacesLift)⟩

/-- **Negative control (idempotent completeness cannot be dropped at `κ = ω`):**
`EvenSpacesLift` is an essentially small object of `\widehat{Cat}_∞^{Rex(ω)}` which does not lie
in the essential image of `θ : Pr^L_ω ⟶ \widehat{Cat}_∞^{Rex(ω)}`. -/
theorem not_mem_essImage_evenSpacesLift :
    IsEssentiallySmallQuasicategory.{1} EvenSpacesLift ∧
      ¬ (mapHomotopyCategory
        (compactObjectsFunctor.{1} Cardinal.aleph0.{1} Cardinal.isRegular_aleph0)).essImage
        catRexKappaEvenSpacesLift := by
  refine ⟨isEssentiallySmallQuasicategory_evenSpacesLift, fun hMem ↦ ?_⟩
  have h := (mem_essImage_compactObjectsFunctor_iff.{1} Cardinal.aleph0.{1}
    Cardinal.isRegular_aleph0 catRexKappaEvenSpacesLift).1 hMem
  change IsEssentiallySmallQuasicategory.{1}
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm ⟨EvenSpacesLift, inferInstance⟩)).1 ∧
    IsIdempotentComplete
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm ⟨EvenSpacesLift, inferInstance⟩)).1 at h
  rw [Equiv.apply_symm_apply] at h
  exact not_isIdempotentComplete_evenSpacesLift h.2

/-! ### 3. Negative control for all regular `κ`: dropping essential smallness (`nerve (Type u)`) -/

/-- `nerve (Type u)` admits `κ`-small colimits for every regular cardinal `κ : Cardinal.{u}`. -/
theorem hasKappaSmallColimits_nerveType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasKappaSmallColimits (nerve (Type u)) κ :=
  ((isKappaClosed_iff_shared (nerve (Type u)) κ).1
    ⟨inferInstance, hκ, fun {K} hK d ↦ by
      have : FunctorToTypes.Small.{u} K := small_of_isKappaSmall hκ hK
      obtain ⟨q, hq, hcol⟩ := isIndAccessible_and_admitsSmallColimits_nerve_type.{u}.2 d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩).2.2

/-- `nerve (Type u)` is idempotent complete (for instance because it has all `ℵ₁`-small colimits
by HTT Remark 5.5.7.9). -/
theorem isIdempotentComplete_nerveType : IsIdempotentComplete (nerve (Type u)) := by
  have hReg : (Cardinal.aleph.{u} 1).IsRegular := Cardinal.isRegular_aleph_one
  have hω : Cardinal.aleph0.{u} < Cardinal.aleph.{u} 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.2 (by norm_num)
  have hClosed : IsKappaClosed (nerve (Type u)) (Cardinal.aleph.{u} 1) :=
    (isKappaClosed_iff_shared _ _).2 ⟨inferInstance, hReg, hasKappaSmallColimits_nerveType hReg⟩
  exact hClosed.isIdempotentComplete hω

/-- `nerve (Type u)` as an object of `\widehat{Cat}_∞^{Rex(κ)}`. -/
def catRexKappaNerveType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    (catRexKappa.{u, u + 1} κ : SSet.{u + 2}).HomotopyCategory :=
  HomotopyCategory.mk
    ⟨catInfinity.vertexEquiv.symm ⟨nerve (Type u), inferInstance⟩,
      (mem_catInfinitySubcategory_zero_iff
        (fun C _ ↦ preservesKappaSmallColimits_id C.1 κ) _).2 (by
          rw [Equiv.apply_symm_apply]
          exact hasKappaSmallColimits_nerveType hκ)⟩

/-- **Negative control (essential smallness cannot be dropped for any regular `κ`):**
`nerve (Type u)` is an idempotent-complete object of `\widehat{Cat}_∞^{Rex(κ)}` which does not lie
in the essential image of `θ : Pr^L_κ ⟶ \widehat{Cat}_∞^{Rex(κ)}`. -/
theorem not_mem_essImage_nerveType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsIdempotentComplete (nerve (Type u)) ∧
      ¬ (mapHomotopyCategory (compactObjectsFunctor.{u} κ hκ)).essImage
        (catRexKappaNerveType hκ) := by
  refine ⟨isIdempotentComplete_nerveType, fun hMem ↦ ?_⟩
  have h := (mem_essImage_compactObjectsFunctor_iff.{u} κ hκ (catRexKappaNerveType hκ)).1 hMem
  change IsEssentiallySmallQuasicategory.{u}
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm ⟨nerve (Type u), inferInstance⟩)).1 ∧
    IsIdempotentComplete
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm ⟨nerve (Type u), inferInstance⟩)).1 at h
  rw [Equiv.apply_symm_apply] at h
  exact not_isEssentiallySmallQuasicategory_nerve_type h.1

end

end HigherToposTheory.Examples.CompactlyGeneratedEquivalence
