module

public import HigherToposTheory.Chapter5.LiteralPresentableSections
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter6.SubterminalPresheaves
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction

import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-!
# Moving Examples and Negative Controls for HTT Proposition 5.5.3.17

Concrete witnesses exercising `HigherToposTheory.Chapter5.LiteralPresentableSections` on the
non-discrete higher-categorical presentable ∞-category `spaces.{0}`:

1. **Unconditional Clauses (1) and (2) over `S = Δ[1]` for `p₁ = snd spaces.{0} Δ[1]`**:
   - `spacesInterval_unconditional_proposition_5_5_3_17` invokes
     `proposition_5_5_3_17_snd_stdSimplex 1 isPresentableQuasicategory_spaces` to prove
     unconditionally (zero upstream hypotheses) that `p₁ : spaces.{0} ⊗ Δ[1] ⟶ Δ[1]` is a
     canonical presentable fibration (`PresentableFibrations.IsPresentableFibration`), its section
     space satisfies literal Clause (1) (`IsIndAccessible ∧ AdmitsSmallColimits`), and
     `cartesianSectionsProperty p₁` satisfies literal Clause (2) (`IsAccessibleLocalization`,
     `IsStronglyReflectiveSubcategory`, and small-set locality).
   - `spacesInterval_strict_properness` proves strict properness of the accessible localization:
     the constant section at `onePointSpace` is Cartesian, while the moving section picking out
     `emptySpace ⟶ onePointSpace` is genuinely non-Cartesian.

2. **Unconditional Clauses (1) and (2) over the non-simplex walking-span quasicategory
   `S = Λ[2, 0]`**:
   - Constructs the 3-element walking-span partial order `WalkingSpanPoset`
     (`bot < left`, `bot < right`) and the simplicial isomorphism
     `horn20IsoULiftNerveSpan : Λ[2, 0] ≅ ulift (nerve WalkingSpanPoset)`.
   - `spacesHorn20_unconditional_proposition_5_5_3_17` invokes
     `proposition_5_5_3_17_snd_of_finitePoset` to establish **both** printed Clauses (1) and (2)
     unconditionally over the non-simplex walking-span quasicategory `Λ[2, 0]`.
   - `spacesHorn20_edge_intersection_strict` proves strict properness of the edge intersection
     `𝒞₀ = ⋂_e 𝒞(e)`: a constant section at `onePointSpace` lies in `cartesianSectionsProperty`,
     while a half-constant section (degenerate at `emptySpace` on `e₀₁`, `emptySpace ⟶ onePointSpace`
     on `e₀₂`) lies in `edgeCartesianProperty _ e₀₁` yet fails `cartesianSectionsProperty`.

2b. **Unconditional Clauses (1) and (2) over the genuine non-quasicategory `S = Λ[2, 1]`**
    (following `@Yonoha`'s route in `higher-topos-theory#1951#issuecomment-8045519342`):
   - `spacesHorn21_unconditional_proposition_5_5_3_17` proves `¬ (Λ[2, 1] : SSet.{1}).Quasicategory`
     (`not_quasicategory_horn_two_one`) together with **both** printed Clauses (1) and (2)
     unconditionally for `snd spaces.{0} Λ[2, 1]` via `proposition_5_5_3_17_snd_horn_two_one`.
   - `spacesHorn21_edge_intersection_strict` gives a moving edge-intersection discriminator on
     the actual edges `0 → 1` and `1 → 2` of `Λ[2, 1]`.

3. **Negative controls**:
   - `not_isAccessibleLocalization_empty_spaces`: the empty object property on `spaces.{0}` is
     replete yet fails `IsAccessibleLocalization` and `IsStronglyReflectiveSubcategory` (showing
     reflectivity cannot be dropped).
   - `not_isPresentableFibration_empty_toPoint`: `emptySSet ⟶ Δ[0]` is vacuously Cartesian and
     coCartesian, yet fails `PresentableFibrations.IsPresentableFibration.{0, 1}` because its empty
     strict fiber does not admit `0`-small colimits (tested via
     `isPresentableFibration_iff_isIndAccessible`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.LiteralPresentableSections
open HigherToposTheory.PresentableSectionLocalization
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.LiteralPresentableSections

noncomputable section

/-! ### Non-equivalence morphism `∅ ⟶ *` in `spaces.{0}` -/

/-- The canonical edge `∅ ⟶ *` in `spaces.{0}`. -/
def emptyToPointEdge :
    SSet.Edge (spaces.ofKan presheaves.emptySpace.{0}) (spaces.ofKan onePointSpace.{0}) :=
  spacesEdge ((Functor.isTerminalConst _ Types.isTerminalPUnit).from presheaves.emptySpace.{0}.obj)

/-- The canonical 1-simplex `Δ[1] ⟶ spaces.{0}` classifying `∅ ⟶ *`. -/
def emptyToPointMap : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm emptyToPointEdge.edge

private theorem not_isIso_emptyToPointEdge :
    ¬ IsIso (SSet.HomotopyCategory.homMk emptyToPointEdge) := by
  intro hIso
  obtain ⟨eInv, _⟩ := exists_edge_of_homotopyCategory_hom
    (inv (SSet.HomotopyCategory.homMk emptyToPointEdge))
  have hNe : Nonempty ((spaces.vertexEquiv (spaces.ofKan presheaves.emptySpace.{0})).obj _⦋0⦌) :=
    (nonempty_edge_onePointSpace_iff _).1 ⟨eInv⟩
  rw [spaces.vertexEquiv_ofKan] at hNe
  exact hNe.some.elim

private theorem not_isCartesianEdge_emptyToPoint_toPoint :
    ¬ IsCartesianEdge (stdSimplex.isTerminalObj₀.from spaces.{0}) emptyToPointMap := by
  have hEq : SSet.yonedaEquiv.symm emptyToPointEdge.edge = emptyToPointMap := rfl
  rw [← hEq, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀]
  exact not_isIso_emptyToPointEdge

private theorem isPullback_snd_spaces (S : SSet.{1}) :
    IsPullback (fst spaces.{0} S) (snd spaces.{0} S)
      (stdSimplex.isTerminalObj₀.from spaces.{0}) (stdSimplex.isTerminalObj₀.from S) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct spaces.{0} S) stdSimplex.isTerminalObj₀

/-- Section of `snd spaces.{0} S : spaces.{0} ⊗ S ⟶ S` induced by a diagram `g : S ⟶ spaces.{0}`. -/
def sectionOfDiagram {S : SSet.{1}} (g : S ⟶ spaces.{0}) :
    (sectionSpace (snd spaces.{0} S) (𝟙 S)) _⦋0⦌ :=
  (strictSectionVertexEquiv (snd spaces.{0} S) (𝟙 S)).symm ⟨lift g (𝟙 S), lift_snd _ _⟩

private theorem sectionOfDiagram_mem_cartesian_iff {S : SSet.{1}} (g : S ⟶ spaces.{0}) :
    cartesianSectionsProperty (snd spaces.{0} S) (HomotopyCategory.mk (sectionOfDiagram g)) ↔
      ∀ e : (Δ[1] : SSet.{1}) ⟶ S,
        IsCartesianEdge (stdSimplex.isTerminalObj₀.from spaces.{0}) (e ≫ g) := by
  have hDef : cartesianSectionsProperty (snd spaces.{0} S)
      (HomotopyCategory.mk (sectionOfDiagram g)) ↔
      ∀ e : (Δ[1] : SSet.{1}) ⟶ S,
        IsCartesianEdge (snd spaces.{0} S)
          (e ≫ (strictSectionVertexEquiv (snd spaces.{0} S) (𝟙 S) (sectionOfDiagram g)).val) :=
    Iff.rfl
  refine hDef.trans (forall_congr' fun e ↦ ?_)
  rw [sectionOfDiagram, Equiv.apply_symm_apply,
    (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_iff_of_isPullback
      (isPullback_snd_spaces S), Category.assoc, lift_fst]

/-! ### Part 1: Unconditional Clauses (1) and (2) over `S = Δ[1]` with fiber `spaces.{0}` -/

/-- The product presentable fibration `spaces.{0} ⊗ Δ[1] ⟶ Δ[1]`. -/
abbrev pSpacesInterval : spaces.{0} ⊗ (Δ[1] : SSet.{1}) ⟶ Δ[1] :=
  snd spaces.{0} (Δ[1] : SSet.{1})

/-- **Unconditional HTT Proposition 5.5.3.17 on `snd spaces.{0} Δ[1]`**:
both literal Clause (1) (`IsIndAccessible ∧ AdmitsSmallColimits`) and literal Clause (2)
(`IsAccessibleLocalization`, `IsStronglyReflectiveSubcategory`, and small-set locality) hold with
zero upstream hypotheses. -/
theorem spacesInterval_unconditional_proposition_5_5_3_17 :
    PresentableFibrations.IsPresentableFibration.{0, 1} pSpacesInterval ∧
      (IsIndAccessible.{0} (sectionSpace pSpacesInterval (𝟙 Δ[1])) ∧
        AdmitsSmallColimits.{0, 1} (sectionSpace pSpacesInterval (𝟙 Δ[1]))) ∧
      IsAccessibleLocalization.{0} (cartesianSectionsProperty pSpacesInterval) ∧
      IsStronglyReflectiveSubcategory.{0, 1} (cartesianSectionsProperty pSpacesInterval) ∧
      ∃ S : Set ((Δ[1] : SSet.{1}) ⟶ sectionSpace pSpacesInterval (𝟙 Δ[1])),
        Small.{0} S ∧
        ∀ x : (sectionSpace pSpacesInterval (𝟙 Δ[1])) _⦋0⦌,
          cartesianSectionsProperty pSpacesInterval (HomotopyCategory.mk x) ↔
            LocalEquivalences.IsLocal S x := by
  obtain ⟨hp, hPres, hAccLoc, hStrong⟩ :=
    proposition_5_5_3_17_snd_stdSimplex 1 isPresentableQuasicategory_spaces
  let : (sectionSpace pSpacesInterval (𝟙 Δ[1])).Quasicategory :=
    (toScoped hp).quasicategory_sectionSpace
  have hPresQ : IsPresentableQuasicategory.{0, 1} (sectionSpace pSpacesInterval (𝟙 Δ[1])) :=
    isPresentableQuasicategory_iff_isIndAccessible.2 hPres
  exact ⟨hp, hPres, hAccLoc, hStrong,
    (isAccessibleLocalization_iff_exists_small_isLocal hPresQ _).1 hAccLoc⟩

/-- **Strict properness of the accessible localization on `snd spaces.{0} Δ[1]`**:
the constant section at `onePointSpace` is Cartesian, while the moving section picking out
`emptySpace ⟶ onePointSpace` is genuinely non-Cartesian. -/
theorem spacesInterval_strict_properness :
    cartesianSectionsProperty pSpacesInterval
        (HomotopyCategory.mk (sectionOfDiagram (SSet.const (spaces.ofKan onePointSpace.{0})))) ∧
      ¬ cartesianSectionsProperty pSpacesInterval
          (HomotopyCategory.mk (sectionOfDiagram emptyToPointMap)) := by
  constructor
  · rw [sectionOfDiagram_mem_cartesian_iff]
    intro e
    rw [SSet.comp_const]
    exact (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_const _
  · rw [sectionOfDiagram_mem_cartesian_iff]
    intro h
    have h1 := h (𝟙 (Δ[1] : SSet.{1}))
    rw [Category.id_comp] at h1
    exact not_isCartesianEdge_emptyToPoint_toPoint h1

/-! ### Part 2: Unconditional Clauses (1) and (2) over the non-simplex walking-span quasicategory `S = Λ[2, 0]` -/

/-- The 3-element walking-span partial order `{bot < left, bot < right}` whose nerve is isomorphic
to the horn `Λ[2, 0]`. -/
inductive WalkingSpanPoset : Type 0 where
  | bot
  | left
  | right

instance : PartialOrder WalkingSpanPoset where
  le a b := a = .bot ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | rfl
    · exact Or.inl rfl
    · exact h2
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl <;> rfl
    · rfl

private def spanToFin3 (x : WalkingSpanPoset) : Fin 3 :=
  match x with
  | .bot => 0
  | .left => 1
  | .right => 2

private def fin3ToSpan (i : Fin 3) : WalkingSpanPoset :=
  match i with
  | ⟨0, _⟩ => .bot
  | ⟨1, _⟩ => .left
  | ⟨2, _⟩ => .right

private theorem spanToFin3_fin3ToSpan (i : Fin 3) : spanToFin3 (fin3ToSpan i) = i := by
  fin_cases i <;> rfl

private theorem fin3ToSpan_spanToFin3 (x : WalkingSpanPoset) : fin3ToSpan (spanToFin3 x) = x := by
  cases x <;> rfl

instance : Finite WalkingSpanPoset :=
  Finite.of_equiv (Fin 3) ⟨fin3ToSpan, spanToFin3, spanToFin3_fin3ToSpan, fin3ToSpan_spanToFin3⟩

private theorem spanToFin3_mono {a b : WalkingSpanPoset} (h : a ≤ b) :
    spanToFin3 a ≤ spanToFin3 b := by
  rcases h with rfl | rfl
  · exact Fin.zero_le _
  · exact le_rfl

/-- Explicit simplicial isomorphism `(Λ[2, 0] : SSet.{1}) ≅ ulift (nerve WalkingSpanPoset)`. -/
def horn20IsoULiftNerveSpan :
    (Λ[2, 0] : SSet.{1}) ≅ (SSet.uliftFunctor.{1, 0}).obj (nerve WalkingSpanPoset) :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun ⟨f, hf⟩ ↦ ULift.up
          { obj := fun i ↦ fin3ToSpan ((stdSimplex.objEquiv f).toOrderHom i)
            map := fun {i j} h ↦ homOfLE (by
              have hle : (stdSimplex.objEquiv f).toOrderHom i ≤
                  (stdSimplex.objEquiv f).toOrderHom j :=
                (stdSimplex.objEquiv f).toOrderHom.monotone (leOfHom h)
              have hNotBoth : ¬ ((∃ a, (stdSimplex.objEquiv f).toOrderHom a = 1) ∧
                  (∃ b, (stdSimplex.objEquiv f).toOrderHom b = 2)) := by
                rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
                have hRange : Set.range (stdSimplex.objEquiv f).toOrderHom ∪ {0} = Set.univ := by
                  ext k
                  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ,
                    iff_true]
                  fin_cases k
                  · exact Or.inr rfl
                  · exact Or.inl ⟨a, ha⟩
                  · exact Or.inl ⟨b, hb⟩
                rw [SSet.horn_obj, Set.mem_ofPred_eq] at hf
                exact hf hRange
              generalize hfi : (stdSimplex.objEquiv f).toOrderHom i = ki at hle hNotBoth ⊢
              generalize hfj : (stdSimplex.objEquiv f).toOrderHom j = kj at hle hNotBoth ⊢
              fin_cases ki <;> fin_cases kj
              · exact Or.inl rfl
              · exact Or.inl rfl
              · exact Or.inl rfl
              · exact absurd hle (by decide)
              · exact Or.inr rfl
              · exact (hNotBoth ⟨⟨i, hfi⟩, ⟨j, hfj⟩⟩).elim
              · exact absurd hle (by decide)
              · exact absurd hle (by decide)
              · exact Or.inr rfl)
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun ⟨g⟩ ↦
          ⟨stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ spanToFin3 (g.obj i),
              fun {i j} h ↦ spanToFin3_mono (leOfHom (g.map (homOfLE h)))⟩), by
            rw [SSet.horn_obj, Set.mem_ofPred_eq]
            intro hUniv
            have h1 := hUniv ▸ Set.mem_univ (1 : Fin 3)
            have h2 := hUniv ▸ Set.mem_univ (2 : Fin 3)
            rcases h1 with ⟨i, hi⟩ | h10
            · rcases h2 with ⟨j, hj⟩ | h20
              · change spanToFin3 (g.obj i) = 1 at hi
                change spanToFin3 (g.obj j) = 2 at hj
                have gi : g.obj i = .left := by
                  cases hg : g.obj i <;> simp [hg, spanToFin3] at hi; rfl
                have gj : g.obj j = .right := by
                  cases hg : g.obj j <;> simp [hg, spanToFin3] at hj; rfl
                rcases le_total i j with hij | hji
                · have hle : g.obj i ≤ g.obj j := leOfHom (g.map (homOfLE hij))
                  rw [gi, gj] at hle
                  rcases hle with h | h <;> exact WalkingSpanPoset.noConfusion h
                · have hle : g.obj j ≤ g.obj i := leOfHom (g.map (homOfLE hji))
                  rw [gi, gj] at hle
                  rcases hle with h | h <;> exact WalkingSpanPoset.noConfusion h
              · exact absurd h20 (by decide)
            · exact absurd h10 (by decide)⟩
        left_inv := fun ⟨f, _⟩ ↦ by
          apply Subtype.ext
          apply stdSimplex.objEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          exact spanToFin3_fin3ToSpan _
        right_inv := fun ⟨g⟩ ↦ by
          apply ULift.ext
          refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          exact fin3ToSpan_spanToFin3 (g.obj i) })
    (fun {_ _} _ ↦ by
      ext ⟨_, _⟩
      rfl)

/-- The product presentable fibration `spaces.{0} ⊗ Λ[2, 0] ⟶ Λ[2, 0]`. -/
abbrev pSpacesHorn20 : spaces.{0} ⊗ (Λ[2, 0] : SSet.{1}) ⟶ Λ[2, 0] :=
  snd spaces.{0} (Λ[2, 0] : SSet.{1})

/-- **Unconditional HTT Proposition 5.5.3.17 on `snd spaces.{0} Λ[2, 0]`**:
over the non-simplex walking-span quasicategory `Λ[2, 0]`, both literal Clause (1)
(`IsIndAccessible ∧ AdmitsSmallColimits`) and literal Clause (2) (`IsAccessibleLocalization` and
`IsStronglyReflectiveSubcategory`) hold with zero upstream hypotheses. -/
theorem spacesHorn20_unconditional_proposition_5_5_3_17 :
    PresentableFibrations.IsPresentableFibration.{0, 1} pSpacesHorn20 ∧
      (IsIndAccessible.{0} (sectionSpace pSpacesHorn20 (𝟙 (Λ[2, 0] : SSet.{1}))) ∧
        AdmitsSmallColimits.{0, 1} (sectionSpace pSpacesHorn20 (𝟙 (Λ[2, 0] : SSet.{1})))) ∧
      IsAccessibleLocalization.{0} (cartesianSectionsProperty pSpacesHorn20) ∧
      IsStronglyReflectiveSubcategory.{0, 1} (cartesianSectionsProperty pSpacesHorn20) :=
  proposition_5_5_3_17_snd_of_finitePoset isPresentableQuasicategory_spaces WalkingSpanPoset
    horn20IsoULiftNerveSpan

/-- The `0 → 1` face edge of `Λ[2, 0]`. -/
def horn20Edge01 : (Δ[1] : SSet.{1}) ⟶ Λ[2, 0] :=
  Subcomplex.lift (stdSimplex.δ (2 : Fin 3)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.horn_obj]
    intro hEq
    have hmem : (2 : Fin 3) ∈
        Set.range (stdSimplex.objEquiv ((stdSimplex.δ (2 : Fin 3)).app d x)).toOrderHom ∪ {0} :=
      hEq ▸ Set.mem_univ 2
    rcases hmem with ⟨j, hj⟩ | h0
    · exact Fin.succAbove_ne 2 _ hj
    · exact (by decide : (2 : Fin 3) ≠ 0) h0)

/-- The `0 → 2` face edge of `Λ[2, 0]`. -/
def horn20Edge02 : (Δ[1] : SSet.{1}) ⟶ Λ[2, 0] :=
  Subcomplex.lift (stdSimplex.δ (1 : Fin 3)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.horn_obj]
    intro hEq
    have hmem : (1 : Fin 3) ∈
        Set.range (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 3)).app d x)).toOrderHom ∪ {0} :=
      hEq ▸ Set.mem_univ 1
    rcases hmem with ⟨j, hj⟩ | h0
    · exact Fin.succAbove_ne 1 _ hj
    · exact (by decide : (1 : Fin 3) ≠ 0) h0)

private def collapse01 : (Δ[2] : SSet.{1}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i = 2 then 1 else 0, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩)

/-- Simplicial map `Λ[2, 0] ⟶ Δ[1]` collapsing `0 → 1` to `0` and sending `0 → 2` to `0 → 1`. -/
def horn20HalfCollapse : (Λ[2, 0] : SSet.{1}) ⟶ Δ[1] :=
  (horn 2 0).ι ≫ collapse01

private theorem horn20Edge01_comp_halfCollapse :
    horn20Edge01 ≫ horn20HalfCollapse = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  have hι : horn20Edge01 ≫ (horn 2 0).ι = stdSimplex.δ (2 : Fin 3) := by ext d x; rfl
  rw [horn20HalfCollapse, ← Category.assoc, hι]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i <;> rfl

private theorem horn20Edge02_comp_halfCollapse :
    horn20Edge02 ≫ horn20HalfCollapse = 𝟙 (Δ[1] : SSet.{1}) := by
  have hι : horn20Edge02 ≫ (horn 2 0).ι = stdSimplex.δ (1 : Fin 3) := by ext d x; rfl
  rw [horn20HalfCollapse, ← Category.assoc, hι]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i <;> rfl

/-- **Strict properness of the edgewise intersection `𝒞₀ = ⋂_e 𝒞(e)` on `snd spaces.{0} Λ[2, 0]`**:
the constant section at `onePointSpace` lies in `cartesianSectionsProperty`, while the half-constant
section `horn20HalfCollapse ≫ emptyToPointMap` lies in `edgeCartesianProperty _ horn20Edge01` yet
fails `cartesianSectionsProperty` (because it restricts to `emptyToPointMap` on `horn20Edge02`). -/
theorem spacesHorn20_edge_intersection_strict :
    cartesianSectionsProperty pSpacesHorn20
        (HomotopyCategory.mk (sectionOfDiagram (SSet.const (spaces.ofKan onePointSpace.{0})))) ∧
      edgeCartesianProperty pSpacesHorn20 horn20Edge01
        (HomotopyCategory.mk (sectionOfDiagram (horn20HalfCollapse ≫ emptyToPointMap))) ∧
      ¬ cartesianSectionsProperty pSpacesHorn20
          (HomotopyCategory.mk (sectionOfDiagram (horn20HalfCollapse ≫ emptyToPointMap))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sectionOfDiagram_mem_cartesian_iff]
    intro e
    rw [SSet.comp_const]
    exact (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_const _
  · change IsCartesianEdge pSpacesHorn20
      (horn20Edge01 ≫ (strictSectionVertexEquiv pSpacesHorn20 (𝟙 _)
        (sectionOfDiagram (horn20HalfCollapse ≫ emptyToPointMap))).val)
    rw [sectionOfDiagram, Equiv.apply_symm_apply,
      (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_iff_of_isPullback
        (isPullback_snd_spaces (Λ[2, 0] : SSet.{1})),
      Category.assoc, lift_fst, ← Category.assoc, horn20Edge01_comp_halfCollapse, SSet.const_comp]
    exact (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_const _
  · rw [sectionOfDiagram_mem_cartesian_iff]
    intro h
    have h02 := h horn20Edge02
    rw [← Category.assoc, horn20Edge02_comp_halfCollapse, Category.id_comp] at h02
    exact not_isCartesianEdge_emptyToPoint_toPoint h02

/-! ### Part 2b: Unconditional Clauses (1) and (2) over the genuine non-quasicategory `S = Λ[2, 1]` -/

/-- The product presentable fibration `spaces.{0} ⊗ Λ[2, 1] ⟶ Λ[2, 1]` over the genuine
non-quasicategory inner horn `Λ[2, 1]`. -/
abbrev pSpacesHorn21 : spaces.{0} ⊗ (Λ[2, 1] : SSet.{1}) ⟶ Λ[2, 1] :=
  snd spaces.{0} (Λ[2, 1] : SSet.{1})

/-- **Unconditional HTT Proposition 5.5.3.17 on `snd spaces.{0} Λ[2, 1]`** (following `@Yonoha`'s
route in `higher-topos-theory#1951#issuecomment-8045519342`): `Λ[2, 1]` is genuinely NOT a
quasicategory (`not_quasicategory_horn_two_one`), yet both literal Clause (1) (`IsIndAccessible ∧
AdmitsSmallColimits`) and literal Clause (2) (`IsAccessibleLocalization` and
`IsStronglyReflectiveSubcategory`) hold unconditionally for `pSpacesHorn21`. -/
theorem spacesHorn21_unconditional_proposition_5_5_3_17 :
    ¬ (Λ[2, 1] : SSet.{1}).Quasicategory ∧
      PresentableFibrations.IsPresentableFibration.{0, 1} pSpacesHorn21 ∧
      (IsIndAccessible.{0} (sectionSpace pSpacesHorn21 (𝟙 (Λ[2, 1] : SSet.{1}))) ∧
        AdmitsSmallColimits.{0, 1} (sectionSpace pSpacesHorn21 (𝟙 (Λ[2, 1] : SSet.{1})))) ∧
      IsAccessibleLocalization.{0} (cartesianSectionsProperty pSpacesHorn21) ∧
      IsStronglyReflectiveSubcategory.{0, 1} (cartesianSectionsProperty pSpacesHorn21) :=
  ⟨not_quasicategory_horn_two_one,
    proposition_5_5_3_17_snd_horn_two_one isPresentableQuasicategory_spaces⟩

/-- The `0 → 1` face edge of the inner horn `Λ[2, 1]`. -/
def horn21Edge01 : (Δ[1] : SSet.{1}) ⟶ Λ[2, 1] :=
  Subcomplex.lift (stdSimplex.δ (2 : Fin 3)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.horn_obj]
    intro hEq
    have hmem : (2 : Fin 3) ∈
        Set.range (stdSimplex.objEquiv ((stdSimplex.δ (2 : Fin 3)).app d x)).toOrderHom ∪ {1} :=
      hEq ▸ Set.mem_univ 2
    rcases hmem with ⟨j, hj⟩ | h1
    · exact Fin.succAbove_ne 2 _ hj
    · exact (by decide : (2 : Fin 3) ≠ 1) h1)

/-- The `1 → 2` face edge of the inner horn `Λ[2, 1]`. -/
def horn21Edge12 : (Δ[1] : SSet.{1}) ⟶ Λ[2, 1] :=
  Subcomplex.lift (stdSimplex.δ (0 : Fin 3)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.horn_obj]
    intro hEq
    have hmem : (0 : Fin 3) ∈
        Set.range (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 3)).app d x)).toOrderHom ∪ {1} :=
      hEq ▸ Set.mem_univ 0
    rcases hmem with ⟨j, hj⟩ | h1
    · exact Fin.succAbove_ne 0 _ hj
    · exact (by decide : (0 : Fin 3) ≠ 1) h1)

/-- Simplicial map `Λ[2, 1] ⟶ Δ[1]` collapsing `0 → 1` to `0` and sending `1 → 2` to `0 → 1`. -/
def horn21HalfCollapse : (Λ[2, 1] : SSet.{1}) ⟶ Δ[1] :=
  (horn 2 1).ι ≫ collapse01

private theorem horn21Edge01_comp_halfCollapse :
    horn21Edge01 ≫ horn21HalfCollapse = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  have hι : horn21Edge01 ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by ext d x; rfl
  rw [horn21HalfCollapse, ← Category.assoc, hι]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i <;> rfl

private theorem horn21Edge12_comp_halfCollapse :
    horn21Edge12 ≫ horn21HalfCollapse = 𝟙 (Δ[1] : SSet.{1}) := by
  have hι : horn21Edge12 ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by ext d x; rfl
  rw [horn21HalfCollapse, ← Category.assoc, hι]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i <;> rfl

/-- **Moving edge-intersection discriminator on the genuine non-quasicategory `Λ[2, 1]`**:
the constant section at `onePointSpace` lies in `cartesianSectionsProperty`, while the half-constant
section `horn21HalfCollapse ≫ emptyToPointMap` lies in `edgeCartesianProperty _ horn21Edge01` yet
fails `cartesianSectionsProperty` (because it restricts to `emptyToPointMap` on `horn21Edge12`). -/
theorem spacesHorn21_edge_intersection_strict :
    cartesianSectionsProperty pSpacesHorn21
        (HomotopyCategory.mk (sectionOfDiagram (SSet.const (spaces.ofKan onePointSpace.{0})))) ∧
      edgeCartesianProperty pSpacesHorn21 horn21Edge01
        (HomotopyCategory.mk (sectionOfDiagram (horn21HalfCollapse ≫ emptyToPointMap))) ∧
      ¬ cartesianSectionsProperty pSpacesHorn21
          (HomotopyCategory.mk (sectionOfDiagram (horn21HalfCollapse ≫ emptyToPointMap))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sectionOfDiagram_mem_cartesian_iff]
    intro e
    rw [SSet.comp_const]
    exact (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_const _
  · change IsCartesianEdge pSpacesHorn21
      (horn21Edge01 ≫ (strictSectionVertexEquiv pSpacesHorn21 (𝟙 _)
        (sectionOfDiagram (horn21HalfCollapse ≫ emptyToPointMap))).val)
    rw [sectionOfDiagram, Equiv.apply_symm_apply,
      (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_iff_of_isPullback
        (isPullback_snd_spaces (Λ[2, 1] : SSet.{1})),
      Category.assoc, lift_fst, ← Category.assoc, horn21Edge01_comp_halfCollapse, SSet.const_comp]
    exact (MarkedSSet.isCartesianFibration_toPoint spaces.{0}).isCartesianEdge_const _
  · rw [sectionOfDiagram_mem_cartesian_iff]
    intro h
    have h12 := h horn21Edge12
    rw [← Category.assoc, horn21Edge12_comp_halfCollapse, Category.id_comp] at h12
    exact not_isCartesianEdge_emptyToPoint_toPoint h12

/-! ### Part 3: Negative controls -/

/-- **Negative control for `IsAccessibleLocalization`**: the empty object property on `spaces.{0}`
is replete, yet fails `IsAccessibleLocalization` and `IsStronglyReflectiveSubcategory` because
`spaces.{0}` is nonempty and therefore admits no functor into the empty full subcategory. -/
theorem not_isAccessibleLocalization_empty_spaces :
    (⊥ : ObjectProperty spaces.{0}.HomotopyCategory).IsClosedUnderIsomorphisms ∧
      ¬ IsAccessibleLocalization.{0} (⊥ : ObjectProperty spaces.{0}.HomotopyCategory) ∧
      ¬ IsStronglyReflectiveSubcategory.{0, 1} (⊥ : ObjectProperty spaces.{0}.HomotopyCategory) := by
  let P : ObjectProperty spaces.{0}.HomotopyCategory := ⊥
  have hRep : P.IsClosedUnderIsomorphisms := ⟨fun _ ha ↦ ha⟩
  have hNo : ¬ IsAccessibleLocalization.{0} P := by
    rintro ⟨-, L, -, -⟩
    have hMem := (mem_fullSubcategory_obj_zero P _).1
      (L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{0})).property
    exact hMem
  exact ⟨hRep, hNo, fun hS ↦
    hNo ((isAccessibleLocalization_iff_isStronglyReflectiveSubcategory
      isPresentableQuasicategory_spaces P).2 hS)⟩

/-- Empty simplicial set in `SSet.{1}`. -/
abbrev emptySSet : SSet.{1} := (⊥ : (Δ[0] : SSet.{1}).Subcomplex).toSSet

/-- **Negative control for `PresentableFibrations.IsPresentableFibration`**:
`emptySSet ⟶ Δ[0]` is vacuously Cartesian and coCartesian, yet fails
`PresentableFibrations.IsPresentableFibration.{0, 1}` (tested via
`isPresentableFibration_iff_isIndAccessible`) because its empty strict fiber has no initial object
and hence does not admit `0`-small colimits. -/
theorem not_isPresentableFibration_empty_toPoint :
    let p : emptySSet ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from emptySSet
    IsCartesianFibration p ∧ IsCocartesianFibration p ∧
      ¬ PresentableFibrations.IsPresentableFibration.{0, 1} p := by
  intro p
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.obj d) := ⟨fun x ↦ x.property⟩
  have hQ : emptySSet.Quasicategory :=
    { hornFilling' := fun _ _ σ₀ _ _ ↦
        (hEmpty (op ⦋0⦌)).elim
          (σ₀.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by rw [SSet.horn_obj_zero]; trivial⟩) }
  have hCart : IsCartesianFibration p := MarkedSSet.isCartesianFibration_toPoint emptySSet
  have hCocart : IsCocartesianFibration p := by
    change IsCartesianFibration (opFunctor.map p)
    have hEmptyOp (d : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.op.obj d) :=
      ⟨fun x ↦ (hEmpty d).false (opObjEquiv x)⟩
    have : emptySSet.op.Quasicategory :=
      { hornFilling' := fun _ _ σ₀ _ _ ↦
          (hEmptyOp (op ⦋0⦌)).elim
            (σ₀.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by rw [SSet.horn_obj_zero]; trivial⟩) }
    have hEq : stdSimplex.isTerminalObj₀.from emptySSet.op ≫ (stdSimplex.opIso ⦋0⦌).inv =
        opFunctor.map p := by
      apply (cancel_mono (stdSimplex.opIso ⦋0⦌).hom).1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hEq]
    exact isCartesianFibration_comp (MarkedSSet.isCartesianFibration_toPoint emptySSet.op)
      (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋0⦌).inv)
  refine ⟨hCart, hCocart, fun hp ↦ ?_⟩
  have hCol : AdmitsSmallColimits.{0, 1}
      (PresentableFibrations.strictFiber p (stdSimplex.obj₀Equiv.symm 0)) :=
    (((isPresentableFibration_iff_isIndAccessible p).1 hp).2.2 (stdSimplex.obj₀Equiv.symm 0)).2
  let : FunctorToTypes.Small.{0} emptySSet := fun d ↦ by
    have := hEmpty d
    infer_instance
  let d₀ : emptySSet ⟶ PresentableFibrations.strictFiber p (stdSimplex.obj₀Equiv.symm 0) :=
    { app := fun d ↦ ↾fun x ↦ (hEmpty d).elim x
      naturality := fun d _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hEmpty d).elim x }
  obtain ⟨q, -, -⟩ := hCol d₀
  exact (hEmpty (op ⦋0⦌)).false
    ((q ≫ pullback.fst p _).app (op ⦋0⦌) (simplicialRightConeVertex emptySSet))

end

end HigherToposTheory.Examples.LiteralPresentableSections
