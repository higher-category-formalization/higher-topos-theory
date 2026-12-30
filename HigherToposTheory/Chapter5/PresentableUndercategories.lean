module

public import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.UndercategoryAccessibility
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-!
# Presentability of undercategories

[HTT Proposition 5.5.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed p. 469). Let `C` be an ∞-category and let `p : K ⟶ C` be a diagram
indexed by a small simplicial set `K`. If `C` is presentable, then so is `C_{p/}`.

Here `C : SSet.{u + 1}` is a quasicategory, small means `u`-small, and `K : SSet.{u + 1}` is small
in the sense of `FunctorToTypes.Small.{u} K`, as in HTT Corollary 5.4.5.16.

The printed proof is followed.

* `C_{p/}` is accessible by HTT Corollary 5.4.5.16
  (`IsAccessibleQuasicategory.simplicialUndercategory`).
* `admitsSmallColimits_simplicialUndercategory_of_diagram`. A small diagram `q₀ : I ⟶ C_{p/}`
  classifies a diagram `q : K ⋆ I ⟶ C`, and `K ⋆ I` is small. A colimit cone on `q` in `C` gives a cone on `q₀`
  in `C_{p/}`. Reassociating the join identifies `(C_{p/})_{q₀/}` with `C_{q/}`
  (`isColimitDiagram_iff_isColimitDiagram_joinTranspose`), so this cone is a colimit. This is the
  printed `(C_{p/})_{q/} ≃ C_{q'/}`.

## Main statements

* `IsPresentableQuasicategory.simplicialUndercategory`: HTT Proposition 5.5.3.11 for
  `IsPresentableQuasicategory`, which is condition (3) of HTT Proposition 5.4.2.2 together with
  small colimits.
* `isIndAccessible_and_admitsSmallColimits_simplicialUndercategory`: the same statement with
  accessibility in the literal sense of HTT Definition 5.4.2.1, in hypothesis and conclusion
  (HTT Definition 5.5.0.1, through `isPresentableQuasicategory_iff_isIndAccessible`).
* `IsPresentableQuasicategory.fatUndercategory`: the same for the fat undercategory `C^{p/}`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-- The associativity isomorphism of simplicial joins, stated for the Book join. -/
private def joinAssocIso (X Y Z : SSet.{v}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem simplicialJoinInl_assoc_hom (X Y Z : SSet.{v}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssocIso X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

private theorem simplicialJoinInl_assoc_inv (X Y Z : SSet.{v}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫
        (joinAssocIso X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinInl_assoc_hom]
  exact ((simplicialJoinInl_naturality (𝟙 X) (simplicialJoinInl Y Z)).trans
    (Category.id_comp _)).symm

private theorem mapInl_assoc_inv (X Y Z : SSet.{v}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) ≫
        (joinAssocIso X Y Z).inv =
      simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq, simplicialJoinInl_assoc_hom]

/-- **The colimit part of HTT Proposition 5.5.3.11.** If `C` admits small colimits, then so does
the undercategory `C_{p/}` of every small diagram `p : K ⟶ C`. The colimit of a small diagram
`q₀ : I ⟶ C_{p/}` is the colimit in `C` of the diagram `K ⋆ I ⟶ C` that `q₀` classifies. -/
theorem admitsSmallColimits_simplicialUndercategory_of_diagram {K C : SSet.{v}}
    [FunctorToTypes.Small.{u} K] (hC : AdmitsSmallColimits.{u, v} C) (p : K ⟶ C) :
    AdmitsSmallColimits.{u, v} (simplicialUndercategory p) := by
  intro I hI q₀
  let A := joinAssocIso K I (Δ[0] : SSet.{v})
  let q := (simplicialUndercategoryHomEquiv p I q₀).val
  have : FunctorToTypes.Small.{u} (simplicialJoin K I) := smallJoin ‹_› hI
  obtain ⟨d₀, hd, hcol⟩ := hC q
  let d : simplicialJoin (simplicialJoin K I) Δ[0] ⟶ C := d₀
  have hd' : simplicialJoinInl (simplicialJoin K I) Δ[0] ≫ d = q := hd
  have hw : simplicialJoinInl K (simplicialJoin I Δ[0]) ≫ A.inv ≫ d = p := by
    rw [← Category.assoc, simplicialJoinInl_assoc_inv, Category.assoc, hd']
    exact (simplicialUndercategoryHomEquiv p I q₀).2
  let c := (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0])).symm ⟨A.inv ≫ d, hw⟩
  have hc : (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0]) c).val = A.inv ≫ d := by
    simp only [c, Equiv.apply_symm_apply]
  refine ⟨c, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv p I).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv p I (simplicialJoinInl I Δ[0] ≫ c)).val = q
    rw [simplicialUndercategoryHomEquiv_naturality, hc, ← Category.assoc, mapInl_assoc_inv, hd']
  · refine (isColimitDiagram_iff_isColimitDiagram_joinTranspose (p := p) c).2 ?_
    change IsColimitDiagram
      (A.hom ≫ (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0]) c).val)
    rw [hc, Iso.hom_inv_id_assoc]
    exact hcol

/-- **HTT Proposition 5.5.3.11.** Let `C` be a presentable ∞-category and let `p : K ⟶ C` be a
diagram indexed by a small simplicial set `K`. Then `C_{p/}` is presentable. -/
theorem IsPresentableQuasicategory.simplicialUndercategory {K C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsPresentableQuasicategory.{u, u + 1} (HigherToposTheory.simplicialUndercategory p) :=
  ⟨hC.1.simplicialUndercategory p, admitsSmallColimits_simplicialUndercategory_of_diagram hC.2 p⟩

/-- **HTT Proposition 5.5.3.11**, with presentability read literally as in HTT Definition 5.5.0.1:
accessible in the sense of HTT Definition 5.4.2.1 (`C ≃ Ind_κ(C₀)` for a small `C₀`) and admitting
small colimits. If `C` is presentable in this sense and `p : K ⟶ C` is a small diagram, then
`C_{p/}` is presentable in this sense. -/
theorem isIndAccessible_and_admitsSmallColimits_simplicialUndercategory {K C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsIndAccessible.{u} (HigherToposTheory.simplicialUndercategory p) ∧
      AdmitsSmallColimits.{u, u + 1} (HigherToposTheory.simplicialUndercategory p) :=
  ⟨hC.1.simplicialUndercategory p, admitsSmallColimits_simplicialUndercategory_of_diagram hC.2 p⟩

/-- **HTT Proposition 5.5.3.11** for the fat undercategory `C^{p/}`, which is categorically
equivalent to `C_{p/}` (HTT Proposition 4.2.1.5). -/
theorem IsPresentableQuasicategory.fatUndercategory {K C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsPresentableQuasicategory.{u, u + 1} (HigherToposTheory.fatUndercategory p) := by
  let : C.Quasicategory := hC.1.2.choose_spec.1.quasicategory
  let := quasicategory_simplicialUndercategory p
  let := quasicategory_fatUndercategory p
  exact (hC.simplicialUndercategory p).of_categoricalEquivalences
    (categoricalEquivalences_fatUndercategoryComparison p)

end

end HigherToposTheory
