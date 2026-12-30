module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatPresentation
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory HomotopicalAlgebra Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x : D)

local instance : HasColimitsOfSize.{0, 0} (MarkedSimplicialPresheafDiagram B) :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private abbrev R := (restrict i).obj F
private abbrev E := extend i ⋙ evaluate x
private abbrev J := SemiSimplexCategory.toSimplexCategory
private abbrev T := markedFatBarBifunctor (R i F)

private def fatFreshCell (q : SemiSimplexCategory) :
    (E i x).obj (((T i F).obj (op q)).obj q) ⟶ relativeFreshMixedMarkedNerve i F x :=
  (markedExtendedFatCellIso i F x q q).hom ≫ relativeFatChart i F x q.len

private theorem fatFreshCell_dinatural {p q : SemiSimplexCategory} (k : p ⟶ q) :
    (E i x).map (((T i F).map k.op).app p) ≫ fatFreshCell i F x p =
      (E i x).map (((T i F).obj (op q)).map k) ≫ fatFreshCell i F x q := by
  unfold fatFreshCell
  rw [← Category.assoc, ← Category.assoc, markedExtendedFatCellIso_horizontal, markedExtendedFatCellIso_weight,
    Category.assoc, Category.assoc]
  exact congrArg ((markedExtendedFatCellIso i F x p q).hom ≫ ·)
    (relativeFatChart_dinatural i F x (J.map k)).symm

private abbrev fatAdj := (extendAdjunction i).comp (cofreeMarkedEvaluationAdjunction x)

private def fatFreshComparison :
    (E i x).obj (markedFatBar (R i F)) ⟶ relativeFreshMixedMarkedNerve i F x :=
  markedFatBarMappedDesc (R i F) (fatAdj i x) (fatFreshCell i F x)
    (fun ⦃_ _⦄ k ↦ fatFreshCell_dinatural i F x k)

private theorem fatFreshComparison_chart (q : SemiSimplexCategory) :
    (E i x).map (markedFatBarCellInclusion (R i F) q) ≫ fatFreshComparison i F x = fatFreshCell i F x q :=
  markedFatBarMappedDesc_ι (R i F) (fatAdj i x) _ _ q

private def freshFatCell (n : ℕ) :
    relativeFatWeight n ⊗ relativeFatValue i F x n ⟶ (E i x).obj (markedFatBar (R i F)) :=
  (markedExtendedFatCellIso i F x ⦋n⦌ₛ ⦋n⦌ₛ).inv ≫ (E i x).map (markedFatBarCellInclusion (R i F) ⦋n⦌ₛ)

private theorem freshFatCell_dinaturalAux {p q : SemiSimplexCategory} (k : p ⟶ q) :
    (sharp.map (stdSimplex.map (J.map k)) ▷ relativeFatValue i F x q.len) ≫ freshFatCell i F x q.len =
      (relativeFatWeight p.len ◁
        (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x).map (J.map k).op) ≫
        freshFatCell i F x p.len := by
  let L := E i x
  cases p with | mk m =>
  cases q with | mk n =>
  let z := (markedExtendedFatCellIso i F x ⦋m⦌ₛ ⦋n⦌ₛ).hom
  let e₀ := markedExtendedFatCellIso i F x ⦋m⦌ₛ ⦋m⦌ₛ
  let e₁ := markedExtendedFatCellIso i F x ⦋n⦌ₛ ⦋n⦌ₛ
  let a := L.map (((T i F).map k.op).app ⦋m⦌ₛ)
  let b := L.map (((T i F).obj (op ⦋n⦌ₛ)).map k)
  let h := relativeFatWeight m ◁ L.map ((markedBarSimplicialDiagram (R i F)).map (J.map k).op)
  let w := sharp.map (stdSimplex.map (J.map k)) ▷ relativeFatValue i F x n
  have ha : a ≫ e₀.hom = z ≫ h := markedExtendedFatCellIso_horizontal i F x k ⦋m⦌ₛ
  have hb : b ≫ e₁.hom = z ≫ w := markedExtendedFatCellIso_weight i F x k ⦋n⦌ₛ
  apply (cancel_epi z).1
  change z ≫ w ≫ e₁.inv ≫ L.map (markedFatBarCellInclusion (R i F) ⦋n⦌ₛ) =
    z ≫ h ≫ e₀.inv ≫ L.map (markedFatBarCellInclusion (R i F) ⦋m⦌ₛ)
  rw [← Category.assoc z, ← Category.assoc z, ← ha, ← hb]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← L.map_comp, ← L.map_comp]
  exact congrArg L.map ((coend.condition (T i F) k).symm)

private theorem freshFatCell_dinatural {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) [Mono k] :
    (sharp.map (stdSimplex.map k) ▷ relativeFatValue i F x n) ≫ freshFatCell i F x n =
      (relativeFatWeight m ◁
        (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x).map k.op) ≫
        freshFatCell i F x m := by
  let k' : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ := SemiSimplexCategory.homOfMono k
  have h := freshFatCell_dinaturalAux i F x k'
  change _ ≫ _ = _ ≫ _ at h
  simpa only [J, k', SemiSimplexCategory.toSimplexCategory_map_homOfMono] using h

private def freshFatComparison :
    relativeFreshMixedMarkedNerve i F x ⟶ (E i x).obj (markedFatBar (R i F)) :=
  relativeFatDesc i F x (freshFatCell i F x) (freshFatCell_dinatural i F x)

private theorem freshFatComparison_chart (n : ℕ) :
    relativeFatChart i F x n ≫ freshFatComparison i F x = freshFatCell i F x n :=
  relativeFatChart_desc i F x _ _ n

/-- The genuine sharp-weight fat coend of the original bar, after
left extension and evaluation, is the fresh mixed marked nerve. -/
def markedExtendedFatRelativeFreshIso :
    (extend i ⋙ evaluate x).obj (markedFatBar ((restrict i).obj F)) ≅ relativeFreshMixedMarkedNerve i F x where
  hom := fatFreshComparison i F x
  inv := freshFatComparison i F x
  hom_inv_id := by
    apply markedFatBarMapped_hom_ext (R i F) (fatAdj i x)
    intro q
    cases q with
    | mk n =>
      rw [← Category.assoc, fatFreshComparison_chart, fatFreshCell, Category.assoc, freshFatComparison_chart,
        freshFatCell, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply relativeFatChart_hom_ext i F x
    intro n
    rw [← Category.assoc, freshFatComparison_chart, freshFatCell, Category.assoc, fatFreshComparison_chart,
      fatFreshCell, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The isomorphism restricts to the original sharp cell chart,
through the exact marked scalar transport on that cell. -/
theorem markedExtendedFatRelativeFreshIso_hom_chart (q : SemiSimplexCategory) :
    (extend i ⋙ evaluate x).map (markedFatBarCellInclusion ((restrict i).obj F) q) ≫
        (markedExtendedFatRelativeFreshIso i F x).hom =
      (markedExtendedFatCellIso i F x q q).hom ≫ relativeFatChart i F x q.len :=
  fatFreshComparison_chart i F x q

/-- The original evaluated extended fat resolution compares to the
original evaluated extended diagonal by the geometric fresh collapse. -/
def markedExtendedFatCollapse :
    (extend i ⋙ evaluate x).obj (markedFatBar ((restrict i).obj F)) ⟶
      markSubcomplex (markedHorizontalCoreDiagonal
        (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x)) :=
  (markedExtendedFatRelativeFreshIso i F x).hom ≫ relativeFreshMixedMarkedNerveCollapse i F x

/-- The original extended collapse applies the fresh collapse to each
original sharp cell through its checked coefficient chart. -/
theorem markedExtendedFatCollapse_chart (q : SemiSimplexCategory) :
    (extend i ⋙ evaluate x).map (markedFatBarCellInclusion ((restrict i).obj F) q) ≫
        markedExtendedFatCollapse i F x =
      (markedExtendedFatCellIso i F x q q).hom ≫ relativeFatChart i F x q.len ≫
        relativeFreshMixedMarkedNerveCollapse i F x := by
  unfold markedExtendedFatCollapse
  rw [← Category.assoc, markedExtendedFatRelativeFreshIso_hom_chart, Category.assoc]

theorem weakEquivalence_markedExtendedFatCollapse [ModelCategory MarkedSSet.{u}]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    WeakEquivalence (markedExtendedFatCollapse i F x) := by
  unfold markedExtendedFatCollapse
  let : WeakEquivalence (relativeFreshMixedMarkedNerveCollapse i F x) :=
    weakEquivalence_relativeFreshMixedMarkedNerveCollapse i F x hC hW
  infer_instance

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
