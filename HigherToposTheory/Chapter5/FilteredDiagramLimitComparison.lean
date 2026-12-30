module

public import HigherToposTheory.Chapter5.DiagramFilteredConeComparison
public import HigherToposTheory.Chapter5.CardinalFilteredColimitLimits
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

open CompactDiagramComparison

noncomputable section

variable {J : Type u} [SmallCategory J]

private abbrev restrictTerminal (J : Type u) [SmallCategory J] :
    (WithTerminal J ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u}) :=
  (Functor.whiskeringLeft J (WithTerminal J) SSet.{u}).obj WithTerminal.incl

private abbrev terminalEvaluation (J : Type u) [SmallCategory J] :
    (WithTerminal J ⥤ SSet.{u}) ⥤ SSet.{u} :=
  (evaluation (WithTerminal J) (SSet.{u})).obj WithTerminal.star

/-- The colimit comparisons of a strict diagram of cones assemble into a
natural transformation, with the given apex maps and ordinary colimit legs. -/
private def diagramWithTerminalComparison {L : Type v} [SmallCategory L]
    (F : L ⥤ WithTerminal J ⥤ SSet.{u}) :
    (F ⋙ restrictTerminal J) ⋙ colim ⟶ F ⋙ terminalEvaluation J where
  app l := withTerminalComparison (F.obj l)
  naturality _ _ f := withTerminalComparison_naturality (F.map f)

variable {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]

private def terminalComparisonSourceIso {L : Type v} [SmallCategory L] [HasLimitsOfShape L (Type u)]
    (hL : HasCardinalLT (Arrow L) κ)
    (F : L ⥤ WithTerminal J ⥤ SSet.{u}) :
    colimit (WithTerminal.incl ⋙ limit F) ≅ limit ((F ⋙ restrictTerminal J) ⋙ colim) := by
  let : PreservesLimitsOfShape L (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) :=
    cardinalFilteredSimplicialColim_preservesLimitsOfShape hL
  exact (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}).mapIso
    (preservesLimitIso (restrictTerminal J) F) ≪≫ preservesLimitIso colim (F ⋙ restrictTerminal J)

private def terminalComparisonTargetIso {L : Type v} [SmallCategory L] [HasLimitsOfShape L (Type u)]
    (F : L ⥤ WithTerminal J ⥤ SSet.{u}) :
    (limit F).obj WithTerminal.star ≅ limit (F ⋙ terminalEvaluation J) :=
  preservesLimitIso (terminalEvaluation J) F

/-- Filtered colimit comparison on a `κ`-small ordinary limit of strict
cones is the limit map of the coordinate comparisons. This uses the
actual colimit and limit projections. -/
private theorem withTerminalComparison_limit_eq {L : Type v} [SmallCategory L] [HasLimitsOfShape L (Type u)]
    (hL : HasCardinalLT (Arrow L) κ)
    (F : L ⥤ WithTerminal J ⥤ SSet.{u}) :
    (terminalComparisonSourceIso hL F).hom ≫ limMap (diagramWithTerminalComparison F) =
      withTerminalComparison (limit F) ≫ (terminalComparisonTargetIso F).hom := by
  let : PreservesLimitsOfShape L (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) :=
    cardinalFilteredSimplicialColim_preservesLimitsOfShape hL
  apply limit.hom_ext
  intro l
  let R := restrictTerminal J
  let T := terminalEvaluation J
  let p := limit.π F l
  have hR : (preservesLimitIso R F).hom ≫ limit.π (F ⋙ R) l = R.map p :=
    preservesLimitIso_hom_π _ _ _
  have hT : (preservesLimitIso T F).hom ≫ limit.π (F ⋙ T) l = T.map p :=
    preservesLimitIso_hom_π _ _ _
  have hC : (preservesLimitIso (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) (F ⋙ R)).hom ≫
      limit.π ((F ⋙ R) ⋙ colim) l = colimMap (limit.π (F ⋙ R) l) :=
    preservesLimitIso_hom_π _ _ _
  have hSource : (terminalComparisonSourceIso hL F).hom ≫
      limit.π ((F ⋙ R) ⋙ colim) l = colimMap (R.map p) := by
    change ((colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}).map (preservesLimitIso R F).hom ≫
      (preservesLimitIso colim (F ⋙ R)).hom) ≫ limit.π ((F ⋙ R) ⋙ colim) l = _
    rw [Category.assoc, hC]
    change (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}).map (preservesLimitIso R F).hom ≫
      colim.map (limit.π (F ⋙ R) l) = colim.map (R.map p)
    rw [← Functor.map_comp, hR]
  have hTarget : (terminalComparisonTargetIso F).hom ≫ limit.π (F ⋙ T) l = T.map p := hT
  rw [Category.assoc, limMap_π, ← Category.assoc, hSource, Category.assoc, hTarget]
  exact withTerminalComparison_naturality p

omit [Fact κ.IsRegular] in
/-- The arrow category of the countable inverse tower has fewer than
`κ` arrows as soon as `κ` is uncountable. -/
theorem hasCardinalLT_natTowerArrows (hκ : Cardinal.aleph0 < κ) :
    HasCardinalLT (Arrow ℕᵒᵖ) κ := by
  have hn : HasCardinalLT ℕ κ := by
    unfold HasCardinalLT
    exact (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans_lt (by simpa using hκ)
  let f : Arrow ℕᵒᵖ → ℕ × ℕ := fun a ↦ (a.left.unop, a.right.unop)
  apply (hasCardinalLT_prod hκ.le hn hn).of_injective f
  rintro ⟨a, b, x⟩ ⟨a', b', y⟩ h
  have ha : a = a' := Opposite.unop_injective (congrArg Prod.fst h)
  have hb : b = b' := Opposite.unop_injective (congrArg Prod.snd h)
  subst a'
  subst b'
  exact congrArg (fun z ↦ (⟨a, b, z⟩ : Arrow ℕᵒᵖ)) (Subsingleton.elim x y)

/-- A countable fibrational tower of Kan-valued cones has a weak-equivalence
colimit comparison when all the actual stages do and the filtering cardinal
is large enough for its ordinary tower shape. -/
theorem withTerminalComparison_tower_weak
    (hSize : HasCardinalLT (Arrow ℕᵒᵖ) κ)
    (F : ℕᵒᵖ ⥤ WithTerminal J ⥤ SSet.{u})
    (hKan : ∀ n j, ((F.obj (op n)).obj j).KanComplex)
    (hFib : ∀ n : ℕ, ∀ j, Fibration ((F.map (homOfLE (Nat.le_add_right n 1)).op).app j))
    (hCol : ∀ n, simplicialGeometricWeakEquivalences (withTerminalComparison (F.obj (op n)))) :
    simplicialGeometricWeakEquivalences (withTerminalComparison (limit F)) := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let η := diagramWithTerminalComparison F
  have hc : ∀ n : ℕ, (colimit (WithTerminal.incl ⋙ F.obj (op n))).KanComplex :=
    fun n ↦ kanComplex_colimit_of_filtered _ (fun j ↦ hKan n (.of j))
  have hlim : HasSimplicialHomotopyInverse (limMap η) :=
    hasSimplicialHomotopyInverse_limMap_of_kanTowers η hc (fun n ↦ hKan n .star)
      (fun n ↦ SSet.fibration_colimMap_of_filtered _
        (fun j ↦ hFib n (.of j))) (fun n ↦ hFib n .star)
      (fun n ↦ by
        let : (((F ⋙ restrictTerminal J) ⋙ colim).obj (op n)).KanComplex := hc n
        let : ((F ⋙ terminalEvaluation J).obj (op n)).KanComplex := hKan n .star
        exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
          ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hCol n)))
  have h := simplicialGeometricWeakEquivalences_of_homotopyInverse hlim
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (terminalComparisonSourceIso hSize F).hom,
    withTerminalComparison_limit_eq hSize F,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at h
  exact h


end
end HigherToposTheory
