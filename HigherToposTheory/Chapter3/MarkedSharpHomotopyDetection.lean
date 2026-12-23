module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory

noncomputable section

variable {C : Type*} [Category C] [ModelCategory C]
  {X Y : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Y]

/-- It suffices to test precomposition on left-homotopy classes with
fibrant-cofibrant targets. The two tests are applied to the given target
and a fibrant replacement of the source. -/
private theorem weakEquivalence_of_cofibrantHomotopyTests (f : X ⟶ Y)
    (hs : ∀ (Z : C) [IsCofibrant Z] [IsFibrant Z] (b : X ⟶ Z),
      ∃ a : Y ⟶ Z, LeftHomotopyRel (f ≫ a) b)
    (hi : ∀ (Z : C) [IsCofibrant Z] [IsFibrant Z] {a b : Y ⟶ Z},
      LeftHomotopyRel (f ≫ a) (f ≫ b) → LeftHomotopyRel a b) : WeakEquivalence f := by
  let R := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from X)
  let j := R.i
  let K := R.Z
  let : Cofibration j := (cofibration_iff _).2 R.hi.1
  let : WeakEquivalence j := (weakEquivalence_iff _).2 R.hi.2
  let : IsCofibrant K := isCofibrant_of_cofibration j
  let : IsFibrant K := (isFibrant_iff _).2 ((fibration_iff _).2
    ((terminalIsTerminal.hom_ext (terminal.from K) R.p).symm ▸ R.hp))
  let sq : CommSq f j (terminal.from Y) R.p := ⟨terminalIsTerminal.hom_ext _ _⟩
  let u := sq.lift
  have hu : j ≫ u = f := sq.fac_left
  obtain ⟨a, ha⟩ := hs K j
  let L := (weakEquivalences C).Q
  let : IsIso (L.map j) := Localization.inverts L (weakEquivalences C) j (mem_weakEquivalences j)
  have hfa : L.map f ≫ L.map a = L.map j :=
    (L.map_comp f a).symm.trans ((LeftHomotopyRel.iff_map_eq L X K).1 ha)
  have hju : L.map j ≫ L.map u = L.map f := (L.map_comp j u).symm.trans (L.congr_map hu)
  have hfau : L.map (f ≫ a ≫ u) = L.map (f ≫ 𝟙 Y) := by
    rw [L.map_comp, L.map_comp, L.map_comp, L.map_id, Category.comp_id, ← Category.assoc, hfa, hju]
  have hau := (LeftHomotopyRel.iff_map_eq L Y Y).1 (hi Y ((LeftHomotopyRel.iff_map_eq L X Y).2 hfau))
  have hh : L.map a ≫ L.map u = 𝟙 _ := (L.map_comp a u).symm.trans (hau.trans (L.map_id _))
  have hinv : inv (L.map j) ≫ L.map f = L.map u := by
    rw [← hju, IsIso.inv_hom_id_assoc]
  apply (weakEquivalence_iff_localization_isIso f).2
  exact ⟨⟨L.map a ≫ inv (L.map j),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv (L.map j)) hfa).trans (IsIso.hom_inv_id _)),
    (Category.assoc _ _ _).trans ((congrArg (L.map a ≫ ·) hinv).trans hh)⟩⟩

end
end HigherToposTheory
