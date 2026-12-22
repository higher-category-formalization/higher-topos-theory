module

import HigherToposTheory.Chapter5.DiagramSliceAdjunction
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.InitialObjectDuality

/-!
Non-vacuous example for HTT Lemma 5.2.5.2 (`DiagramSliceAdjunction`):
for the left adjoint `const 0 : Δ[0] ⟶ Δ[1]` with right adjoint `toPoint : Δ[1] ⟶ Δ[0]`,
diagram shape `K = Δ[1]`, and the non-degenerate natural transformation
`snd Δ[1] Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` from `const 0` to `const 1`, both the join
overcategory and fat overcategory slice adjunctions apply directly.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open HigherToposTheory.DiagramSliceAdjunction
open scoped Simplicial

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev origin : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev targetPt : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev toPoint : I ⟶ Point := stdSimplex.isTerminalObj₀.from I
private abbrev initialSection : Point ⟶ I := SSet.const origin

private theorem initialSectionAdjoint : IsQuasicategoryLeftAdjoint initialSection toPoint := by
  have hp := MarkedSSet.isCartesianFibration_toPoint I
  let : InnerFibration toPoint := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp initialSection
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := initialSection.app (op ⦋0⦌) x
  let d : Point ⟶ Point := SSet.const (toPoint.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst toPoint d)
  let y := strictFiberVertex toPoint v rfl
  let : (pullback toPoint d).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [show e.hom.app (op ⦋0⦌) y = v from strictFiberVertex_fst toPoint v rfl]
  exact isHInitial_stdSimplex_zero

private def overPointIso {J : SSet.{0}} (q : J ⟶ Point) : simplicialOvercategory q ≅ Point where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := (simplicialOvercategoryHomEquiv q Point).symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  hom_inv_id := (simplicialOvercategoryHomEquiv q _).injective
    (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_pointLimit {J : SSet.{0}} (q : J ⟶ Point) :
    ∃ c, IsInfinityLimit q c := by
  let x : Point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx : LeanFormalizations.Quasicategories.IsFinal Point x := by
    intro n f _
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨(overPointIso q).inv.app (op ⦋0⦌) x, hx.map_iso (overPointIso q).symm⟩

private abbrev p₀ : I ⟶ Point := toPoint
private abbrev p₁ : I ⟶ I := SSet.const targetPt
private abbrev h : I ⊗ I ⟶ I := snd I I

private theorem h_source : CocartesianParametrizedOvercategories.face I 0 ≫ h = p₀ ≫ initialSection := by
  rw [CocartesianParametrizedOvercategories.face, lift_snd, SSet.comp_const]

private theorem h_target : CocartesianParametrizedOvercategories.face I 1 ≫ h = p₁ := by
  rw [CocartesianParametrizedOvercategories.face, lift_snd]

example :
    ∃ (h' : I ⊗ Δ[1] ⟶ Point)
      (h₀' : CocartesianParametrizedOvercategories.face I 0 ≫ h' = p₀)
      (h₁' : CocartesianParametrizedOvercategories.face I 1 ≫ h' = p₁ ≫ toPoint)
      (g : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀)
      (g'' : simplicialOvercategory (CocartesianParametrizedOvercategories.face I 1 ≫ h') ⟶
        simplicialOvercategory (CocartesianParametrizedOvercategories.face I 0 ≫ h')),
      IsAdjointTransformation initialSection toPoint h h' ∧
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryPostcomp p₀ initialSection ≫
          eqToHom (congrArg simplicialOvercategory h_source.symm) ≫
          sliceChange h ≫ eqToHom (congrArg simplicialOvercategory h_target)) g ∧
      IsQuasicategoryLeftAdjoint (sliceChange h') g'' ∧
      AreHomotopic g
        (simplicialOvercategoryPostcomp p₁ toPoint ≫
          eqToHom (congrArg simplicialOvercategory h₁'.symm) ≫
          g'' ≫ eqToHom (congrArg simplicialOvercategory h₀')) :=
  exists_diagramSliceAdjunction initialSectionAdjoint exists_pointLimit exists_pointLimit
    p₀ p₁ h h_source h_target

example :
    ∃ (h' : I ⊗ Δ[1] ⟶ Point)
      (h₀' : CocartesianParametrizedOvercategories.face I 0 ≫ h' = p₀)
      (h₁' : CocartesianParametrizedOvercategories.face I 1 ≫ h' = p₁ ≫ toPoint)
      (g : fatOvercategory p₁ ⟶ fatOvercategory p₀)
      (g'' : fatOvercategory (CocartesianParametrizedOvercategories.face I 1 ≫ h') ⟶
        fatOvercategory (CocartesianParametrizedOvercategories.face I 0 ≫ h')),
      IsAdjointTransformation initialSection toPoint h h' ∧
      IsQuasicategoryLeftAdjoint
        (fatOvercategoryChange p₀ (𝟙 I) initialSection ((Category.id_comp _).trans h_source.symm) ≫
          fatSliceChange h ≫ eqToHom (congrArg fatOvercategory h_target)) g ∧
      IsQuasicategoryLeftAdjoint (fatSliceChange h') g'' ∧
      AreHomotopic g
        (fatOvercategoryChange p₁ (𝟙 I) toPoint ((Category.id_comp _).trans h₁'.symm) ≫
          g'' ≫ eqToHom (congrArg fatOvercategory h₀')) :=
  exists_fatDiagramSliceAdjunction initialSectionAdjoint exists_pointLimit exists_pointLimit
    p₀ p₁ h h_source h_target

end
