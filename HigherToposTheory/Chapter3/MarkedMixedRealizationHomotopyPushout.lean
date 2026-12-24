module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationWeakEquivalence
public import HigherToposTheory.Chapter3.MarkedHomotopyPushoutPreservation
import all HigherToposTheory.Chapter3.ContravariantKanSliceComparison

public section

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {P : SSet.{u} ⥤ MarkedSSet.{u}} {Q : MarkedSSet.{u} ⥤ SSet.{u}}
  [ModelCategory MarkedSSet.{u}]
  (adj : P ⊣ Q)
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u})
  (hP : ∀ n : ℕ, cofibrations (P.map (SSet.boundary n).ι))

private abbrev R := mixedMarkedRealization (stdSimplex ⋙ P)

variable {X Y Z M : SimplicialObject SSet.{u}} {f : X ⟶ Y} {g : X ⟶ Z}
  {l : Y ⟶ M} {r : Z ⟶ M} (sq : CommSq f g l r)

private abbrev degreeSquare (d : SimplexCategoryᵒᵖ) :=
  ((CategoryTheory.evaluation _ SSet.{u}).obj d).map_commSq sq

/-- The original square is a Kan homotopy pushout at every row. -/
def RowwiseKanHomotopyPushout : Prop := by
  letI := kanQuillenModel.{u}
  exact ∀ d, IsHomotopyPushout (degreeSquare sq d)

private def doubleCylinderComparison :
    pushout (rowwiseMappingCylinderIn f) (rowwiseMappingCylinderIn g) ⟶ M :=
  pushout.desc (rowwiseMappingCylinderOut f ≫ l) (rowwiseMappingCylinderOut g ≫ r)
    (by rw [rowwiseMappingCylinderIn_out_assoc, rowwiseMappingCylinderIn_out_assoc, sq.w])

omit [ModelCategory MarkedSSet] in
private theorem geometricWeakEquivalences_doubleCylinderComparison
    (hsq : RowwiseKanHomotopyPushout sq)
    (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences ((doubleCylinderComparison sq).app d) := by
  let := kanQuillenModel.{u}
  let E := (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj d
  let i := rowwiseMappingCylinderIn f
  let j := rowwiseMappingCylinderIn g
  let p := rowwiseMappingCylinderOut f
  let q := rowwiseMappingCylinderOut g
  let c := doubleCylinderComparison sq
  have hh : ∀ {A B : SimplicialObject SSet.{u}} (a : A ⟶ B),
      WeakEquivalence (E.map (rowwiseMappingCylinderOut a)) := by
    intro A B a
    let b := (rowwiseMappingCylinderTarget a).app d
    have hb := ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyneExtensions_rowwiseMappingCylinderTarget a d)).2
    let : WeakEquivalence b := (weakEquivalence_iff _).2 hb
    exact weakEquivalence_of_precomp_of_fac (fg := 𝟙 _) (NatTrans.congr_app (rowwiseMappingCylinderTarget_out a) d)
  let : IsCofibrant (E.obj X) := by
    apply (isCofibrant_iff_of_isInitial (initial.to (E.obj X)) initialIsInitial).2
    apply (cofibration_iff _).2
    rw [modelCategoryQuillen.cofibrations_eq]
    exact initialIsInitial.mono_from _
  let : Cofibration (E.map i) := by
    apply (cofibration_iff _).2
    rw [modelCategoryQuillen.cofibrations_eq]
    exact mono_rowwiseMappingCylinderIn_app f d
  let : Cofibration (E.map j) := by
    apply (cofibration_iff _).2
    rw [modelCategoryQuillen.cofibrations_eq]
    exact mono_rowwiseMappingCylinderIn_app g d
  let : WeakEquivalence (E.map p) := hh f
  let : WeakEquivalence (E.map q) := hh g
  let po := (IsPushout.of_hasPushout i j).map E
  have w₀ : E.map i ≫ E.map p = 𝟙 _ ≫ E.map f := by
    rw [Category.id_comp, ← E.map_comp, rowwiseMappingCylinderIn_out]
  have w₁ : E.map j ≫ E.map q = 𝟙 _ ≫ E.map g := by
    rw [Category.id_comp, ← E.map_comp, rowwiseMappingCylinderIn_out]
  have h₀ : E.map (pushout.inl i j) ≫ E.map c = E.map p ≫ E.map l := by
    rw [← E.map_comp, ← E.map_comp]
    exact congrArg E.map (pushout.inl_desc _ _ _)
  have h₁ : E.map (pushout.inr i j) ≫ E.map c = E.map q ≫ E.map r := by
    rw [← E.map_comp, ← E.map_comp]
    exact congrArg E.map (pushout.inr_desc _ _ _)
  have hc : WeakEquivalence (E.map c) :=
    weakEquivalence_of_isPushout_comparison po (degreeSquare sq d) (hsq d) w₀ w₁ h₀ h₁
  exact (weakEquivalence_iff _).1 hc

include adj hC hW hP in
/-- The weighted marked realization carries every rowwise Kan
homotopy-pushout square to an absolute Cartesian homotopy pushout. -/
theorem mixedMarkedRealization_isHomotopyPushout
    (hsq : RowwiseKanHomotopyPushout sq) :
    IsHomotopyPushout ((mixedMarkedRealization (stdSimplex ⋙ P)).map_commSq sq) := by
  let T := R (P := P)
  let : T.IsLeftAdjoint := (mixedMarkedRealizationAdjunction (stdSimplex ⋙ P)).isLeftAdjoint
  let i := rowwiseMappingCylinderIn f
  let j := rowwiseMappingCylinderIn g
  let p := rowwiseMappingCylinderOut f
  let q := rowwiseMappingCylinderOut g
  let c := doubleCylinderComparison sq
  let : Cofibration (T.map i) := mixedMarkedRealization_cofibration adj hC hP
    (fun n ↦ mono_rowwiseMappingCylinderIn_app f (op ⦋n⦌))
  let : Cofibration (T.map j) := mixedMarkedRealization_cofibration adj hC hP
    (fun n ↦ mono_rowwiseMappingCylinderIn_app g (op ⦋n⦌))
  let : WeakEquivalence (T.map p) := by
    have h := mixedMarkedRealization_trivialCofibration adj hC hW hP
      (fun n ↦ anodyneExtensions_rowwiseMappingCylinderTarget f (op ⦋n⦌))
    let : WeakEquivalence (T.map (rowwiseMappingCylinderTarget f)) := (mem_trivialCofibrations_iff _).1 h |>.2
    exact weakEquivalence_of_precomp_of_fac (fg := 𝟙 _) (by
      rw [← T.map_comp, rowwiseMappingCylinderTarget_out, T.map_id])
  let : WeakEquivalence (T.map q) := by
    have h := mixedMarkedRealization_trivialCofibration adj hC hW hP
      (fun n ↦ anodyneExtensions_rowwiseMappingCylinderTarget g (op ⦋n⦌))
    let : WeakEquivalence (T.map (rowwiseMappingCylinderTarget g)) := (mem_trivialCofibrations_iff _).1 h |>.2
    exact weakEquivalence_of_precomp_of_fac (fg := 𝟙 _) (by
      rw [← T.map_comp, rowwiseMappingCylinderTarget_out, T.map_id])
  let : IsCofibrant (T.obj X) := by
    apply (isCofibrant_iff_of_isInitial (initial.to (T.obj X)) initialIsInitial).2
    apply (cofibration_iff _).2
    rw [hC]
    let : MarkedSSet.forget.{u}.IsLeftAdjoint := sharpAdjunction.isLeftAdjoint
    exact (initialIsInitial.isInitialObj MarkedSSet.forget).mono_from _
  let t : CofibrantSpanResolution (T.map f) (T.map g) := {
    apex := T.obj X
    left := T.obj (rowwiseMappingCylinder f)
    right := T.obj (rowwiseMappingCylinder g)
    i := T.map i
    j := T.map j
    π := 𝟙 _
    π₀ := T.map p
    π₁ := T.map q
    i_π₀ := by rw [Category.id_comp, ← T.map_comp, rowwiseMappingCylinderIn_out]
    j_π₁ := by rw [Category.id_comp, ← T.map_comp, rowwiseMappingCylinderIn_out]
    cofibrant_apex := inferInstance
    cofibration_i := inferInstance
    cofibration_j := inferInstance
    weakEquivalence_π := inferInstance
    weakEquivalence_π₀ := inferInstance
    weakEquivalence_π₁ := inferInstance }
  let u := (IsPushout.of_hasPushout i j).map T
  let e := u.isoPushout
  have hu : e.hom ≫ t.comparison (T.map_commSq sq) = T.map c := by
    apply u.hom_ext
    · rw [← Category.assoc, u.inl_isoPushout_hom]
      change pushout.inl t.i t.j ≫ t.comparison (T.map_commSq sq) = T.map (pushout.inl i j) ≫ T.map c
      rw [CofibrantSpanResolution.inl_comparison]
      change T.map p ≫ T.map l = T.map (pushout.inl i j) ≫ T.map c
      rw [← T.map_comp, ← T.map_comp]
      exact congrArg T.map (pushout.inl_desc _ _ _).symm
    · rw [← Category.assoc, u.inr_isoPushout_hom]
      change pushout.inr t.i t.j ≫ t.comparison (T.map_commSq sq) = T.map (pushout.inr i j) ≫ T.map c
      rw [CofibrantSpanResolution.inr_comparison]
      change T.map q ≫ T.map r = T.map (pushout.inr i j) ≫ T.map c
      rw [← T.map_comp, ← T.map_comp]
      exact congrArg T.map (pushout.inr_desc _ _ _).symm
  let : WeakEquivalence (T.map c) := mixedMarkedRealization_weakEquivalence adj hC hW hP
    (geometricWeakEquivalences_doubleCylinderComparison sq hsq)
  exact (isHomotopyPushout_iff _ t).2 (weakEquivalence_of_precomp_of_fac hu)

end

end HigherToposTheory.MarkedSSet
