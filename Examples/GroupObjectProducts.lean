module

import HigherToposTheory.Chapter7.GroupObjectProducts

/-!
# Witnesses and counterexamples for HTT 7.2.2.4–7.2.2.6

1. **Positive witness (HTT Proposition 7.2.2.4 & Corollary 7.2.2.5)**:
   On the terminal quasicategory `Δ[0]`, the constant simplicial object at the unique vertex `0`
   is a group object (`isGroupObject_const_deltaZero`), verified directly through the product
   characterization `isGroupObject_iff_isFinal_and_isProductDiagram`, and the identity functor
   `𝟙 Δ[0]` preserves finite products and induces `groupObjectsMap`.
2. **Sharpness control for HTT Proposition 7.2.2.4 (finality of `U₀` is necessary)**:
   In the discrete two-point quasicategory `Δ[0] ⨿ Δ[0]`, the constant simplicial object at the
   left vertex is NOT a group object because its degree-`0` vertex is not final (there is no edge
   from the right vertex to the left vertex).
3. **Sharpness counterexample for HTT Corollary 7.2.2.6 (stability under finite products is
   necessary)**:
   In the arrow quasicategory `Δ[1]` (`0 → 1`), the full subcategory `Y = {0}` spanned by vertex
   `0` is not stable under empty products (`1 ∉ Y`). The constant simplicial object at `0` is a
   group object of `Y` (`0` is final in `Y`), yet its image in `Δ[1]` is NOT a group object of
   `Δ[1]` because `0` is not final in `Δ[1]` (there is no edge `1 → 0`).
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.GroupObjectProducts
open LeanFormalizations.Quasicategories (IsFinal simplicialJoin)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.GroupObjectProducts

noncomputable section

private theorem isFinal_deltaZero :
    IsFinal (Δ[0] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) := by
  intro n f hf
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem isLimitDiagram_deltaZero {K : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (Δ[0] : SSet.{u})) :
    IsLimitDiagram q := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  have hSub : ∀ (A : SSet.{u}) (u v : A ⟶ simplicialOvercategory p), u = v := fun A u v ↦
    (simplicialOvercategoryHomEquiv p A).injective
      (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
  intro n f hf
  exact ⟨(simplicialOvercategoryHomEquiv p Δ[n + 1]).symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
    hSub _ _ _⟩

/-- Positive witness for HTT Proposition 7.2.2.4: the constant simplicial object in `Δ[0]`
satisfies the product characterization and is therefore a group object. -/
theorem isGroupObject_const_deltaZero :
    IsGroupObject (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      SimplicialObjectIn (Δ[0] : SSet.{u})) := by
  rw [isGroupObject_iff_isFinal_and_isProductDiagram]
  refine ⟨?_, fun n S T s _ h ↦ isLimitDiagram_deltaZero _⟩
  have hv : SSet.yonedaEquiv
      (SimplicialObjectIn.degree
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : SimplicialObjectIn (Δ[0] : SSet.{u})) 0) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [hv]
  exact isFinal_deltaZero

/-- Positive witness for HTT Corollary 7.2.2.5: the identity functor on `Δ[0]` preserves finite
products and carries `isGroupObject_const_deltaZero` to a group object. -/
theorem preservesFiniteProducts_id_deltaZero :
    PreservesFiniteProducts (𝟙 (Δ[0] : SSet.{u})) :=
  fun _ _ _ _ ↦ isLimitDiagram_deltaZero _

theorem isGroupObject_comp_id_deltaZero :
    IsGroupObject ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      SimplicialObjectIn (Δ[0] : SSet.{u})) ≫ 𝟙 (Δ[0] : SSet.{u})) :=
  IsGroupObject.comp_of_preservesFiniteProducts preservesFiniteProducts_id_deltaZero
    isGroupObject_const_deltaZero

/-- Sharpness control for HTT Proposition 7.2.2.4: in `Δ[0] ⨿ Δ[0]`, the constant simplicial
object at `coprod.inl` fails to be a group object because its degree-`0` vertex is not final. -/
theorem not_isGroupObject_const_coprod_inl :
    ¬ IsGroupObject (SSet.const ((coprod.inl : (Δ[0] : SSet.{u}) ⟶
        (Δ[0] : SSet.{u}) ⨿ Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
      SimplicialObjectIn ((Δ[0] : SSet.{u}) ⨿ Δ[0])) := by
  intro hGrp
  have hFin := (isGroupObject_iff_isFinal_and_isProductDiagram _).1 hGrp |>.1
  have hDeg : SSet.yonedaEquiv
      (SimplicialObjectIn.degree
        (SSet.const ((coprod.inl : (Δ[0] : SSet.{u}) ⟶
            (Δ[0] : SSet.{u}) ⨿ Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
          SimplicialObjectIn ((Δ[0] : SSet.{u}) ⨿ Δ[0])) 0) =
      (coprod.inl : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) := by
    rw [SimplicialObjectIn.yonedaEquiv_degree]
    change (((Δ[0] : SSet.{u}) ⨿ Δ[0]).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) _ = _
    have hId : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [hId, op_id, CategoryTheory.Functor.map_id]; rfl
  rw [hDeg] at hFin
  let vR : ((Δ[0] : SSet.{u}) ⨿ Δ[0]) _⦋0⦌ :=
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨e, he₁, he₀⟩ := hFin.exists_hom vR
  let splitL : (Δ[0] : SSet.{u}) ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) :=
    { app := fun _ ↦ ↾fun _ ↦ ULift.up false
      naturality := fun _ _ _ ↦ rfl }
  let splitR : (Δ[0] : SSet.{u}) ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) :=
    { app := fun _ ↦ ↾fun _ ↦ ULift.up true
      naturality := fun _ _ _ ↦ rfl }
  let split : ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶
      ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) :=
    coprod.desc splitL splitR
  have hEq : split.app (op ⦋0⦌) (((Δ[0] : SSet.{u}) ⨿ Δ[0]).δ 1 e) =
      split.app (op ⦋0⦌) (((Δ[0] : SSet.{u}) ⨿ Δ[0]).δ 0 e) := by
    have ha := ConcreteCategory.congr_hom (split.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
    have hb := ConcreteCategory.congr_hom (split.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
    exact ha.trans hb.symm
  rw [he₁, he₀] at hEq
  have hL : split.app (op ⦋0⦌)
      ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = ULift.up false :=
    congrArg (fun (η : (Δ[0] : SSet.{u}) ⟶ _) ↦ η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (coprod.inl_desc splitL splitR)
  have hR : split.app (op ⦋0⦌) vR = ULift.up true :=
    congrArg (fun (η : (Δ[0] : SSet.{u}) ⟶ _) ↦ η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (coprod.inr_desc splitL splitR)
  rw [hR, hL] at hEq
  exact absurd (congrArg ULift.down hEq) (by decide)

/-- The object property on `Δ[1]` selecting only vertex `0` (not stable under empty products,
since `1` is final in `Δ[1]`). -/
private def onlyZeroProp : ObjectProperty (Δ[1] : SSet.{u}).HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = stdSimplex.obj₀Equiv.symm 0

private def zeroInSub : (fullSubcategory (Δ[1] : SSet.{u}) onlyZeroProp : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0,
    (mem_fullSubcategory_obj_zero onlyZeroProp _).2 rfl⟩

/-- Sharpness counterexample for HTT Corollary 7.2.2.6: the full subcategory `{0} ⊆ Δ[1]` is NOT
stable under finite (empty) products. The constant simplicial object at `0` IS a group object of
`{0}`, yet its image in `Δ[1]` is NOT a group object of `Δ[1]`. -/
theorem groupObject_in_unstable_fullSubcategory_not_in_ambient :
    IsGroupObject (SSet.const (zeroInSub.{u}) :
      SimplicialObjectIn (fullSubcategory (Δ[1] : SSet.{u}) onlyZeroProp : SSet.{u})) ∧
    ¬ IsGroupObject ((SSet.const (zeroInSub.{u}) :
      SimplicialObjectIn (fullSubcategory (Δ[1] : SSet.{u}) onlyZeroProp : SSet.{u})) ≫
      (fullSubcategory (Δ[1] : SSet.{u}) onlyZeroProp).ι) := by
  let Y := (fullSubcategory (Δ[1] : SSet.{u}) onlyZeroProp : SSet.{u})
  have hSubUnique : ∀ (n : SimplexCategoryᵒᵖ) (x y : Y.obj n), x = y := by
    intro n x y
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext i
    have hx : (stdSimplex.objEquiv x.val).toOrderHom i = 0 := by
      have hmem := x.property
      have h0 : ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop i).op) x.val =
          stdSimplex.obj₀Equiv.symm 0 := by
        have hv := (mem_fullSubcategory_obj_zero onlyZeroProp _).1
          (Y.map (SimplexCategory.const ⦋0⦌ n.unop i).op x).property
        exact hv
      have h1 := congrArg (fun u ↦ (stdSimplex.objEquiv u).toOrderHom 0) h0
      exact h1
    have hy : (stdSimplex.objEquiv y.val).toOrderHom i = 0 := by
      have h0 : ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop i).op) y.val =
          stdSimplex.obj₀Equiv.symm 0 := by
        have hv := (mem_fullSubcategory_obj_zero onlyZeroProp _).1
          (Y.map (SimplexCategory.const ⦋0⦌ n.unop i).op y).property
        exact hv
      have h1 := congrArg (fun u ↦ (stdSimplex.objEquiv u).toOrderHom 0) h0
      exact h1
    exact congrArg Fin.val (hx.trans hy.symm)
  have hIsoY : Y ≅ (Δ[0] : SSet.{u}) :=
    { hom := stdSimplex.isTerminalObj₀.from Y
      inv := SSet.const zeroInSub.{u}
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
        exact hSubUnique n _ _
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  constructor
  · have : Y.Quasicategory :=
      ⟨fun _ _ _ _ _ ↦ ⟨SSet.const zeroInSub.{u}, by
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        exact hSubUnique m _ _⟩⟩
    have hEq : (SSet.const zeroInSub.{u} : SimplicialObjectIn Y) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : SimplicialObjectIn (Δ[0] : SSet.{u})) ≫
          hIsoY.inv := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
      exact hSubUnique n _ _
    rw [hEq]
    exact (isGroupObject_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso hIsoY.inv) _).2
      isGroupObject_const_deltaZero
  · intro hGrp
    have hFin := (isGroupObject_iff_isFinal_and_isProductDiagram _).1 hGrp |>.1
    have hDeg : SSet.yonedaEquiv
        (SimplicialObjectIn.degree
          ((SSet.const zeroInSub.{u} : SimplicialObjectIn Y) ≫
            (fullSubcategory (Δ[1] : SSet.{u}) onlyZeroProp).ι) 0) =
        stdSimplex.obj₀Equiv.symm 0 := by
      rw [SimplicialObjectIn.yonedaEquiv_degree]
      change ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op)
        (stdSimplex.obj₀Equiv.symm 0) = _
      have hId : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      rw [hId, op_id, CategoryTheory.Functor.map_id]; rfl
    rw [hDeg] at hFin
    obtain ⟨e, he₁, he₀⟩ := hFin.exists_hom (stdSimplex.obj₀Equiv.symm 1)
    have hmono := (stdSimplex.objEquiv e).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    have h0 : (stdSimplex.objEquiv e).toOrderHom 0 = 1 := by
      have := congrArg (fun u ↦ (stdSimplex.objEquiv u).toOrderHom 0) he₁
      exact this
    have h1 : (stdSimplex.objEquiv e).toOrderHom 1 = 0 := by
      have := congrArg (fun u ↦ (stdSimplex.objEquiv u).toOrderHom 0) he₀
      exact this
    rw [h0, h1] at hmono
    exact absurd hmono (by decide)

end

end HigherToposTheory.Examples.GroupObjectProducts
