module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionCore
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter2.HornPrismRetracts
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Parametrized triangles under the completion edge

The enriched composition prism gives a fat cone under a specified edge.
Its two original restrictions are the two cylinders of the enriched family.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (cylinderToSuffixPointJoin cylinderToSuffixPointJoin_zero_comp_std)
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private def joinTriangleOrder : Fin 2 × Fin 2 →o Fin 3 where
  toFun p := if p.2 = 0 then p.1.castSucc else 2
  monotone' := by
    intro a b hab
    by_cases hb : b.2 = 0
    · have ha : a.2 = 0 := Fin.le_zero_iff.1 (hb ▸ hab.2)
      simpa only [ha, hb, ite_true, Fin.castSucc_le_castSucc_iff] using hab.1
    · change (if a.2 = 0 then a.1.castSucc else 2) ≤ (if b.2 = 0 then b.1.castSucc else 2)
      rw [ite_eq_right_iff.mpr (fun hb' ↦ (hb hb').elim)]
      exact Fin.le_last _

private def joinTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  HornPrism.retraction joinTriangleOrder

private def prismCylinder (T : SSet.{u}) : ((Δ[1] : SSet.{u}) ⊗ T) ⊗ Δ[1] ⟶ T ⊗ Δ[2] :=
  lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ joinTriangle)

abbrev lastPoint (T : SSet.{u}) : T ⟶ T ⊗ (Δ[2] : SSet.{u}) :=
  lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 2))

private theorem prismCylinder_zero (T : SSet.{u}) :
    SSet.ι₀ ≫ prismCylinder T =
      (β_ (Δ[1] : SSet.{u}) T).hom ≫ (T ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  apply Prod.ext
  · rfl
  · apply stdSimplex.ext
    intro i
    change joinTriangleOrder (p.1 i, 0) =
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom (p.1 i)
    generalize p.1 i = k
    fin_cases k <;> rfl

private theorem prismCylinder_one (T : SSet.{u}) :
    SSet.ι₁ ≫ prismCylinder T = snd (Δ[1] : SSet.{u}) T ≫ lastPoint T := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  apply Prod.ext
  · rfl
  · apply stdSimplex.ext
    intro i
    change joinTriangleOrder (p.1 i, 1) = 2
    rfl

private def atPrismVertex (i : Fin 2) (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ ((Δ[1] : SSet.{u}) ⊗ T) ⊗ Δ[1] :=
  lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (snd Δ[1] T)) (fst Δ[1] T)

private theorem atPrismVertex_prismCylinder (i : Fin 2) (T : SSet.{u}) :
    atPrismVertex i T ≫ prismCylinder T =
      (β_ (Δ[1] : SSet.{u}) T).hom ≫ (T ◁ stdSimplex.δ i.rev.castSucc) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  apply Prod.ext
  · rfl
  · apply stdSimplex.ext
    intro j
    change joinTriangleOrder (i, p.1 j) = (SimplexCategory.δ i.rev.castSucc).toOrderHom (p.1 j)
    generalize p.1 j = k
    fin_cases i <;> fin_cases k <;> rfl

/-- A prism with constant first edge and final vertex gives a fat extension
of that very edge. Its restrictions to the endpoints are the two other
faces of the same prism. -/
def prismToFatEdgeCone {T X : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ X)
    (y : X _⦋0⦌) (P : T ⊗ (Δ[2] : SSet.{u}) ⟶ X)
    (h₀ : (T ◁ stdSimplex.δ (2 : Fin 3)) ≫ P = snd T Δ[1] ≫ a)
    (h₁ : lastPoint T ≫ P = SSet.const y) :
    fatJoin (Δ[1] : SSet.{u}) T ⟶ X :=
  fatJoin.desc a (prismCylinder T ≫ P) (SSet.const y)
    (by rw [← Category.assoc, prismCylinder_zero, Category.assoc, h₀, braiding_hom_snd_assoc])
    (by rw [← Category.assoc, prismCylinder_one, Category.assoc, h₁])

@[reassoc (attr := simp)]
theorem prismToFatEdgeCone_base {T X : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ X)
    (y : X _⦋0⦌) (P : T ⊗ (Δ[2] : SSet.{u}) ⟶ X) (h₀) (h₁) :
    fatJoinInl Δ[1] T ≫ prismToFatEdgeCone a y P h₀ h₁ = a :=
  fatJoin.inl_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem prismToFatEdgeCone_target {T X : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ X)
    (y : X _⦋0⦌) (P : T ⊗ (Δ[2] : SSet.{u}) ⟶ X) (h₀) (h₁) :
    fatJoinInr Δ[1] T ≫ prismToFatEdgeCone a y P h₀ h₁ = SSet.const y :=
  fatJoin.inr_desc _ _ _ _ _

@[reassoc]
theorem prismToFatEdgeCone_restrict {T X : SSet.{u}} (i : Fin 2)
    (a : (Δ[1] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) (P : T ⊗ (Δ[2] : SSet.{u}) ⟶ X)
    (h₀) (h₁) :
    fatEdgeCylinder i T ≫ prismToFatEdgeCone a y P h₀ h₁ =
      (β_ (Δ[1] : SSet.{u}) T).hom ≫ (T ◁ stdSimplex.δ i.rev.castSucc) ≫ P := by
  have h : fatEdgeCylinder i T = atPrismVertex i T ≫ fatJoinCylinder Δ[1] T := by
    with_unfolding_all rfl
  rw [h, Category.assoc, prismToFatEdgeCone, fatJoin.cylinder_desc, ← Category.assoc,
    atPrismVertex_prismCylinder, Category.assoc]


set_option backward.isDefEq.respectTransparency false in
private theorem constCoherentHomCylinder_point {C : SmallSimplicialCategory.{u}}
    {A B : C} (e : CoherentNerveEdge A B) :
    ((SSet.const (coherentNerveEdgeEquiv A B e) : (Δ[0] : SSet.{u}) ⟶ _) ▷ Δ[1]) ≫
      coherentHomCylinder A B = snd Δ[0] Δ[1] ≫ e.val := by
  let k : (Δ[0] : SSet.{u}) ⟶ (A ⟶[SSet.{u}] B) :=
    SSet.const (coherentNerveEdgeEquiv A B e)
  let a := (coherentNerveVertexEquiv C).symm A
  let b := (coherentNerveVertexEquiv C).symm B
  let f := k ≫ coherentHomToRightMapping A B
  change (k ▷ Δ[1]) ≫ coherentHomCylinder A B = _
  rw [coherentHomCylinder, ← cylinderFamilyPrism_precomp, ← Category.assoc,
    cylinderFamilyPrism, rightMappingSpaceCylinderInclusion_computation]
  have h : cylinderToSuffixPointJoin.{u} 0 =
      fst (Δ[1] : SSet.{u}) Δ[0] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, cylinderToSuffixPointJoin_zero_comp_std]
  rw [h, Category.assoc, braiding_hom_fst_assoc]
  exact congrArg (snd (Δ[0] : SSet.{u}) Δ[1] ≫ ·) (canonicalRightEdge e)

/-- On a constant family of enriched arrows, the canonical cylinder is
the projection to the very same edge in the coherent nerve. -/
theorem constCoherentHomCylinder {T : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    {A B : C} (e : CoherentNerveEdge A B) :
    ((SSet.const (coherentNerveEdgeEquiv A B e) : T ⟶ _) ▷ Δ[1]) ≫
      coherentHomCylinder A B = snd T Δ[1] ≫ e.val := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from T) (coherentNerveEdgeEquiv A B e),
    comp_whiskerRight_assoc, constCoherentHomCylinder_point, whiskerRight_snd_assoc]

/-- The concrete cylinder of a repeated fixed enriched point is its
original edge after forgetting the family parameter. -/
theorem fixedHomPointCylinder {T : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    {A B : C} (f : 𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] B)) :
    ((CartesianMonoidalCategory.toUnit T ≫ f) ▷ Δ[1]) ≫ coherentHomCylinder A B =
      snd T Δ[1] ≫ (coherentNerveEdgeOfPoint f).val := by
  let z := SSet.unitHomEquiv _ f
  have hh : CartesianMonoidalCategory.toUnit T ≫ f = SSet.const z := by
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u}))
    have he : e.hom ≫ f = (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      change f.app (op ⦋0⦌) (SSet.yonedaEquiv e.hom) = f.app (op ⦋0⦌) PUnit.unit
      congr 1
    have ht : CartesianMonoidalCategory.toUnit T = stdSimplex.isTerminalObj₀.from T ≫ e.hom :=
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    rw [ht, Category.assoc, he, SSet.comp_const]
  rw [hh]
  have h := constCoherentHomCylinder (T := T) (coherentNerveEdgeOfPoint f)
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply] at h
  rw [coherentNerveEdgeOfPoint_eq]
  exact h


set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original completion edge has a fat family of cones given by each
enriched family of maps out of its target. The source cylinder is its
actual enriched precomposition. -/
theorem exists_fatCompletionEdgeFamily {C D E : SmallQuasicategory.{u}}
    (F : C.val ⟶ D.val) {T : SSet.{u+1}} (g : T ⟶ (D ⟶[SSet.{u+1}] E)) :
    ∃ v : fatJoin (Δ[1] : SSet.{u+1}) T ⟶ catInfinity.{u},
      fatJoinInl Δ[1] T ≫ v = ((catInfinity.edgeEquiv C D).symm F).val ∧
      fatJoinInr Δ[1] T ≫ v = SSet.const (catInfinity.vertexEquiv.symm E) ∧
      fatEdgeCylinder 0 T ≫ v =
        (β_ (Δ[1] : SSet.{u+1}) T).hom ≫
          ((g ≫ precompCatInfinityHom F) ▷ Δ[1]) ≫ coherentHomCylinder (C := catInfinitySimplicial.{u}) C E ∧
      fatEdgeCylinder 1 T ≫ v =
        (β_ (Δ[1] : SSet.{u+1}) T).hom ≫ (g ▷ Δ[1]) ≫ coherentHomCylinder (C := catInfinitySimplicial.{u}) D E := by
  let α := (λ_ T).inv
  let f := catInfinity.homPointEquiv C D F
  let R := coherentCompositionPrism (C := catInfinitySimplicial.{u}) f g
  let P := (α ▷ (Δ[2] : SSet.{u+1})) ≫ R
  have hαL : α ≫ fst (𝟙_ SSet.{u+1}) T = CartesianMonoidalCategory.toUnit T :=
    leftUnitor_inv_fst T
  have hαR : α ≫ snd (𝟙_ SSet.{u+1}) T = 𝟙 T :=
    leftUnitor_inv_snd T
  have hface (i : Fin 3) : (T ◁ stdSimplex.δ i) ≫ P =
      (α ▷ (Δ[1] : SSet.{u+1})) ≫ (((𝟙_ SSet.{u+1}) ⊗ T) ◁ stdSimplex.δ i) ≫ R := by
    dsimp only [P]
    rw [← Category.assoc, whisker_exchange, Category.assoc]
  have hFirst : (T ◁ stdSimplex.δ (2 : Fin 3)) ≫ P =
      snd T Δ[1] ≫ ((catInfinity.edgeEquiv C D).symm F).val := by
    rw [hface, coherentCompositionPrism_first, ← comp_whiskerRight_assoc,
      ← Category.assoc α, hαL]
    have he : (coherentNerveEdgeOfPoint (C := catInfinitySimplicial.{u}) f).val =
        ((catInfinity.edgeEquiv C D).symm F).val := by
      simp only [coherentNerveEdgeOfPoint_eq, catInfinity.edgeEquiv, catInfinity.homVertexEquiv,
        Equiv.symm_trans_apply, Equiv.symm_symm, f]
    exact (fixedHomPointCylinder (T := T) (C := catInfinitySimplicial.{u}) f).trans
      (congrArg (snd T Δ[1] ≫ ·) he)
  have hSecond : (T ◁ stdSimplex.δ (0 : Fin 3)) ≫ P =
      (g ▷ Δ[1]) ≫ coherentHomCylinder (C := catInfinitySimplicial.{u}) D E := by
    rw [hface, coherentCompositionPrism_second, ← comp_whiskerRight_assoc,
      ← Category.assoc α, hαR, Category.id_comp]
  have hComp : α ≫ (f ⊗ₘ g) ≫ eComp SSet.{u+1} C D E = g ≫ precompCatInfinityHom F := by
    unfold precompCatInfinityHom
    have hh : α ≫ (𝟙_ SSet.{u+1} ◁ g) = g ≫ (λ_ (D ⟶[SSet.{u+1}] E)).inv :=
      (MonoidalCategory.leftUnitor_inv_naturality g).symm
    rw [tensorHom_def'_assoc, ← Category.assoc α, hh, Category.assoc]
  have hLong : (T ◁ stdSimplex.δ (1 : Fin 3)) ≫ P =
      ((g ≫ precompCatInfinityHom F) ▷ Δ[1]) ≫ coherentHomCylinder (C := catInfinitySimplicial.{u}) C E := by
    rw [hface, coherentCompositionPrism_long, ← comp_whiskerRight_assoc, hComp]
  have hPoint : lastPoint T =
      SSet.ι₁ ≫ (T ◁ stdSimplex.δ (0 : Fin 3)) := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro x
    rfl
  have hUpper : SSet.ι₁ ≫ (g ▷ (Δ[1] : SSet.{u+1})) = g ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
  have hEnd : SSet.ι₁ ≫ coherentHomCylinder (C := catInfinitySimplicial.{u}) D E =
      SSet.const (catInfinity.vertexEquiv.symm E) :=
    coherentHomCylinder_one (C := catInfinitySimplicial.{u}) D E
  have hLast : lastPoint T ≫ P = SSet.const (catInfinity.vertexEquiv.symm E) := by
    rw [hPoint, Category.assoc, hSecond, ← Category.assoc, hUpper, Category.assoc,
      hEnd, SSet.comp_const]
  let v := prismToFatEdgeCone ((catInfinity.edgeEquiv C D).symm F).val
    (catInfinity.vertexEquiv.symm E) P hFirst hLast
  refine ⟨v, prismToFatEdgeCone_base _ _ _ _ _, prismToFatEdgeCone_target _ _ _ _ _, ?_, ?_⟩
  · dsimp only [v]
    rw [prismToFatEdgeCone_restrict, show (0 : Fin 2).rev.castSucc = (1 : Fin 3) from rfl, hLong]
  · dsimp only [v]
    rw [prismToFatEdgeCone_restrict, show (1 : Fin 2).rev.castSucc = (0 : Fin 3) from rfl, hSecond]

end
end HigherToposTheory.FiniteLimitColimit
