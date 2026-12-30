module

public import HigherToposTheory.Chapter6.SphereCotensorGroupObjects
import HigherToposTheory.Foundations.NaturalMonoidStructures
import all HigherToposTheory.Chapter6.ConstantConeMappingSets
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits

/-!
# Functors and the group structure on the sphere cotensor

For an object `x` of `C` the evaluation `x ^ Sⁿ⁺¹ ⟶ x` is a group object of the homotopy category of
the slice over `x` (`sphereEvaluationGrpObj`). Its multiplication is that of the groups
`πₙ₊₁(Map(y, x), d)`. Let `F : C ⟶ D` be a functor for which the image of the limit cone `q` of
`x ^ Sⁿ⁺¹` is a limit cone.

- `pointSliceMap_cotensorEvaluation`: the functor of slices takes `x ^ Sⁿ⁺¹ ⟶ x` to
  `(F x) ^ Sⁿ⁺¹ ⟶ F x`.
- `sliceObjectMapsMap`, `map_sphereEvaluationHom`: the map of spaces of morphisms given by `F`, and
  its compatibility with the description of maps to `x ^ Sⁿ⁺¹` by homotopy groups.
- `map_mul_cotensorEvaluation`: the functor of slices is compatible with the multiplications.
- `exists_iso_cotensorEvaluation`: the group object does not depend on the limit cone.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}} (F : C ⟶ D)

section

variable {S T : SSet.{u}} {x : C _⦋0⦌}

private theorem homEquiv_fiberChange {a : T ⟶ C} {a' : T ⟶ D} (h : 𝟙 T ≫ a ≫ F = a')
    (g : S ⟶ coconesTo x a) :
    (simplicialUndercategoryFiberHomEquiv a' (SSet.const (F.app (op ⦋0⦌) x)) S
      (g ≫ simplicialUndercategoryFiberChange a (𝟙 T) F h (SSet.const x)
        (SSet.const_comp _ _))).1 = (simplicialUndercategoryFiberHomEquiv a _ S g).1 ≫ F := by
  change (simplicialUndercategoryHomEquiv a' S
    ((g ≫ _) ≫ pullback.fst (simplicialUndercategoryProjection a') _)).val = _
  rw [Category.assoc, simplicialUndercategoryFiberChange_fst, ← Category.assoc,
    simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rfl

/-- The functor of slices over constant diagrams. -/
private abbrev constSliceMap (S : SSet.{u}) (x : C _⦋0⦌) :
    constSlice x S ⟶ constSlice (F.app (op ⦋0⦌) x) S :=
  simplicialOvercategoryChange (SSet.const x) (𝟙 S) F (by rw [Category.id_comp, SSet.const_comp])

private theorem constSliceMap_coneSliceVertex {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) x)) :
    (constSliceMap F S x).app (op ⦋0⦌) (coneSliceVertex q hq) = coneSliceVertex (q ≫ F) hq' := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]

private theorem constSliceMap_restrict {S' : SSet.{u}} (k : S' ⟶ S) :
    constSliceMap F S x ≫ constantSliceRestrict (F.app (op ⦋0⦌) x) k =
      constantSliceRestrict x k ≫ constSliceMap F S' x := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [homEquiv_constantSliceRestrict, simplicialOvercategoryHomEquiv_change,
    ← Category.id_comp (constSliceMap F S x), simplicialOvercategoryHomEquiv_change,
    ← Category.id_comp (constantSliceRestrict x k), homEquiv_constantSliceRestrict]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

/-- The functor of slices given by `F` takes the evaluation `x ^ S ⟶ x` at `k`, computed by the cone
`q`, to the evaluation at `k` which is computed by the image of `q`. -/
theorem pointSliceMap_cotensorEvaluation {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) x)) (k : S _⦋0⦌) :
    (pointSliceMap F x).app (op ⦋0⦌) (cotensorEvaluation q hq k) =
      cotensorEvaluation (q ≫ F) hq' k := by
  have h := (constSliceMap_coneSliceVertex F (S := (Δ[0] : SSet.{u})) (x := x)
    (q := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q)
    (by rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq, SSet.comp_const])
    (by rw [Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq',
      SSet.comp_const]))
  refine h.trans ?_
  unfold cotensorEvaluation
  congr 1

/-- The map `Map(y, x) ⟶ Map(F y, F x)` of spaces of morphisms given by the functor `F`, where `y`
is the source of the object `d : y ⟶ x` of the slice. -/
def sliceObjectMapsMap (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    sliceObjectMaps d ⟶ sliceObjectMaps ((pointSliceMap F x).app (op ⦋0⦌) d) :=
  simplicialUndercategoryFiberChange _ (𝟙 _) F (by
    rw [Category.id_comp, Category.assoc, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      pointSliceMap_projection]) (SSet.const x) (SSet.const_comp _ _)

private theorem liftVertex_comp_sliceObjectMapsMap
    {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (g : S ⟶ sliceObjectMaps d) : liftVertex (g ≫ sliceObjectMapsMap F d) =
      (constSliceMap F S x).app (op ⦋0⦌) (liftVertex g) := by
  rw [liftVertex_eq_coneSliceVertex, liftVertex_eq_coneSliceVertex, constSliceMap_coneSliceVertex]
  · congr 1
    exact homEquiv_fiberChange F _ g
  · rw [← Category.assoc, (simplicialUndercategoryFiberHomEquiv _ _ S g).2.2, SSet.comp_const,
      SSet.const_comp]

/-- The map of spaces of morphisms takes the point `d` to the point `F d`. -/
theorem sliceObjectMapsMap_point
    (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (sliceObjectMapsMap F d).app (op ⦋0⦌) (sliceObjectPoint d) = sliceObjectPoint _ := by
  apply const_injective
  apply (coconesHomEquiv _ _).injective
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (liftVertex_const_sliceObjectPoint _).symm
  have h := liftVertex_comp_sliceObjectMapsMap F
    (SSet.const (sliceObjectPoint d) : (Δ[0] : SSet.{u}) ⟶ _)
  rw [SSet.const_comp, liftVertex_const_sliceObjectPoint] at h
  exact h

end

variable [C.Quasicategory] [D.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
  {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}

/-- **Functors and maps to the cotensor.** The functor of slices takes the map `d ⟶ x ^ Sⁿ` which
belongs to `a` in `πₙ(Map(y, x), d)` to the map which belongs to the image of `a` in
`πₙ(Map(F y, F x), F d)`. -/
theorem map_sphereEvaluationHom (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) x))
    (hlim' : IsLimitDiagram (q ≫ F))
    (a : SimplicialHomotopyGroup (sliceObjectMaps d) n (sliceObjectPoint d)) :
    (mapHomotopyCategory (pointSliceMap F x)).map (sphereEvaluationHom d hq hlim a) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex n))) =
      sphereEvaluationHom ((pointSliceMap F x).app (op ⦋0⦌) d) hq' hlim'
        (SimplicialHomotopyGroup.map (sliceObjectMapsMap F d) _ (sliceObjectMapsMap_point F d)
          a) := by
  obtain ⟨g, hg, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
  obtain ⟨e⟩ := exists_edge_of_isFinal (isFinal_coneSliceVertex hlim hq) (liftVertex g)
  rw [SimplicialHomotopyGroup.map_sphereClass, sphereEvaluationHom_apply,
    sphereEvaluationHom_apply, evaluationClass, evaluationClass, finalClass_eq _ _ e,
    finalClass_eq _ _ ((e.map (constSliceMap F _ x)).ofEq
      (liftVertex_comp_sliceObjectMapsMap F g).symm (constSliceMap_coneSliceVertex F hq hq'))]
  refine Eq.trans (congrArg (· ≫ _) (congrArg (mapHomotopyCategory (pointSliceMap F x)).map
    (homMk_comp_eqToHom _ (restrict_eq_cotensorEvaluation hq _)))) ?_
  refine Eq.trans (homMk_comp_eqToHom _
    (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex n))) ?_
  refine Eq.trans ?_ (homMk_comp_eqToHom _ (restrict_eq_cotensorEvaluation hq' _)).symm
  refine congrArg homMk (Edge.ext ?_)
  exact (ConcreteCategory.congr_hom (congr_app (constSliceMap_restrict F
    (SSet.const (boundaryLastVertex n))) (op ⦋1⦌)) e.edge).symm

section GroupObject

variable [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}

/-- **Functors and the group structure on `x ^ Sⁿ⁺¹`.** Let `F : C ⟶ D` be a functor for which
`q ≫ F` is a limit cone. The functor of slices `C_{/x} ⟶ D_{/F x}` takes the product of two maps to
the group object `x ^ Sⁿ⁺¹ ⟶ x` to the product of their images. -/
theorem map_mul_cotensorEvaluation [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory]
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) x))
    (hlim' : IsLimitDiagram (q ≫ F))
    {W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
    (a b : W ⟶ HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) :
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hlim'
    letI ε := eqToHom (congrArg HomotopyCategory.mk
      (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex (n + 1))))
    (mapHomotopyCategory (pointSliceMap F x)).map (a * b) ≫ ε =
      ((mapHomotopyCategory (pointSliceMap F x)).map a ≫ ε) *
        ((mapHomotopyCategory (pointSliceMap F x)).map b ≫ ε) := by
  induction W using HomotopyCategory.rec with | mk d => ?_
  obtain ⟨a, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 a
  obtain ⟨b, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 b
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hq' hlim'
  have h := map_sphereEvaluationHom F (d := d) hq hlim hq' hlim'
  refine (congrArg (fun c ↦ (mapHomotopyCategory (pointSliceMap F x)).map c ≫ eqToHom _)
    (sphereEvaluationHom_mul hq hlim a b).symm).trans ((h (a * b)).trans ?_)
  refine ((congrArg _ (SimplicialHomotopyGroup.map_mul _ _ _ _ _)).trans
    (sphereEvaluationHom_mul hq' hlim' _ _)).trans ?_
  exact congrArg₂ (· * ·) (h a).symm (h b).symm

/-- **Independence of the limit cone.** The group objects `x ^ Sⁿ⁺¹ ⟶ x` given by two limit cones
are isomorphic. -/
theorem exists_iso_cotensorEvaluation (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) {q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hlim' : IsLimitDiagram q') :
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hlim'
    ∃ e : HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) ≅
      HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))),
      IsMonHom e.hom := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hq' hlim'
  have key {q q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
      (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hlim' : IsLimitDiagram q') :
      ∃ e : HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) ⟶
        HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))),
        ∀ {d} (a), sphereEvaluationHom d hq hlim a ≫ e = sphereEvaluationHom d hq' hlim' a := by
    obtain ⟨i, hi⟩ := (bijective_sphereEvaluationHom hq hlim).2 (𝟙 _)
    refine ⟨sphereEvaluationHom _ hq' hlim' i, fun {d} a ↦ ?_⟩
    obtain ⟨f, hf⟩ := SliceClassification.exists_homMk_eq (sphereEvaluationHom d hq hlim a)
    obtain ⟨φ, hφ, h⟩ := exists_homMk_comp_sphereEvaluationHom f
    have h₁ := h hq hlim i
    rw [hi, Category.comp_id, hf] at h₁
    rw [← hf, h, ← (bijective_sphereEvaluationHom hq hlim).1 h₁]
  obtain ⟨e, he⟩ := key hq hlim hq' hlim'
  obtain ⟨e', he'⟩ := key hq' hlim' hq hlim
  have h₁ : e ≫ e' = 𝟙 _ := by
    obtain ⟨i, hi⟩ := (bijective_sphereEvaluationHom hq hlim).2 (𝟙 _)
    rw [← Category.id_comp e, ← hi, he, he', hi]
  have h₂ : e' ≫ e = 𝟙 _ := by
    obtain ⟨i, hi⟩ := (bijective_sphereEvaluationHom hq' hlim').2 (𝟙 _)
    rw [← Category.id_comp e', ← hi, he', he, hi]
  refine ⟨⟨e, e', h₁, h₂⟩, isMonHom_of_comp_mul _ fun {W} a b ↦ ?_⟩
  induction W using HomotopyCategory.rec with | mk d => ?_
  obtain ⟨a, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 a
  obtain ⟨b, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 b
  rw [← sphereEvaluationHom_mul, he, he, he]
  exact sphereEvaluationHom_mul hq' hlim' _ _

end GroupObject

end

end HigherToposTheory
