module

public import HigherToposTheory.Chapter6.ConstantConeMappingSets
public import HigherToposTheory.Chapter4.FatUndercategoryFibres
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import HigherToposTheory.Chapter4.FatJoinSimplices
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import all HigherToposTheory.Chapter6.ConstantConeMappingSets

/-!
# Families of morphisms and the evaluation of spheres

Let `x` be an object of a quasicategory `C`, and let `d : y ⟶ x` be an object of the slice over `x`.
The maps from `d` to `x ^ Sⁿ ⟶ x` in the homotopy category of the slice are the elements of
`πₙ(Map(y, x), d)` for `n > 0` (`sphereEvaluationHom`), where `Map(y, x)` is the space of cocones
`sliceObjectMaps d`. In examples one knows another model `B` of the space of maps, together with a
family `Φ : B × Δ[1] ⟶ C` of morphisms from `y` to `x`. This file compares `πₙ(B)` with
`πₙ(Map(y, x), d)`.

- `sliceTotalSimplex s`: the `(n + 1)`-simplex of `C` with last vertex `x` given by an `n`-simplex
  `s` of the slice over `x`.
- `IsSliceFamily s b Φ`: the map `Φ : B × Δ[n + 1] ⟶ C` is a family of simplices with last vertex
  `x` and constant opposite face, whose value at the parameter `b` is `sliceTotalSimplex s`.
- `IsSliceFamily.homotopyGroupHom`: the homomorphism from `πₙ(B, b)` to `πₙ(Map(y, x), d)`, for
  `n > 0`. It is natural in the parameter space (`IsSliceFamily.homotopyGroupHom_precomp`), and
  `IsSliceFamily.bijective_homotopyGroupHom` is a criterion for bijectivity.
- `homMk_comp_sphereEvaluationHom_homotopyGroupHom`: a family of triangles through a morphism
  `f : d' ⟶ d` of the slice computes precomposition with `f` on the maps to `x ^ Sⁿ ⟶ x`.

A family over `B` gives a map from `B` to the space of cocones in its form with the other join
(`fatCoconesTo`). The map `coneCollapse` translates between the two forms.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The collapse of a prism -/

section Collapse

/-- The map `Δ[n] × Δ[1] ⟶ Δ[n + 1]` which is the inclusion of the face opposite to the last vertex
at the time `0` and is constant at the last vertex at the time `1`. -/
def coneCollapse (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app m := ↾fun z ↦ stdSimplex.objMk (n := ⦋n + 1⦌) (m := m)
    { toFun i := if (stdSimplex.objEquiv z.2).toOrderHom i = 1 then Fin.last (n + 1)
        else ((stdSimplex.objEquiv z.1).toOrderHom i).castSucc
      monotone' i j hij := by
        have h₁ := (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        have h₂ := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact (hj (le_antisymm (Fin.le_last _) (hi ▸ h₂))).elim
        · exact Fin.le_last _
        · exact Fin.castSucc_le_castSucc_iff.2 h₁ }
  naturality _ _ _ := rfl

/-- A map to a simplex is determined by its values on vertices. -/
private theorem hom_stdSimplex_ext {Z : SSet.{u}} {n : ℕ} {f g : Z ⟶ Δ[n]}
    (h : ∀ z : Z _⦋0⦌, f.app (op ⦋0⦌) z = g.app (op ⦋0⦌) z) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let v := (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op
  have h' := (NatTrans.naturality_apply f v z).symm.trans
    ((h (Z.map v z)).trans (NatTrans.naturality_apply g v z))
  exact congrArg (fun a : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ a 0) h'

private theorem vertex_interval (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem coneCollapse_apply {n d : ℕ} (z : (Δ[n] : SSet.{u}) _⦋d⦌)
    (t : (Δ[1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((coneCollapse.{u} n).app (op ⦋d⦌) (z, t) : (Δ[n + 1] : SSet.{u}) _⦋d⦌) i =
      if t i = 1 then Fin.last (n + 1) else (z i).castSucc := rfl

private theorem coneCollapse_zero {n : ℕ} (z : (Δ[n] : SSet.{u}) _⦋0⦌) (i : Fin 1) :
    ((coneCollapse.{u} n).app (op ⦋0⦌) (z, stdSimplex.obj₀Equiv.symm 0) :
      (Δ[n + 1] : SSet.{u}) _⦋0⦌) i = (z i).castSucc :=
  (coneCollapse_apply _ _ _).trans (ite_eq_right (zero_ne_one (α := Fin 2)))

private theorem coneCollapse_one {n : ℕ} (z : (Δ[n] : SSet.{u}) _⦋0⦌) (i : Fin 1) :
    ((coneCollapse.{u} n).app (op ⦋0⦌) (z, stdSimplex.obj₀Equiv.symm 1) :
      (Δ[n + 1] : SSet.{u}) _⦋0⦌) i = Fin.last (n + 1) :=
  (coneCollapse_apply _ _ _).trans (ite_eq_left rfl)

@[reassoc]
private theorem ι₀_coneCollapse (n : ℕ) :
    ι₀ ≫ coneCollapse.{u} n = stdSimplex.δ (Fin.last (n + 1)) := by
  refine hom_stdSimplex_ext fun z ↦ stdSimplex.ext _ _ fun i ↦ ?_
  exact (coneCollapse_zero z i).trans (Fin.succAbove_last_apply _).symm

@[reassoc]
private theorem ι₁_coneCollapse (n : ℕ) :
    ι₁ ≫ coneCollapse.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
  refine hom_stdSimplex_ext fun z ↦ stdSimplex.ext _ _ fun i ↦ (coneCollapse_one z i).trans ?_
  rw [SSet.const_app]
  rfl

/-- The collapse is compatible with the faces of the simplex. -/
@[reassoc]
private theorem whiskerRight_coneCollapse {n : ℕ} (j : Fin (n + 2)) :
    (stdSimplex.δ j ▷ Δ[1]) ≫ coneCollapse.{u} (n + 1) =
      coneCollapse n ≫ stdSimplex.δ j.castSucc := by
  refine hom_stdSimplex_ext fun z ↦ stdSimplex.ext _ _ fun i ↦ ?_
  obtain ⟨a, t⟩ := z
  obtain rfl | rfl := vertex_interval t
  · refine (coneCollapse_zero _ i).trans ?_
    refine Eq.trans ?_ (congrArg (Fin.succAbove j.castSucc) (coneCollapse_zero a i)).symm
    exact Fin.castSucc_succAbove_castSucc.symm
  · refine (coneCollapse_one _ i).trans ?_
    refine Eq.trans ?_ (congrArg (Fin.succAbove j.castSucc) (coneCollapse_one a i)).symm
    exact (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j)).symm

/-- The comparison of the two joins on simplices. -/
private theorem fatJoinCylinderComparison_coneCollapse (n : ℕ) :
    fatJoinCylinderComparison (Δ[n] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom =
      (fst _ _ ▷ Δ[1]) ≫ coneCollapse n := by
  rw [fatJoinCylinderComparison_stdSimplex]
  refine hom_stdSimplex_ext fun z ↦ stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
  obtain ⟨⟨a, b⟩, t⟩ := z
  refine (fatJoinStdCylinderOrdinal_apply _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg Fin.val (coneCollapse_apply a t i)).symm
  by_cases ht : t i = 0
  · rw [ite_eq_left ht, ite_eq_right (by rw [ht]; exact zero_ne_one)]
    rfl
  · rw [ite_eq_right ht, ite_eq_left (Fin.eq_one_of_ne_zero _ ht)]
    simp

end Collapse

/-! ### Cocones as maps out of prisms -/

section Fat

variable {C T T' B B' : SSet.{u}} {x : C _⦋0⦌}

variable (x) in
/-- The space of cocones under `a` with cone point `x`, for the alternative join. -/
private abbrev fatCoconesTo (a : T ⟶ C) : SSet.{u} :=
  fatUndercategoryFiber a (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

/-- The prism of a family of cocones. -/
private def prism {a : T ⟶ C} (g : B ⟶ fatCoconesTo x a) : (T ⊗ B) ⊗ Δ[1] ⟶ C :=
  fatJoinCylinder T B ≫ (fatUndercategoryHomEquiv a B (g ≫ pullback.fst _ _)).1

private theorem prism_precomp {a : T ⟶ C} (g : B ⟶ fatCoconesTo x a) (u : B' ⟶ B) :
    prism (u ≫ g) = ((T ◁ u) ▷ Δ[1]) ≫ prism g := by
  rw [prism, Category.assoc, fatUndercategoryHomEquiv_naturality, fatJoin.cylinder_map_assoc,
    id_tensorHom]
  rfl

/-- A family of cocones is determined by its prism. -/
private theorem prism_injective {a : T ⟶ C} {g g' : B ⟶ fatCoconesTo x a}
    (h : prism g = prism g') : g = g' := by
  have key (g : B ⟶ fatCoconesTo x a) : fatJoinInr T B ≫
      (fatUndercategoryHomEquiv a B (g ≫ pullback.fst _ _)).1 = SSet.const x := by
    rw [← fatUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      SSet.comp_const, SSet.comp_const]
  apply pullback.hom_ext
  · apply (fatUndercategoryHomEquiv a B).injective
    apply Subtype.ext
    refine fatJoin.hom_ext ?_ h ?_
    · exact (fatUndercategoryHomEquiv a B _).2.trans (fatUndercategoryHomEquiv a B _).2.symm
    · rw [key, key]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The family of cocones given by a prism. -/
private def ofPrism (a : T ⟶ C) (c : (T ⊗ B) ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ c = fst T B ≫ a)
    (h₁ : ι₁ ≫ c = SSet.const x) : B ⟶ fatCoconesTo x a :=
  pullback.lift ((fatUndercategoryHomEquiv a B).symm
    ⟨fatJoin.desc a c (SSet.const x) h₀ (h₁.trans (SSet.comp_const _ _).symm),
      fatJoin.inl_desc _ _ _ _ _⟩) (stdSimplex.isTerminalObj₀.from B) (by
    rw [fatUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, fatJoin.inr_desc,
      SSet.comp_const])

private theorem prism_ofPrism (a : T ⟶ C) (c : (T ⊗ B) ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ c = fst T B ≫ a)
    (h₁ : ι₁ ≫ c = SSet.const x) : prism (ofPrism a c h₀ h₁) = c := by
  rw [prism, ofPrism, pullback.lift_fst, Equiv.apply_symm_apply, fatJoin.cylinder_desc]

/-- Restriction of cocones along a map of shapes. -/
private def fatRestrict {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T) (h : k ≫ a = a') :
    fatCoconesTo x a ⟶ fatCoconesTo x a' :=
  pullback.lift (pullback.fst _ _ ≫ fatUndercategoryChange a k (𝟙 C)
    (by rw [Category.comp_id, h])) (pullback.snd _ _) (by
      rw [Category.assoc, fatUndercategoryChange_projection, Category.comp_id, pullback.condition])

private theorem prism_restrict {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T) (h : k ≫ a = a')
    (g : B ⟶ fatCoconesTo x a) :
    prism (g ≫ fatRestrict k h) = ((k ▷ B) ▷ Δ[1]) ≫ prism g := by
  rw [prism, Category.assoc, fatRestrict, pullback.lift_fst, ← Category.assoc,
    fatUndercategoryHomEquiv_change, Category.comp_id, fatJoin.cylinder_map_assoc, tensorHom_id]
  rfl

/-- The comparison of the two spaces of cocones. -/
private abbrev toFat (a : T ⟶ C) : coconesTo x a ⟶ fatCoconesTo x a :=
  fatUndercategoryFiberComparison a _

private theorem prism_toFat {a : T ⟶ C} (g : B ⟶ coconesTo x a) :
    prism (g ≫ toFat a) =
      fatJoinCylinderComparison T B ≫ (simplicialUndercategoryFiberHomEquiv a _ B g).1 := by
  rw [prism, Category.assoc, fatUndercategoryFiberComparison_fst, ← Category.assoc,
    fatUndercategoryHomEquiv_comparison, fatJoinCylinder_comparison_assoc]
  rfl

private theorem toFat_restrict {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T) (h : k ≫ a = a') :
    toFat (x := x) a ≫ fatRestrict k h = coconesRestrict k h ≫ toFat a' := by
  apply prism_injective
  rw [← Category.id_comp (toFat a), prism_restrict, prism_toFat, prism_toFat,
    ← Category.id_comp (coconesRestrict k h), simplicialUndercategoryFiberHomEquiv_restrict,
    ← fatJoinCylinderComparison_naturality_assoc, tensorHom_id]

/-! ### Simplices of the slice as simplices of the base -/

private theorem tensorHomOf_δ_castSucc {n : ℕ} (j : Fin (n + 2)) :
    AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ j) (𝟙 ⦋0⦌) =
      SimplexCategory.δ j.castSucc := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  induction i using Fin.lastCases with
  | last =>
    exact (joinPointMap_last _).trans
      (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j)).symm
  | cast i => exact (joinPointMap_castSucc _ i).trans Fin.castSucc_succAbove_castSucc.symm

private theorem simplicialJoinInr_stdIso (n : ℕ) :
    simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
  rw [simplicialJoinStdIso_inr]
  refine hom_stdSimplex_ext fun z ↦ stdSimplex.ext _ _ fun i ↦ ?_
  rw [SSet.const_app]
  change (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom (z i) = Fin.last (n + 1)
  apply Fin.ext
  simp [AugmentedSimplexCategory.inr'_eval]

/-- The simplex of `C` whose last vertex is `x` given by a simplex of the slice over `x`. -/
def sliceTotalSimplex {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) :
    (Δ[n + 1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso n 0).inv ≫ (simplicialOvercategoryHomEquiv _ Δ[n] s).1

private theorem sliceTotalSimplex_injective {n : ℕ} {s s' : (Δ[n] : SSet.{u}) ⟶ constSlice x Δ[0]}
    (h : sliceTotalSimplex s = sliceTotalSimplex s') : s = s' :=
  (simplicialOvercategoryHomEquiv _ Δ[n]).injective
    (Subtype.ext ((cancel_epi (simplicialJoinStdIso n 0).inv).1 h))

private theorem exists_sliceTotalSimplex_eq {n : ℕ} (σ : (Δ[n + 1] : SSet.{u}) ⟶ C)
    (hσ : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) = x) :
    ∃ s : (Δ[n] : SSet.{u}) ⟶ constSlice x Δ[0], sliceTotalSimplex s = σ := by
  refine ⟨(simplicialOvercategoryHomEquiv _ Δ[n]).symm
    ⟨(simplicialJoinStdIso n 0).hom ≫ σ, ?_⟩, ?_⟩
  · rw [← Category.assoc, simplicialJoinInr_stdIso, SSet.const_comp, hσ]
  · rw [sliceTotalSimplex, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

private theorem δ_comp_sliceTotalSimplex {n : ℕ} (s : (Δ[n + 1] : SSet.{u}) ⟶ constSlice x Δ[0])
    (j : Fin (n + 2)) :
    sliceTotalSimplex (stdSimplex.δ j ≫ s) = stdSimplex.δ j.castSucc ≫ sliceTotalSimplex s := by
  have h : simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso (n + 1) 0).hom =
        (simplicialJoinStdIso n 0).hom ≫ stdSimplex.δ j.castSucc := by
    have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ j) (𝟙 ⦋0⦌)
    rw [tensorHomOf_δ_castSucc, CategoryTheory.Functor.map_id] at h
    exact h
  rw [sliceTotalSimplex, simplicialOvercategoryHomEquiv_naturality, Iso.inv_comp_eq,
    sliceTotalSimplex, ← Category.assoc, ← Category.assoc, ← h, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]

private theorem δ_last_comp_sliceTotalSimplex {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ constSlice x Δ[0]) :
    stdSimplex.δ (Fin.last (n + 1)) ≫ sliceTotalSimplex s =
      s ≫ simplicialOvercategoryProjection _ := by
  have h : simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom =
      stdSimplex.δ (Fin.last (n + 1)) :=
    LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base n
  rw [sliceTotalSimplex, ← h, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialOvercategoryProjection_homEquiv]

private theorem const_last_comp_sliceTotalSimplex {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ constSlice x Δ[0]) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) : Δ[0] ⟶ Δ[n + 1]) ≫
      sliceTotalSimplex s = SSet.const x := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) : Δ[0] ⟶ Δ[n + 1]) =
      simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom :=
    (simplicialJoinInr_stdIso n).symm
  rw [sliceTotalSimplex, h, Category.assoc, Iso.hom_inv_id_assoc,
    (simplicialOvercategoryHomEquiv _ Δ[n] s).2]

/-- The edge below the vertex of the slice given by an edge `f` is `f`. -/
theorem sliceTotalSimplex_overcategoryVertex {c : C _⦋0⦌} (f : Edge c x) :
    sliceTotalSimplex (SSet.yonedaEquiv.symm (overcategoryVertex f)) =
      SSet.yonedaEquiv.symm f.edge := by
  have h := simplicialOvercategoryVertexEquiv_overcategoryVertex f
  rw [simplicialOvercategoryVertexEquiv_apply_val] at h
  rw [sliceTotalSimplex, h, Iso.inv_hom_id_assoc]

/-- A `2`-simplex with last vertex `x` gives a morphism of the slice over `x`. -/
theorem exists_edge_sliceTotalSimplex_eq {a b : C _⦋0⦌} {h : Edge a b} {g : Edge b x} {f : Edge a x}
    (c : Edge.CompStruct h g f) :
    ∃ e : Edge (overcategoryVertex f) (overcategoryVertex g),
      sliceTotalSimplex (SSet.yonedaEquiv.symm e.edge) = SSet.yonedaEquiv.symm c.simplex := by
  obtain ⟨s, hs⟩ := exists_sliceTotalSimplex_eq (x := x) (SSet.yonedaEquiv.symm c.simplex) (by
    have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm c.simplex = SSet.const x := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀, ← stdSimplex.δ_zero_eq_const,
        g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp] at h₀
    exact const_injective h₀)
  have face (j : Fin 2) {d : C _⦋0⦌} (m : Edge d x) (hm : C.δ j.castSucc c.simplex = m.edge) :
      stdSimplex.δ j ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex m) := by
    apply sliceTotalSimplex_injective
    rw [δ_comp_sliceTotalSimplex, hs, sliceTotalSimplex_overcategoryVertex,
      stdSimplex.δ_comp_yonedaEquiv_symm, hm]
  refine ⟨Edge.mk (SSet.yonedaEquiv s) ?_ ?_,
    (congrArg sliceTotalSimplex (Equiv.symm_apply_apply _ s)).trans hs⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, face 1 f c.d₁, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, face 0 g c.d₀, Equiv.apply_symm_apply]

/-- The point of the space of cocones given by a simplex of the slice, as a prism. -/
private theorem prism_coconePoint {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ constSlice x Δ[0]) :
    prism ((SSet.const (coconePoint s) : (Δ[0] : SSet.{u}) ⟶ _) ≫ toFat _) =
      (fst _ _ ▷ Δ[1]) ≫ coneCollapse n ≫ sliceTotalSimplex s := by
  rw [prism_toFat, ← homEquiv_coconesHomEquiv, coconesHomEquiv_const_coconePoint, sliceTotalSimplex,
    ← Category.assoc (fst _ _ ▷ _), ← fatJoinCylinderComparison_coneCollapse, Category.assoc,
    Iso.hom_inv_id_assoc]

/-! ### Families of simplices of the slice -/

variable (B) in
/-- The prism over `Δ[n] × B` which parametrizes the simplices of a family. -/
private def rearrange (n : ℕ) : ((Δ[n] : SSet.{u}) ⊗ B) ⊗ Δ[1] ⟶ B ⊗ Δ[n + 1] :=
  lift (fst _ _ ≫ snd _ _) ((fst _ _ ▷ Δ[1]) ≫ coneCollapse n)

private theorem ι₀_rearrange (n : ℕ) :
    ι₀ ≫ rearrange B n = (β_ _ _).hom ≫ (B ◁ stdSimplex.δ (Fin.last (n + 1))) := by
  have h : (ι₀ : (Δ[n] : SSet.{u}) ⊗ B ⟶ _) ≫ (fst _ _ ▷ Δ[1]) = fst _ _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · simp [rearrange]
  · rw [rearrange, Category.assoc, lift_snd, ← Category.assoc, h, Category.assoc, ι₀_coneCollapse]
    simp

private theorem ι₁_rearrange (n : ℕ) :
    ι₁ ≫ rearrange B n = lift (snd _ _) (stdSimplex.isTerminalObj₀.from _) ≫
      (B ◁ SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) := by
  have h : (ι₁ : (Δ[n] : SSet.{u}) ⊗ B ⟶ _) ≫ (fst _ _ ▷ Δ[1]) = fst _ _ ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · simp [rearrange]
  · rw [rearrange, Category.assoc, lift_snd, ← Category.assoc, h, Category.assoc, ι₁_coneCollapse]
    simp [SSet.comp_const]

private theorem whiskerRight_rearrange {n : ℕ} (j : Fin (n + 2)) :
    ((stdSimplex.δ j ▷ B) ▷ Δ[1]) ≫ rearrange B (n + 1) =
      rearrange B n ≫ (B ◁ stdSimplex.δ j.castSucc) := by
  have h : ((stdSimplex.δ j ▷ B) ▷ Δ[1]) ≫ (fst _ _ ▷ Δ[1]) =
      (fst _ _ ▷ Δ[1]) ≫ (stdSimplex.δ j ▷ Δ[1]) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, whiskerRight_fst]
  apply CartesianMonoidalCategory.hom_ext
  · simp [rearrange]
  · rw [rearrange, Category.assoc, lift_snd, ← Category.assoc, h, Category.assoc,
      whiskerRight_coneCollapse]
    simp [rearrange]

private theorem whiskerLeft_rearrange (n : ℕ) (u : B' ⟶ B) :
    ((Δ[n] ◁ u) ▷ Δ[1]) ≫ rearrange B n = rearrange B' n ≫ (u ▷ Δ[n + 1]) := by
  have h : (((Δ[n] : SSet.{u}) ◁ u) ▷ Δ[1]) ≫ (fst _ _ ▷ Δ[1]) = (fst _ _ ▷ Δ[1]) := by
    rw [← comp_whiskerRight, whiskerLeft_fst]
  apply CartesianMonoidalCategory.hom_ext
  · simp [rearrange]
  · rw [rearrange, Category.assoc, lift_snd, ← Category.assoc, h]
    simp [rearrange]

/-- Let `s` be an `n`-simplex of the slice over `x`. A family of simplices with parameters in `B`
through `s` is a map `Φ : B × Δ[n + 1] ⟶ C` whose restriction to the face opposite to the last
vertex is the constant family at the simplex below `s`, which is constant at `x` on the last vertex,
and whose value at the parameter `b` is the simplex `s`. -/
structure IsSliceFamily {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (b : B _⦋0⦌)
    (Φ : B ⊗ Δ[n + 1] ⟶ C) : Prop where
  base : (B ◁ stdSimplex.δ (Fin.last (n + 1))) ≫ Φ =
    snd _ _ ≫ s ≫ simplicialOvercategoryProjection _
  cone : (B ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) : Δ[0] ⟶ _)) ≫ Φ =
    SSet.const x
  point : lift (SSet.const b) (𝟙 _) ≫ Φ = sliceTotalSimplex s

namespace IsSliceFamily

variable {n : ℕ} {s : (Δ[n] : SSet.{u}) ⟶
    simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)} {b : B _⦋0⦌}
  {Φ : B ⊗ Δ[n + 1] ⟶ C}

/-- The map to the space of cocones given by a family. -/
private def toFibre (h : IsSliceFamily s b Φ) :
    B ⟶ fatCoconesTo x (s ≫ simplicialOvercategoryProjection _) :=
  ofPrism _ (rearrange B n ≫ Φ)
    (by rw [← Category.assoc, ι₀_rearrange, Category.assoc, h.base, ← Category.assoc]; simp)
    (by rw [← Category.assoc, ι₁_rearrange, Category.assoc, h.cone, SSet.comp_const])

private theorem prism_toFibre (h : IsSliceFamily s b Φ) :
    prism h.toFibre = rearrange B n ≫ Φ :=
  prism_ofPrism _ _ _ _

private theorem toFibre_app (h : IsSliceFamily s b Φ) :
    h.toFibre.app (op ⦋0⦌) b = (toFat _).app (op ⦋0⦌) (coconePoint s) := by
  apply const_injective
  rw [← SSet.const_comp, ← SSet.const_comp]
  apply prism_injective
  rw [prism_precomp, prism_toFibre, prism_coconePoint, ← Category.assoc, whiskerLeft_rearrange,
    ← h.point, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Restriction of a family to a face which contains the last vertex. -/
private theorem toFibre_restrict {s : (Δ[n + 1] : SSet.{u}) ⟶ constSlice x Δ[0]}
    {Φ : B ⊗ Δ[n + 1 + 1] ⟶ C} (h : IsSliceFamily s b Φ) (j : Fin (n + 2))
    {s' : (Δ[n] : SSet.{u}) ⟶ constSlice x Δ[0]}
    (h' : IsSliceFamily s' b ((B ◁ stdSimplex.δ j.castSucc) ≫ Φ)) (hs) :
    h.toFibre ≫ fatRestrict (stdSimplex.δ j) hs = h'.toFibre := by
  apply prism_injective
  rw [prism_restrict, prism_toFibre, prism_toFibre, ← Category.assoc, whiskerRight_rearrange,
    Category.assoc]

/-- Families can be pulled back along pointed maps of the parameter spaces. -/
theorem precomp (h : IsSliceFamily s b Φ) (v : B' ⟶ B) {b' : B' _⦋0⦌}
    (hv : v.app (op ⦋0⦌) b' = b) : IsSliceFamily s b' ((v ▷ _) ≫ Φ) where
  base := by rw [whisker_exchange_assoc, h.base, whiskerRight_snd_assoc]
  cone := by rw [whisker_exchange_assoc, h.cone, SSet.comp_const]
  point := by
    rw [lift_whiskerRight_assoc, SSet.const_comp, hv, h.point]

private theorem toFibre_precomp (h : IsSliceFamily s b Φ) (v : B' ⟶ B) {b' : B' _⦋0⦌}
    (hv : v.app (op ⦋0⦌) b' = b) : (h.precomp v hv).toFibre = v ≫ h.toFibre := by
  apply prism_injective
  rw [prism_precomp, prism_toFibre, prism_toFibre, ← Category.assoc, ← Category.assoc,
    whiskerLeft_rearrange]

end IsSliceFamily

/-! ### Comparison with the space of maps with fixed ends -/

private theorem coneCollapse_eq_snd : coneCollapse.{u} 0 = snd _ _ := by
  refine hom_stdSimplex_ext fun z ↦ ?_
  obtain ⟨a, t⟩ := z
  obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  apply stdSimplex.ext
  intro i
  fin_cases t
  · refine (coneCollapse_zero _ i).trans ?_
    rw [show a = stdSimplex.obj₀Equiv.symm 0 from
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)]
    rfl
  · exact (coneCollapse_one _ i).trans rfl

private theorem exists_cylinderFamilyPrism_eq {c : C _⦋0⦌} (h : B ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ h = SSet.const c) (h₁ : ι₁ ≫ h = SSet.const x) :
    ∃ g : B ⟶ LeanFormalizations.Quasicategories.cylinderMappingFiber c x,
      cylinderFamilyPrism g = h := by
  refine ⟨(LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv c x).symm
    ⟨(β_ _ _).hom ≫ h, ?_, ?_⟩, ?_⟩
  · rw [← h₀, ← LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint,
      Category.assoc, SymmetricCategory.symmetry_assoc]
  · rw [← h₁, ← LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint,
      Category.assoc, SymmetricCategory.symmetry_assoc]
  · rw [cylinderFamilyPrism, Equiv.apply_symm_apply, SymmetricCategory.symmetry_assoc]

private theorem cylinderFamilyPrism_injective {c : C _⦋0⦌}
    {g g' : B ⟶ LeanFormalizations.Quasicategories.cylinderMappingFiber c x}
    (h : cylinderFamilyPrism g = cylinderFamilyPrism g') : g = g' :=
  (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv c x).injective
    (Subtype.ext ((cancel_epi (β_ B Δ[1]).hom).1 h))

private theorem whiskerLeft_δ_last_cylinder {c : C _⦋0⦌}
    (g : B ⟶ LeanFormalizations.Quasicategories.cylinderMappingFiber c x) :
    (B ◁ stdSimplex.δ (Fin.last (0 + 1))) ≫ cylinderFamilyPrism g = SSet.const c := by
  have h : (B ◁ stdSimplex.δ (Fin.last (0 + 1)) : B ⊗ (Δ[0] : SSet.{u}) ⟶ B ⊗ Δ[1]) =
      fst _ _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, ι₀_snd, SSet.comp_const, whiskerLeft_snd]
      exact (congrArg (snd _ _ ≫ ·) stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
  rw [h, Category.assoc, cylinderFamilyPrism_zero, SSet.comp_const]

private theorem whiskerLeft_δ_zero_cylinder {c : C _⦋0⦌}
    (g : B ⟶ LeanFormalizations.Quasicategories.cylinderMappingFiber c x) :
    (B ◁ stdSimplex.δ 0) ≫ cylinderFamilyPrism g = SSet.const x := by
  have h : (B ◁ stdSimplex.δ 0 : B ⊗ (Δ[0] : SSet.{u}) ⟶ B ⊗ Δ[1]) = fst _ _ ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, ι₁_snd, SSet.comp_const, whiskerLeft_snd]
      exact (congrArg (snd _ _ ≫ ·) stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
  rw [h, Category.assoc, cylinderFamilyPrism_one, SSet.comp_const]

private theorem ι₀_prism {a : T ⟶ C} (g : B ⟶ fatCoconesTo x a) :
    ι₀ ≫ prism g = fst T B ≫ a := by
  rw [prism, ι₀_fatJoinCylinder_assoc]
  exact congrArg (fst T B ≫ ·) (fatUndercategoryHomEquiv a B _).2

private theorem ι₁_prism {a : T ⟶ C} (g : B ⟶ fatCoconesTo x a) :
    ι₁ ≫ prism g = SSet.const x := by
  rw [prism, ι₁_fatJoinCylinder_assoc, ← fatUndercategoryProjection_homEquiv, Category.assoc,
    pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]

private theorem exists_iso_cylinderMappingFiber {c : C _⦋0⦌} {a : (Δ[0] : SSet.{u}) ⟶ C}
    (ha : a = SSet.const c) :
    ∃ i : LeanFormalizations.Quasicategories.cylinderMappingFiber c x ⟶ fatCoconesTo x a,
      IsIso i ∧ prism i = rearrange _ 0 ≫ cylinderFamilyPrism (𝟙 _) := by
  subst ha
  let F := LeanFormalizations.Quasicategories.cylinderMappingFiber c x
  let i : F ⟶ fatCoconesTo x (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
    ofPrism _ (rearrange F 0 ≫ cylinderFamilyPrism (𝟙 _))
      (by
        rw [← Category.assoc, ι₀_rearrange, Category.assoc, whiskerLeft_δ_last_cylinder,
          SSet.comp_const, SSet.comp_const])
      (by
        rw [← Category.assoc, ι₁_rearrange, Category.assoc]
        exact (congrArg (fun k ↦ _ ≫ (F ◁ k) ≫ _) stdSimplex.δ_zero_eq_const.symm).trans
          ((congrArg (_ ≫ ·) (whiskerLeft_δ_zero_cylinder _)).trans (SSet.comp_const _ _)))
  let r (G : SSet.{u}) : G ⊗ Δ[1] ⟶ ((Δ[0] : SSet.{u}) ⊗ G) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from G) (𝟙 G) ▷ Δ[1]
  have hr (G : SSet.{u}) : r G ≫ rearrange G 0 = 𝟙 _ := by
    rw [rearrange, coneCollapse_eq_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp [r]
  have hr' (G : SSet.{u}) : rearrange G 0 ≫ r G = 𝟙 _ := by
    rw [rearrange, coneCollapse_eq_snd]
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [r]
    · simp [r]
  obtain ⟨j, hj⟩ := exists_cylinderFamilyPrism_eq (r _ ≫ prism (𝟙 _)) (c := c) (x := x)
    (B := fatCoconesTo x (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) (by
      rw [← Category.assoc, ι₀_comp, Category.assoc, ι₀_prism, ← Category.assoc,
        SSet.comp_const]) (by
      rw [← Category.assoc, ι₁_comp, Category.assoc, ι₁_prism, SSet.comp_const])
  have hi : prism i = rearrange F 0 ≫ cylinderFamilyPrism (𝟙 _) := prism_ofPrism _ _ _ _
  refine ⟨i, ⟨j, ?_, ?_⟩, hi⟩
  · apply cylinderFamilyPrism_injective
    have h : (i ▷ Δ[1]) ≫ r _ = r F ≫ ((Δ[0] ◁ i) ▷ Δ[1]) := by
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      congr 1
    rw [cylinderFamilyPrism_precomp, hj, reassoc_of% h, ← prism_precomp, Category.comp_id, hi,
      ← Category.assoc, hr, Category.id_comp]
  · apply prism_injective
    rw [prism_precomp, hi, ← Category.assoc, whiskerLeft_rearrange, Category.assoc,
      ← cylinderFamilyPrism_precomp, Category.comp_id, hj, ← Category.assoc, hr', Category.id_comp]

end Fat

/-! ### Evaluation of families of maps to the sphere cotensor -/

section Spheres

open SimplicialHomotopyGroup

variable {C B B' : SSet.{u}} [C.Quasicategory] [B.KanComplex] [B'.KanComplex] {x : C _⦋0⦌} {n : ℕ}
  {d d' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} {b : B _⦋0⦌}

private instance {T : SSet.{u}} (a : T ⟶ C) : (fatCoconesTo x a).KanComplex :=
  kanComplex_fatUndercategoryFiber _ _

private theorem bijective_map_toFat {T : SSet.{u}} {a : T ⟶ C} (c : (coconesTo x a) _⦋0⦌) :
    Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (toFat a) _
      (rfl : (toFat a).app (op ⦋0⦌) c = _)) :=
  map_bijective_of_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison a _) _ _

omit [B.KanComplex] in
private theorem map_eq_map_of_square {A A' F F' : SSet.{u}} {t : A ⟶ A'} {k : A ⟶ F} {k' : A' ⟶ F'}
    {r : F ⟶ F'} (w : k ≫ r = t ≫ k') {g : B ⟶ F} {g' : B ⟶ F'} (hg : g ≫ r = g') {a : A _⦋0⦌}
    {a' : A' _⦋0⦌} {y : F _⦋0⦌} {y' : F' _⦋0⦌} (ht : t.app (op ⦋0⦌) a = a')
    (hk : k.app (op ⦋0⦌) a = y) (hk' : k'.app (op ⦋0⦌) a' = y') (hb : g.app (op ⦋0⦌) b = y)
    (hb' : g'.app (op ⦋0⦌) b = y') {c : SimplicialHomotopyGroup A n a}
    {e : SimplicialHomotopyGroup B n b}
    (h : SimplicialHomotopyGroup.map k y hk c = SimplicialHomotopyGroup.map g y hb e) :
    SimplicialHomotopyGroup.map g' y' hb' e =
      SimplicialHomotopyGroup.map k' y' hk' (SimplicialHomotopyGroup.map t a' ht c) := by
  subst ht hk hg
  have hr : r.app (op ⦋0⦌) (k.app (op ⦋0⦌) a) = y' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) a).trans hk'
  have h' := congrArg (SimplicialHomotopyGroup.map r y' hr) h
  rw [← map_comp, ← map_comp] at h'
  rw [← map_comp]
  exact h'.symm.trans (by simp only [w])

/-- The homomorphism from the homotopy group of the parameter space of a family of morphisms to the
homotopy group of the space of morphisms. -/
def IsSliceFamily.homotopyGroupHom {Φ : B ⊗ Δ[1] ⟶ C}
    (h : IsSliceFamily (SSet.yonedaEquiv.symm d) b Φ) :
    SimplicialHomotopyGroup B (n + 1) b →*
      SimplicialHomotopyGroup (sliceObjectMaps d) (n + 1) (sliceObjectPoint d) :=
  (MulEquiv.ofBijective (mapMonoidHom (n := n) (toFat _) _ rfl)
    (bijective_map_toFat (sliceObjectPoint d))).symm.toMonoidHom.comp
      (mapMonoidHom (n := n) h.toFibre _ h.toFibre_app)

private theorem IsSliceFamily.homotopyGroupHom_eq_iff {Φ : B ⊗ Δ[1] ⟶ C}
    (h : IsSliceFamily (SSet.yonedaEquiv.symm d) b Φ) (a : SimplicialHomotopyGroup B (n + 1) b)
    (c : SimplicialHomotopyGroup (sliceObjectMaps d) (n + 1) (sliceObjectPoint d)) :
    h.homotopyGroupHom a = c ↔ SimplicialHomotopyGroup.map h.toFibre _ h.toFibre_app a =
      SimplicialHomotopyGroup.map (toFat _) _ rfl c :=
  (MulEquiv.ofBijective (mapMonoidHom (n := n) (toFat _) _ rfl)
    (bijective_map_toFat (sliceObjectPoint d))).symm_apply_eq

/-- Naturality in the parameter space. -/
theorem IsSliceFamily.homotopyGroupHom_precomp {Φ : B ⊗ Δ[1] ⟶ C}
    (h : IsSliceFamily (SSet.yonedaEquiv.symm d) b Φ) (v : B' ⟶ B) {b' : B' _⦋0⦌}
    (hv : v.app (op ⦋0⦌) b' = b) (a : SimplicialHomotopyGroup B' (n + 1) b') :
    (h.precomp v hv).homotopyGroupHom a =
      h.homotopyGroupHom (SimplicialHomotopyGroup.map v b hv a) := by
  rw [IsSliceFamily.homotopyGroupHom_eq_iff, ← (h.homotopyGroupHom_eq_iff _ _).1 rfl, ← map_comp]
  congr 1
  exact h.toFibre_precomp v hv

/-- If the parameter space of a family has the homotopy groups of the space of morphisms, then the
homomorphism is bijective. -/
theorem IsSliceFamily.bijective_homotopyGroupHom {c : C _⦋0⦌} {f : Edge c x}
    {g : B ⟶ LeanFormalizations.Quasicategories.cylinderMappingFiber c x}
    (h : IsSliceFamily (SSet.yonedaEquiv.symm (overcategoryVertex f)) b (cylinderFamilyPrism g))
    (hg : ∀ y hy, Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (x := b) g y hy)) :
    Function.Bijective (h.homotopyGroupHom (n := n)) := by
  obtain ⟨i, hi, hi'⟩ := exists_iso_cylinderMappingFiber (x := x) (c := c)
    (a := SSet.yonedaEquiv.symm (overcategoryVertex f) ≫ simplicialOvercategoryProjection _) (by
      rw [SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_overcategoryVertex,
        SSet.yonedaEquiv_symm_zero])
  have hgi : g ≫ i = h.toFibre := by
    apply prism_injective
    rw [h.prism_toFibre, prism_precomp, hi', ← Category.assoc, whiskerLeft_rearrange,
      Category.assoc, ← cylinderFamilyPrism_precomp, Category.comp_id]
  have := LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex c x
  refine (MulEquiv.ofBijective (mapMonoidHom (n := n) (toFat _) _ rfl)
    (bijective_map_toFat (sliceObjectPoint _))).symm.bijective.comp ?_
  change Function.Bijective (SimplicialHomotopyGroup.map h.toFibre _ h.toFibre_app)
  have key {k} (hk : g ≫ i = k) {y} (hy : k.app (op ⦋0⦌) b = y) :
      Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) k y hy) := by
    subst hk
    have h' := (map_bijective_of_trivialKanFibrations (n := n) (trivialKanFibrations.of_isIso i) y
      hy).comp (hg _ rfl)
    convert h' using 1
    funext a
    exact SimplicialHomotopyGroup.map_comp _ _ _ _ _ _ _
  exact key hgi _

variable {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}

/-- Precomposition with a morphism `f : d' ⟶ d` of the slice, on classes of families of cocones
under `f`. -/
private theorem homMk_comp_sphereEvaluationHom (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) (f : Edge d' d)
    (c : SimplicialHomotopyGroup (sliceEdgeMaps f) n (sliceEdgePoint f)) :
    homMk f ≫ sphereEvaluationHom d hq hlim
        (SimplicialHomotopyGroup.map (sliceEdgeTgt f) _ (sliceEdgeTgt_point f) c) =
      sphereEvaluationHom d' hq hlim
        (SimplicialHomotopyGroup.map (sliceEdgeSrc f) _ (sliceEdgeSrc_point f) c) := by
  obtain ⟨g, hg, rfl⟩ := exists_sphereClass_eq c
  rw [map_sphereClass, map_sphereClass, sphereEvaluationHom_apply, sphereEvaluationHom_apply,
    ← Category.assoc]
  exact congrArg (· ≫ eqToHom _) (homMk_comp_evaluationClass _ f hg rfl rfl _ _)

/-- **Naturality in the object of the slice.** Let `Φ` be a family of `2`-simplices of `C` through a
morphism `f : d' ⟶ d` of the slice over `x`, with constant first side. The families of morphisms
`Φ₀` and `Φ₁` given by the two sides with target `x` have the same class of maps to `x ^ Sⁿ`, up to
composition with `f`. -/
theorem homMk_comp_sphereEvaluationHom_homotopyGroupHom
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) (f : Edge d' d)
    {Φ : B ⊗ Δ[2] ⟶ C} (h : IsSliceFamily (SSet.yonedaEquiv.symm f.edge) b Φ)
    (h₀ : IsSliceFamily (SSet.yonedaEquiv.symm d) b ((B ◁ stdSimplex.δ 0) ≫ Φ))
    (h₁ : IsSliceFamily (SSet.yonedaEquiv.symm d') b ((B ◁ stdSimplex.δ 1) ≫ Φ))
    (a : SimplicialHomotopyGroup B (n + 1) b) :
    homMk f ≫ sphereEvaluationHom d hq hlim (h₀.homotopyGroupHom a) =
      sphereEvaluationHom d' hq hlim (h₁.homotopyGroupHom a) := by
  obtain ⟨c, hc⟩ := (bijective_map_toFat (n := n) (sliceEdgePoint f)).2
    (SimplicialHomotopyGroup.map h.toFibre _ h.toFibre_app a)
  have e₀ : h₀.homotopyGroupHom a =
      SimplicialHomotopyGroup.map (sliceEdgeTgt f) _ (sliceEdgeTgt_point f) c :=
    (h₀.homotopyGroupHom_eq_iff _ _).2 (map_eq_map_of_square (toFat_restrict _ (edge_tgt f))
      (h.toFibre_restrict 0 h₀ _) _ _ _ _ _ hc)
  have e₁ : h₁.homotopyGroupHom a =
      SimplicialHomotopyGroup.map (sliceEdgeSrc f) _ (sliceEdgeSrc_point f) c :=
    (h₁.homotopyGroupHom_eq_iff _ _).2 (map_eq_map_of_square (toFat_restrict _ (edge_src f))
      (h.toFibre_restrict 1 h₁ _) _ _ _ _ _ hc)
  rw [e₀, e₁, homMk_comp_sphereEvaluationHom]

end Spheres

end

end HigherToposTheory
