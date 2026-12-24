module

public import HigherToposTheory.Chapter5.FixedSourceComma
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.FatUndercategory

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.InfinityColimitComparison

/-!
# Colimits in functor categories and initial objects of `T ×_Y Y^{x/}`

Let `D` be an ∞-category and `θ : K × W ⟶ D` a family of functors `W ⟶ D` parametrized by `K`. We
identify the fat undercategory of the diagram `K ⟶ Fun(W, D)` given by `θ` with the pullback of
`Fun(K × W, D)^{θ/} ⟶ Fun(K × W, D)` along the inclusion `Fun(W, D) ⟶ Fun(K × W, D)` of the constant
families. So an initial object of this pullback gives a colimit diagram in `Fun(W, D)`.

## Main declarations

- `parametrizedDiagram θ`: the diagram `K ⟶ Fun(W, D)`.
- `exists_isColimitDiagram_of_isInitial_fatUndercategory`: an initial object of a fat undercategory
  gives a colimit diagram with the same cone point.
- `exists_isColimitDiagram_parametrizedDiagram`: the statement above.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K W D : SSet.{u}}

private theorem uncurry_const_functionSpaceVertexEquiv {A L : SSet.{u}} (f : A ⟶ D) :
    uncurry (SSet.const (functionSpaceVertexEquiv A D f) : L ⟶ (ihom A).obj D) = fst A L ≫ f := by
  have h : LeanFormalizations.Quasicategories.functionSpaceDiagramPoint f =
      SSet.const (functionSpaceVertexEquiv A D f) := SSet.yonedaEquiv_symm_zero _
  simpa only [h, SSet.comp_const] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f L

/-- The reordering `(K × W) × (L × Δ¹) ≅ W × ((K × L) × Δ¹)`. -/
private def reorder (K W L : SSet.{u}) :
    (K ⊗ W) ⊗ (L ⊗ (Δ[1] : SSet.{u})) ≅ W ⊗ ((K ⊗ L) ⊗ (Δ[1] : SSet.{u})) where
  hom := lift (fst _ _ ≫ snd _ _)
    (lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _))
  inv := lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _))
    (lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _))
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

private def reorderEquiv (K W D L : SSet.{u}) :
    ((K ⊗ L) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom W).obj D) ≃
      (L ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (K ⊗ W)).obj D) where
  toFun c := curry ((reorder K W L).hom ≫ uncurry c)
  invFun h := curry ((reorder K W L).inv ≫ uncurry h)
  left_inv c := by
    dsimp only
    rw [uncurry_curry, Iso.inv_hom_id_assoc, curry_uncurry]
  right_inv h := by
    dsimp only
    rw [uncurry_curry, Iso.hom_inv_id_assoc, curry_uncurry]

private theorem reorderEquiv_natural {L M : SSet.{u}} (i : L ⟶ M)
    (c : (K ⊗ M) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom W).obj D) :
    reorderEquiv K W D L ((K ◁ i) ▷ Δ[1] ≫ c) = i ▷ Δ[1] ≫ reorderEquiv K W D M c := by
  dsimp only [reorderEquiv, Equiv.coe_fn_mk]
  rw [← curry_natural_left, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 2

/-- The diagram `K ⟶ Fun(W, D)` of a map `K × W ⟶ D`. -/
@[expose]
def parametrizedDiagram (θ : K ⊗ W ⟶ D) : K ⟶ (ihom W).obj D :=
  curry ((β_ W K).hom ≫ θ)

private theorem ι₀_reorder (L : SSet.{u}) :
    (K ⊗ W) ◁ SSet.ι₀ ≫ (reorder K W L).hom =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ W ◁ SSet.ι₀ := by
  ext <;> simp [reorder]

private theorem ι₁_reorder (L : SSet.{u}) :
    (K ⊗ W) ◁ SSet.ι₁ ≫ (reorder K W L).hom =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ W ◁ SSet.ι₁ := by
  ext <;> simp [reorder]

private def swap (K W L : SSet.{u}) : (K ⊗ W) ⊗ L ≅ W ⊗ (K ⊗ L) where
  hom := lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))
  inv := lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

private theorem reorderEquiv_zero (θ : K ⊗ W ⟶ D) {L : SSet.{u}}
    (c : (K ⊗ L) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom W).obj D) :
    SSet.ι₀ ≫ c = fst K L ≫ parametrizedDiagram θ ↔
      SSet.ι₀ ≫ reorderEquiv K W D L c = SSet.const (functionSpaceVertexEquiv (K ⊗ W) D θ) := by
  have h₁ : uncurry (SSet.ι₀ ≫ reorderEquiv K W D L c) =
      (swap K W L).hom ≫ uncurry (SSet.ι₀ ≫ c) := by
    dsimp only [reorderEquiv, Equiv.coe_fn_mk]
    rw [← curry_natural_left, uncurry_curry, ← Category.assoc, ι₀_reorder, Category.assoc,
      uncurry_natural_left]
    rfl
  have h₂ : uncurry (SSet.const (functionSpaceVertexEquiv (K ⊗ W) D θ) :
      L ⟶ (ihom (K ⊗ W)).obj D) = (swap K W L).hom ≫ uncurry (fst K L ≫ parametrizedDiagram θ) := by
    rw [uncurry_const_functionSpaceVertexEquiv, uncurry_natural_left, parametrizedDiagram,
      uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  constructor
  · intro h
    apply uncurry_injective
    rw [h₁, h, h₂]
  · intro h
    apply uncurry_injective
    rw [← cancel_epi (swap K W L).hom, ← h₁, h, h₂]

private theorem reorderEquiv_one {L : SSet.{u}} (φ : L ⟶ (ihom W).obj D)
    (c : (K ⊗ L) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom W).obj D) :
    SSet.ι₁ ≫ c = snd K L ≫ φ ↔
      SSet.ι₁ ≫ reorderEquiv K W D L c = φ ≫ (pre (snd K W)).app D := by
  have h₁ : uncurry (SSet.ι₁ ≫ reorderEquiv K W D L c) =
      (swap K W L).hom ≫ uncurry (SSet.ι₁ ≫ c) := by
    dsimp only [reorderEquiv, Equiv.coe_fn_mk]
    rw [← curry_natural_left, uncurry_curry, ← Category.assoc, ι₁_reorder, Category.assoc,
      uncurry_natural_left]
    rfl
  have h₂ : uncurry (φ ≫ (pre (snd K W)).app D) =
      (swap K W L).hom ≫ uncurry (snd K L ≫ φ) := by
    rw [uncurry_pre_app, uncurry_natural_left, ← Category.assoc]
    congr 1
  constructor
  · intro h
    apply uncurry_injective
    rw [h₁, h, h₂]
  · intro h
    apply uncurry_injective
    rw [← cancel_epi (swap K W L).hom, ← h₁, h, h₂]

private def fatUndercategoryCommaEquiv (θ : K ⊗ W ⟶ D) (L : SSet.{u}) :
    (L ⟶ fatUndercategory (parametrizedDiagram θ)) ≃
      (L ⟶ fixedSourceComma (functionSpaceVertexEquiv (K ⊗ W) D θ) ((pre (snd K W)).app D)) where
  toFun a := fixedSourceCommaLift (a ≫ fatUndercategoryProjection _)
    (reorderEquiv K W D L (fatJoinCylinder K L ≫ (fatUndercategoryHomEquiv _ L a).val))
    ((reorderEquiv_zero θ _).1 (by
      rw [ι₀_fatJoinCylinder_assoc, (fatUndercategoryHomEquiv _ L a).property]))
    ((reorderEquiv_one _ _).1 (by
      rw [ι₁_fatJoinCylinder_assoc, fatUndercategoryProjection_homEquiv]))
  invFun b := (fatUndercategoryHomEquiv _ L).symm ⟨fatJoin.desc (parametrizedDiagram θ)
      ((reorderEquiv K W D L).symm (fixedSourceCommaEquiv _ _ L b).val.2)
      (fixedSourceCommaEquiv _ _ L b).val.1
      ((reorderEquiv_zero θ _).2 (by
        rw [Equiv.apply_symm_apply, (fixedSourceCommaEquiv _ _ L b).property.1]))
      ((reorderEquiv_one _ _).2 (by
        rw [Equiv.apply_symm_apply, (fixedSourceCommaEquiv _ _ L b).property.2])),
    fatJoin.inl_desc _ _ _ _ _⟩
  left_inv a := by
    apply (fatUndercategoryHomEquiv _ L).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc, (fatUndercategoryHomEquiv _ L a).property]
    · rw [fatJoin.cylinder_desc, fixedSourceCommaEquiv_lift, Equiv.symm_apply_apply]
    · rw [fatJoin.inr_desc, fixedSourceCommaEquiv_lift, fatUndercategoryProjection_homEquiv]
  right_inv b := by
    apply fixedSourceComma_hom_ext
    rw [fixedSourceCommaEquiv_lift]
    apply Prod.ext
    · dsimp only
      rw [fatUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, fatJoin.inr_desc]
    · dsimp only
      rw [Equiv.apply_symm_apply, fatJoin.cylinder_desc, Equiv.apply_symm_apply]

private theorem fatUndercategoryCommaEquiv_natural (θ : K ⊗ W ⟶ D) {L M : SSet.{u}} (i : L ⟶ M)
    (a : M ⟶ fatUndercategory (parametrizedDiagram θ)) :
    fatUndercategoryCommaEquiv θ L (i ≫ a) = i ≫ fatUndercategoryCommaEquiv θ M a := by
  dsimp only [fatUndercategoryCommaEquiv, Equiv.coe_fn_mk]
  rw [comp_fixedSourceCommaLift]
  apply fixedSourceComma_hom_ext
  rw [fixedSourceCommaEquiv_lift, fixedSourceCommaEquiv_lift]
  apply Prod.ext
  · exact Category.assoc _ _ _
  · dsimp only
    rw [fatUndercategoryHomEquiv_naturality, fatJoin.cylinder_map_assoc, ← reorderEquiv_natural]
    rfl

private theorem fatUndercategoryCommaEquiv_projection (θ : K ⊗ W ⟶ D) {L : SSet.{u}}
    (a : L ⟶ fatUndercategory (parametrizedDiagram θ)) :
    fatUndercategoryCommaEquiv θ L a ≫ fixedSourceCommaProjection _ _ =
      a ≫ fatUndercategoryProjection _ :=
  fixedSourceCommaLift_projection _ _ _ _

/-! ### Colimit diagrams with a prescribed apex -/

private theorem exists_homMk_eq {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ g : SSet.Edge x y, HomotopyCategory.homMk g = f := by
  suffices h : ∀ {a b : X.HomotopyCategory} (m : a ⟶ b),
      ∃ g : SSet.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk g = m from h f
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk g => exact ⟨g, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨g₁, rfl⟩ := hm₁
    obtain ⟨g₂, rfl⟩ := hm₂
    obtain ⟨⟨g, hg⟩⟩ := Truncated.Quasicategory₂.fill21 g₁.toTruncated g₂.toTruncated
    exact ⟨Edge.ofTruncated g,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hg)).symm⟩

/-- An initial vertex of the undercategory `C^{d/}` over the vertex `y` of `C` gives a colimit
diagram of `d` with cone point exactly `y`. -/
theorem exists_isColimitDiagram_of_isInitial_fatUndercategory {C : SSet.{u}} [C.Quasicategory]
    (d : K ⟶ C) (v : (Δ[0] : SSet.{u}) ⟶ fatUndercategory d)
    (hv : IsInitial _ (SSet.yonedaEquiv v)) :
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, IsColimitDiagram c ∧
      simplicialJoinInl K Δ[0] ≫ c = d ∧
      simplicialJoinInr K Δ[0] ≫ c = v ≫ fatUndercategoryProjection d := by
  have : (fatUndercategory d).Quasicategory := quasicategory_fatUndercategory d
  have : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  have hv' := (SimplicialMap.isHInitial_iff_isInitial _).2 hv
  obtain ⟨c, hc⟩ := (exists_isHInitial_simplicialUndercategory_iff d).2 ⟨_, hv'⟩
  let y : C _⦋0⦌ := SSet.yonedaEquiv (v ≫ fatUndercategoryProjection d)
  let π := simplicialUndercategoryProjection d
  obtain ⟨e⟩ : Nonempty (HomotopyCategory.mk y ≅ HomotopyCategory.mk (π.app (op ⦋0⦌) c)) := by
    obtain ⟨h₁⟩ := hv'.isInitial_homotopyCategory
    obtain ⟨h₂⟩ := ((isHInitial_fatUndercategoryComparison_iff d c).2 hc).isInitial_homotopyCategory
    refine ⟨eqToIso ?_ ≪≫
      (SSet.mapHomotopyCategory (fatUndercategoryProjection d)).mapIso (h₁.uniqueUpToIso h₂) ≪≫
      eqToIso ?_⟩
    · exact congrArg HomotopyCategory.mk (SSet.yonedaEquiv_comp _ _)
    · exact congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (fatUndercategoryComparison_projection d) (op ⦋0⦌)) c)
  obtain ⟨g, hg⟩ := exists_homMk_eq e.hom
  have hgIso : IsIso (HomotopyCategory.homMk g) := by rw [hg]; infer_instance
  obtain ⟨c', a, hc', _, ha⟩ := exists_equivalence_lift_at_target_of_isLeftFibration π
    (isLeftFibration_simplicialUndercategoryProjection d) g hgIso
  have hi : SimplicialMap.IsHInitial c' :=
    (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (HomotopyCategory.homMk a))).2 hc
  let q := simplicialUndercategoryVertexEquiv d c'
  refine ⟨q.val, (isInfinityColimit_iff_isColimitDiagram d c').1
    ((isInfinityColimit_iff_isHInitial d c').2 hi), q.property, ?_⟩
  rw [simplicialUndercategoryVertexEquiv_apply_val]
  refine (simplicialUndercategoryProjection_homEquiv d (SSet.yonedaEquiv.symm c')).symm.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hc'

/-- **Colimits in `Fun(W, D)` by initial objects.** Let `D` be an ∞-category and `θ : K × W ⟶ D` a
family of functors `W ⟶ D`. An initial object `(y, κ)` of the pullback of
`Fun(K × W, D)^{θ/} ⟶ Fun(K × W, D)` along the diagonal `Fun(W, D) ⟶ Fun(K × W, D)` gives a colimit
diagram of `K ⟶ Fun(W, D)` with cone point `y`. -/
theorem exists_isColimitDiagram_parametrizedDiagram [D.Quasicategory] (θ : K ⊗ W ⟶ D)
    (z : (Δ[0] : SSet.{u}) ⟶
      fixedSourceComma (functionSpaceVertexEquiv (K ⊗ W) D θ) ((pre (snd K W)).app D))
    (hz : IsInitial _ (SSet.yonedaEquiv z)) :
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom W).obj D, IsColimitDiagram c ∧
      simplicialJoinInl K Δ[0] ≫ c = parametrizedDiagram θ ∧
      simplicialJoinInr K Δ[0] ≫ c = z ≫ fixedSourceCommaProjection _ _ := by
  have : ((ihom W).obj D).Quasicategory := inferInstance
  let v := (fatUndercategoryCommaEquiv θ _).symm z
  have hv : IsInitial _ (SSet.yonedaEquiv v) := by
    rw [isInitial_iff_of_homEquiv (fatUndercategoryCommaEquiv θ)
      (fatUndercategoryCommaEquiv_natural θ),
      Equiv.apply_symm_apply]
    exact hz
  obtain ⟨c, h, h₀, h₁⟩ := exists_isColimitDiagram_of_isInitial_fatUndercategory _ v hv
  refine ⟨c, h, h₀, h₁.trans ?_⟩
  rw [← fatUndercategoryCommaEquiv_projection]
  exact congrArg (· ≫ fixedSourceCommaProjection _ _)
    (Equiv.apply_symm_apply (fatUndercategoryCommaEquiv θ _) z)

end

end HigherToposTheory
