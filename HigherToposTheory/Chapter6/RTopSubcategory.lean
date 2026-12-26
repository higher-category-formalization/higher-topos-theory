module

public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.RTopMembership

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import all HigherToposTheory.Chapter2.HomotopySubcategories
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter6.LTopSubcategory

/-!
# The ∞-Category `RTop ⊆ Cat̂_∞` and Complete HTT Definition 6.3.1.5

Formalization and consolidation of
[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
(April 9, 2017, printed p. 601, PDF p. 619):

Let `largeCatInfinity.{u}` (`\widehat{\mathcal{C}\mathrm{at}}_\infty`) denote the ∞-category of
(not necessarily `u`-small) ∞-categories. HTT Definition 6.3.1.5 defines subcategories
`LTop.{u}, RTop.{u} ⊆ largeCatInfinity.{u}` such that:

1. The objects (vertices) of both `LTop.{u}` and `RTop.{u}` are the ∞-topoi
   (`mem_LTop_vertex_iff`, `mem_RTop_vertex_iff`).
2. A functor `f^* : X ⟶ Y` between ∞-topoi belongs to `LTop.{u}` if and only if `f^*` preserves
   `u`-small colimits and finite limits (`mem_LTop_edge_iff`, `mem_LTop_edgeEquiv_symm_iff`).
3. A functor `f_* : X ⟶ Y` between ∞-topoi belongs to `RTop.{u}` if and only if `f_*` has a
   left adjoint which is left exact (`mem_RTop_edge_iff`, `mem_RTop_edgeEquiv_symm_iff`).

## Reuse and Consolidation

- Rather than introducing a second copy of `RTop`, `HigherToposTheory.RTop` is exported as a
  definitional alias (`abbrev`) for `HigherToposTheory.ProperGeometricMorphisms.rTop`, keeping
  100% definitional compatibility with all existing consumers (`ToposFibrationClassification`,
  `LTopRTopDuality`, `FilteredRTopLimits`, `RTopPullbacks`, `EtaleToposSubcategory`,
  `ShapeFunctorRTop`, etc.).
- `RTop_eq_homotopySubcategory` proves that `RTop.{u}` coincides identically with the literal
  HTT §1.2.11 homotopy subcategory `homotopySubcategory RTopHInclusion.{u}` (pullback of the nerve
  of the ordinary homotopy subcategory `h(RTop) ⊆ h(Cat̂_∞)` along the nerve unit), yielding
  `RTopPullbackIso` (paired with `LTopPullbackIso`) and `isVertexEdgeDetermined_RTop`.
- Proves repleteness (closure under equivalences in `h(Cat̂_∞)` / categorical equivalences) for both
  `RTop.{u}` and `LTop.{u}`, the canonical subcategory inclusions `LTop_le_prL : LTop.{u} ≤ prL.{u}`
  and `RTop_le_prR : RTop.{u} ≤ prR.{u}`, edge-detection for limits in `RTop.{u}`
  (`isLimitDiagram_RTop_of_detection`), and packages the canonical antiequivalence
  `LTop.{u} ≃ (RTop.{u}).op` (from `HigherToposTheory.Chapter6.LTopRTopDuality`, HTT Corollary
  6.3.1.8) directly on `LTop` and `RTop`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Top-level `RTop` alias and morphism predicate `IsRTopMorphism` -/

/-- **HTT Definition 6.3.1.5 (`RTop ⊆ Cat̂_∞`).**
The ∞-category of ∞-topoi and geometric morphisms (functors admitting a left-exact left adjoint),
exported at top level as a definitional alias of `ProperGeometricMorphisms.rTop.{u}`. -/
abbrev RTop : (largeCatInfinity.{u}).Subcomplex :=
  ProperGeometricMorphisms.rTop.{u}

/-- The morphism condition of HTT Definition 6.3.1.5(3): a functor `f : X ⟶ Y` between
quasicategories in `SSet.{u + 1}` admits a left adjoint which is left exact. -/
@[expose] def IsRTopMorphism {X Y : SSet.{u + 1}} (f : X ⟶ Y) : Prop :=
  ∃ fL : Y ⟶ X, IsQuasicategoryLeftAdjoint fL f ∧ IsLeftExact fL

/-- The identity functor of any quasicategory satisfies `IsRTopMorphism`. -/
theorem isRTopMorphism_id (X : SSet.{u + 1}) [X.Quasicategory] :
    IsRTopMorphism.{u} (𝟙 X) :=
  ⟨𝟙 X,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by simpa only [Category.id_comp] using AreHomotopic.refl (𝟙 X))
      (by simpa only [Category.id_comp] using AreHomotopic.refl (𝟙 X)),
    LeftExactInfinityCategories.isLeftExact_id X⟩

/-- `IsRTopMorphism` is closed under composition (HTT Remark 6.3.1.4). -/
theorem IsRTopMorphism.comp {X Y Z : SSet.{u + 1}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsRTopMorphism.{u} f) (hg : IsRTopMorphism.{u} g) :
    IsRTopMorphism.{u} (f ≫ g) := by
  obtain ⟨fL, hadjF, hlexF⟩ := hf
  obtain ⟨gL, hadjG, hlexG⟩ := hg
  exact ⟨gL ≫ fL, isQuasicategoryLeftAdjoint_comp gL fL g f hadjG hadjF, hlexG.comp hlexF⟩

/-- `IsRTopMorphism` is invariant under homotopy of functors (HTT Remark 6.3.1.3). -/
theorem isRTopMorphism_iff_of_areHomotopic {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] {f g : X ⟶ Y} (h : AreHomotopic f g) :
    IsRTopMorphism.{u} f ↔ IsRTopMorphism.{u} g := by
  constructor <;> rintro ⟨fL, hadj, hlex⟩
  · exact ⟨fL, (h.isQuasicategoryLeftAdjoint_iff_right fL).1 hadj, hlex⟩
  · exact ⟨fL, (h.isQuasicategoryLeftAdjoint_iff_right fL).2 hadj, hlex⟩

/-- Every categorical equivalence between ∞-topoi satisfies `IsRTopMorphism` (HTT Remark 6.3.1.3). -/
theorem isRTopMorphism_of_categoricalEquivalence {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) :
    IsRTopMorphism.{u} e := by
  obtain ⟨φ, hφ, -, -⟩ := exists_geometricMorphism_of_equivalence hX hY he
  exact ⟨φ.inverseImage, hφ ▸ φ.adjunction, φ.leftExact⟩

/-- For ∞-topoi `X` and `Y`, a functor `f : X ⟶ Y` satisfies `IsRTopMorphism` if and only if it
is the pushforward of a `GeometricMorphism.{u, u + 1} X Y`. -/
theorem isRTopMorphism_iff_exists_geometricMorphism {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    (f : X ⟶ Y) :
    IsRTopMorphism.{u} f ↔ ∃ φ : GeometricMorphism.{u, u + 1} X Y, φ.pushforward = f := by
  constructor
  · rintro ⟨fL, hadj, hlex⟩
    exact ⟨⟨hX, hY, f, fL, hadj, hlex⟩, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩

/-! ### Section 2: Ordinary Homotopy Subcategory `h(RTop) ⊆ h(Cat̂_∞)` and HTT §1.2.11 Pullback -/

/-- Objects of the ordinary homotopy category `h(RTop)`: vertices of `largeCatInfinity.{u}`
whose underlying quasicategory is an ∞-topos. -/
structure RTopHObj : Type (u + 2) where
  obj : (largeCatInfinity.{u}).HomotopyCategory
  isTopos : IsInfinityTopos.{u, u + 1}
    (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv obj)).1

/-- A morphism in `(largeCatInfinity.{u}).HomotopyCategory` belongs to `h(RTop)` when its
representing functor admits a left-exact left adjoint. -/
@[expose] def IsRTopHomotopyHom {X Y : (largeCatInfinity.{u}).HomotopyCategory}
    (φ : X ⟶ Y) : Prop :=
  ∀ e : Edge (SSet.HomotopyCategory.objEquiv X) (SSet.HomotopyCategory.objEquiv Y),
    HomotopyCategory.homMk e = φ →
    IsRTopMorphism.{u} (catInfinity.edgeEquiv _ _ (coherentEdgeOfEdge e))

theorem isRTopHomotopyHom_iff_exists {X Y : (largeCatInfinity.{u}).HomotopyCategory}
    (φ : X ⟶ Y) :
    IsRTopHomotopyHom.{u} φ ↔
      ∃ e : Edge (SSet.HomotopyCategory.objEquiv X) (SSet.HomotopyCategory.objEquiv Y),
        HomotopyCategory.homMk e = φ ∧
        IsRTopMorphism.{u} (catInfinity.edgeEquiv _ _ (coherentEdgeOfEdge e)) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom φ
    exact ⟨e, he, h e he⟩
  · rintro ⟨e₀, he₀, hm₀⟩ e he
    have hHom := areHomotopic_of_catInfinity_homMk_eq
      (e₁ := coherentEdgeOfEdge e₀) (e₂ := coherentEdgeOfEdge e)
      (by
        have hEq : ∀ {x y x' y' : (largeCatInfinity.{u}) _⦋0⦌}
            (hx : x' = x) (hy : y' = y) (f₁ f₂ : Edge x y)
            {s₁ s₂ : (largeCatInfinity.{u}) _⦋1⦌} (hs₁ : s₁ = f₁.edge) (hs₂ : s₂ = f₂.edge)
            (hsrc₁ : (largeCatInfinity.{u}).δ 1 s₁ = x')
            (htgt₁ : (largeCatInfinity.{u}).δ 0 s₁ = y')
            (hsrc₂ : (largeCatInfinity.{u}).δ 1 s₂ = x')
            (htgt₂ : (largeCatInfinity.{u}).δ 0 s₂ = y'),
            HomotopyCategory.homMk f₁ = HomotopyCategory.homMk f₂ →
            HomotopyCategory.homMk (show Edge x' y' from Edge.mk s₁ hsrc₁ htgt₁) =
              HomotopyCategory.homMk (show Edge x' y' from Edge.mk s₂ hsrc₂ htgt₂) := by
          rintro x y x' y' rfl rfl f₁ f₂ s₁ s₂ rfl rfl hsrc₁ htgt₁ hsrc₂ htgt₂ h12
          exact h12
        exact hEq (catInfinity.vertexEquiv.symm_apply_apply _)
          (catInfinity.vertexEquiv.symm_apply_apply _) e₀ e
          (Equiv.apply_symm_apply SSet.yonedaEquiv e₀.edge)
          (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge) _ _ _ _ (he₀.trans he.symm))
    let : (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv X)).1.Quasicategory :=
      (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv X)).2
    let : (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Y)).1.Quasicategory :=
      (catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Y)).2
    exact (isRTopMorphism_iff_of_areHomotopic hHom).1 hm₀

theorem isRTopHomotopyHom_id (X : (largeCatInfinity.{u}).HomotopyCategory) :
    IsRTopHomotopyHom.{u} (𝟙 X) := by
  rw [isRTopHomotopyHom_iff_exists]
  let C := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv X)
  let : C.1.Quasicategory := C.2
  let e : Edge (SSet.HomotopyCategory.objEquiv X) (SSet.HomotopyCategory.objEquiv X) :=
    Edge.id (SSet.HomotopyCategory.objEquiv X)
  refine ⟨e, HomotopyCategory.homMk_id _, ?_⟩
  have hConst : (coherentEdgeOfEdge e).val = SSet.const (catInfinity.vertexEquiv.symm C) := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = _
    rw [Equiv.apply_symm_apply]
    have hx : catInfinity.vertexEquiv.symm C = SSet.HomotopyCategory.objEquiv X :=
      catInfinity.vertexEquiv.symm_apply_apply _
    rw [hx]
    exact edge_id_eq_yonedaEquiv_const (SSet.HomotopyCategory.objEquiv X)
  have hId : catInfinity.edgeEquiv C C (coherentEdgeOfEdge e) = 𝟙 C.1 := by
    apply (catInfinity.edgeEquiv C C).symm.injective
    apply Subtype.ext
    rw [Equiv.symm_apply_apply]
    exact hConst.trans (catInfinity_edgeEquiv_symm_id C).symm
  rw [hId]
  exact isRTopMorphism_id C.1

theorem IsRTopHomotopyHom.comp {X Y Z : (largeCatInfinity.{u}).HomotopyCategory}
    {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    (hφ : IsRTopHomotopyHom.{u} φ) (hψ : IsRTopHomotopyHom.{u} ψ) :
    IsRTopHomotopyHom.{u} (φ ≫ ψ) := by
  obtain ⟨e₁, he₁, hf₁⟩ := (isRTopHomotopyHom_iff_exists φ).1 hφ
  obtain ⟨e₂, he₂, hf₂⟩ := (isRTopHomotopyHom_iff_exists ψ).1 hψ
  let C₀ := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv X)
  let C₁ := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Y)
  let C₂ := catInfinity.vertexEquiv (SSet.HomotopyCategory.objEquiv Z)
  let e₃ := e₁.comp e₂
  let comp := e₁.compStruct e₂
  have he₃ : HomotopyCategory.homMk e₃ = φ ≫ ψ := by
    rw [← he₁, ← he₂]
    exact (HomotopyCategory.homMk_comp_homMk comp).symm
  rw [isRTopHomotopyHom_iff_exists]
  refine ⟨e₃, he₃, ?_⟩
  let f := catInfinity.edgeEquiv C₀ C₁ (coherentEdgeOfEdge e₁)
  let g := catInfinity.edgeEquiv C₁ C₂ (coherentEdgeOfEdge e₂)
  let h := catInfinity.edgeEquiv C₀ C₂ (coherentEdgeOfEdge e₃)
  have hHom : AreHomotopic h (f ≫ g) :=
    areHomotopic_catInfinity_twoSimplex (SSet.yonedaEquiv.symm comp.simplex)
      (by
        dsimp only [f]; rw [Equiv.symm_apply_apply]
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply]
        change (largeCatInfinity.{u}).δ (2 : Fin 3) comp.simplex =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₁.edge)
        rw [Equiv.apply_symm_apply]; exact comp.d₂)
      (by
        dsimp only [g]; rw [Equiv.symm_apply_apply]
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply]
        change (largeCatInfinity.{u}).δ (0 : Fin 3) comp.simplex =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₂.edge)
        rw [Equiv.apply_symm_apply]; exact comp.d₀)
      (by
        dsimp only [h]; rw [Equiv.symm_apply_apply]
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply]
        change (largeCatInfinity.{u}).δ (1 : Fin 3) comp.simplex =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₃.edge)
        rw [Equiv.apply_symm_apply]; exact comp.d₁)
  let : C₀.1.Quasicategory := C₀.2
  let : C₂.1.Quasicategory := C₂.2
  exact (isRTopMorphism_iff_of_areHomotopic hHom).2 (hf₁.comp hf₂)

/-- The ordinary homotopy category of `RTop` as a subcategory of
`(largeCatInfinity.{u}).HomotopyCategory`. -/
instance : Category.{u + 2} RTopHObj.{u} where
  Hom X Y := { φ : X.obj ⟶ Y.obj // IsRTopHomotopyHom.{u} φ }
  id X := ⟨𝟙 X.obj, isRTopHomotopyHom_id X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩

/-- The faithful, object-injective inclusion `h(RTop) ⥤ h(Cat̂_∞)`. -/
@[expose] def RTopHInclusion : RTopHObj.{u} ⥤ (largeCatInfinity.{u}).HomotopyCategory where
  obj X := X.obj
  map f := f.1

instance : RTopHInclusion.{u}.Faithful where
  map_injective h := Subtype.ext h

theorem RTopHInclusion_obj_injective : Function.Injective RTopHInclusion.{u}.obj := by
  intro X Y h
  cases X; cases Y
  cases h
  rfl

private theorem homProp_of_mk₁_eq_rtop {C : Type*} [Category C]
    (P : ∀ {x y : C}, (x ⟶ y) → Prop)
    {a b a' b' : C} {m : a ⟶ b} {m' : a' ⟶ b'}
    (h : ComposableArrows.mk₁ m = ComposableArrows.mk₁ m') :
    P m ↔ P m' := by
  have ha : a = a' := CategoryTheory.Functor.congr_obj h 0
  have hb : b = b' := CategoryTheory.Functor.congr_obj h 1
  subst ha hb
  have hm : m = m' := by
    have := CategoryTheory.Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    simpa using this
  rw [hm]

private theorem nerve_unit_obj_vertex_rtop {C : SSet.{u + 2}} {d : SimplexCategoryᵒᵖ}
    (σ : C.obj d) (i : Fin (d.unop.len + 1)) :
    ((nerveAdjunction.unit.app C).app d σ).obj i =
      SSet.HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ) := by
  have h := congrArg nerveEquiv
    ((nerveAdjunction.unit.app C).naturality_apply (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
  exact h.symm.trans (nerveAdjunction_unit_vertex _)

private theorem nerve_unit_arrow_mk₁_rtop {C : SSet.{u + 2}} {d : SimplexCategoryᵒᵖ}
    (σ : C.obj d) {a b : Fin (d.unop.len + 1)} (f : a ⟶ b) :
    ComposableArrows.mk₁ (((nerveAdjunction.unit.app C).app d σ).map f) =
      ComposableArrows.mk₁ (HomotopyCategory.homMk
        (Edge.mk' (C.map (SimplexCategory.mkOfLe a b (leOfHom f)).op σ))) := by
  let θ : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkOfLe a b (leOfHom f)
  let uσ := (nerveAdjunction.unit.app C).app d σ
  have hFace : (nerve C.HomotopyCategory).map θ.op uσ = ComposableArrows.mk₁ (uσ.map f) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    let F : Fin 2 ⥤ Fin (d.unop.len + 1) := (SimplexCategory.toCat.map θ).toFunctor
    have hf : F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = f := Subsingleton.elim _ _
    change uσ.map (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      𝟙 (uσ.obj a) ≫ uσ.map f ≫ 𝟙 (uσ.obj b)
    simp only [hf, Category.id_comp, Category.comp_id]
  have hNat : (nerveAdjunction.unit.app C).app (op ⦋1⦌) (C.map θ.op σ) =
      (nerve C.HomotopyCategory).map θ.op uσ :=
    (nerveAdjunction.unit.app C).naturality_apply θ.op σ
  exact hFace.symm.trans (hNat.symm.trans (nerveAdjunction_unit_edge (C.map θ.op σ)))

/-- **HTT §1.2.11 subcategory characterization of `RTop`.**
`RTop.{u}` (`ProperGeometricMorphisms.rTop.{u}`) coincides identically as a subcomplex of
`largeCatInfinity.{u}` with the homotopy subcategory `homotopySubcategory RTopHInclusion.{u}`. -/
theorem RTop_eq_homotopySubcategory :
    RTop.{u} = homotopySubcategory RTopHInclusion.{u} := by
  ext n σ
  let uσ := (nerveAdjunction.unit.app largeCatInfinity.{u}).app n σ
  change σ ∈ RTop.{u}.obj n ↔
    ∃ r : (nerve RTopHObj.{u}).obj n, r ⋙ RTopHInclusion.{u} = uσ
  constructor
  · rintro ⟨hV, hE⟩
    let r : (nerve RTopHObj.{u}).obj n :=
      { obj := fun i ↦ ⟨uσ.obj i, by
          rw [nerve_unit_obj_vertex_rtop σ i]
          exact hV i⟩
        map := fun {a b} f ↦ ⟨uσ.map f, by
          rw [homProp_of_mk₁_eq_rtop (@IsRTopHomotopyHom.{u}) (nerve_unit_arrow_mk₁_rtop σ f),
            isRTopHomotopyHom_iff_exists]
          let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe a b (leOfHom f)
          refine ⟨Edge.mk' ((largeCatInfinity.{u}).map θ.op σ), rfl, ?_⟩
          obtain ⟨φ, hφ⟩ := hE θ
          change IsRTopMorphism.{u} (ProperGeometricMorphisms.edgeFunctor
            ((largeCatInfinity.{u}).map θ.op σ))
          exact ⟨φ.inverseImage, hφ ▸ φ.adjunction, φ.leftExact⟩⟩
        map_id := fun a ↦ Subtype.ext (uσ.map_id a)
        map_comp := fun f g ↦ Subtype.ext (uσ.map_comp f g) }
    refine ⟨r, CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_⟩
    simp [r, RTopHInclusion]
  · rintro ⟨r, hr⟩
    have hV : ∀ i : Fin (n.unop.len + 1),
        IsInfinityTopos.{u, u + 1}
          (ProperGeometricMorphisms.vertexCarrier
            ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)) := by
      intro i
      have hObj : (r.obj i).obj = uσ.obj i := CategoryTheory.Functor.congr_obj hr i
      have hTop := (r.obj i).isTopos
      rw [hObj, nerve_unit_obj_vertex_rtop] at hTop
      exact hTop
    refine ⟨hV, fun θ ↦ ?_⟩
    have hle : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
    have hθEq : θ = SimplexCategory.mkOfLe (θ.toOrderHom 0) (θ.toOrderHom 1) hle := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a <;> rfl
    let θ' : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe (θ.toOrderHom 0) (θ.toOrderHom 1) hle
    have hEdge : IsRTopMorphism.{u}
        (catInfinityOneSimplexFunctor ((largeCatInfinity.{u}).map θ'.op σ)) := by
      have hM : IsRTopHomotopyHom.{u} (HomotopyCategory.homMk
          (Edge.mk' ((largeCatInfinity.{u}).map θ'.op σ))) := by
        rw [← homProp_of_mk₁_eq_rtop (@IsRTopHomotopyHom.{u})
          (nerve_unit_arrow_mk₁_rtop σ (homOfLE hle))]
        have hMk : ComposableArrows.mk₁ ((r.map (homOfLE hle)).1) =
            ComposableArrows.mk₁ (uσ.map (homOfLE hle)) :=
          congrArg (fun F : ComposableArrows (largeCatInfinity.{u}).HomotopyCategory n.unop.len ↦
            ComposableArrows.mk₁ (F.map (homOfLE hle))) hr
        exact (homProp_of_mk₁_eq_rtop (@IsRTopHomotopyHom.{u}) hMk).1 (r.map (homOfLE hle)).2
      exact hM (Edge.mk' ((largeCatInfinity.{u}).map θ'.op σ)) rfl
    have hSrc : IsInfinityTopos.{u, u + 1}
        (ProperGeometricMorphisms.vertexCarrier
          ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).map θ'.op σ))) := by
      have hconst : SimplexCategory.δ (1 : Fin 2) ≫ θ' =
          SimplexCategory.const ⦋0⦌ n.unop (θ.toOrderHom 0) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a; rfl
      have hmap : (largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).map θ'.op σ) =
          (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ n.unop (θ.toOrderHom 0)).op σ := by
        change (largeCatInfinity.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          ((largeCatInfinity.{u}).map θ'.op σ) = _
        rw [← ConcreteCategory.comp_apply, ← (largeCatInfinity.{u}).map_comp, ← op_comp, hconst]
      rw [hmap]
      exact hV (θ.toOrderHom 0)
    have hTgt : IsInfinityTopos.{u, u + 1}
        (ProperGeometricMorphisms.vertexCarrier
          ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).map θ'.op σ))) := by
      have hconst : SimplexCategory.δ (0 : Fin 2) ≫ θ' =
          SimplexCategory.const ⦋0⦌ n.unop (θ.toOrderHom 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a; rfl
      have hmap : (largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).map θ'.op σ) =
          (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ n.unop (θ.toOrderHom 1)).op σ := by
        change (largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          ((largeCatInfinity.{u}).map θ'.op σ) = _
        rw [← ConcreteCategory.comp_apply, ← (largeCatInfinity.{u}).map_comp, ← op_comp, hconst]
      rw [hmap]
      exact hV (θ.toOrderHom 1)
    rw [hθEq]
    exact (ProperGeometricMorphisms.isGeometricMorphismEdge_iff _ hSrc hTgt).2 hEdge

/-- **HTT §1.2.11 pullback characterization of `RTop`.**
`RTop.{u}` is canonically isomorphic over `largeCatInfinity.{u}` to the nerve pullback of
`RTopHInclusion : h(RTop) ⥤ h(Cat̂_∞)` along `nerveAdjunction.unit.app largeCatInfinity.{u}`. -/
@[expose] def RTopPullbackIso :
    (RTop.{u} : SSet.{u + 2}) ≅ homotopySubcategoryPullback RTopHInclusion.{u} :=
  eqToIso (congrArg (fun S : (largeCatInfinity.{u}).Subcomplex ↦ (S : SSet.{u + 2}))
    RTop_eq_homotopySubcategory.{u}) ≪≫
    homotopySubcategoryIsoPullback RTopHInclusion.{u} RTopHInclusion_obj_injective.{u}

@[reassoc (attr := simp)]
theorem RTopPullbackIso_hom_fst :
    RTopPullbackIso.{u}.hom ≫ pullback.fst _ _ = RTop.{u}.ι := by
  dsimp only [RTopPullbackIso]
  rw [Iso.trans_hom, Category.assoc, homotopySubcategoryIsoPullback_hom_fst]
  have h : ∀ (S T : (largeCatInfinity.{u}).Subcomplex) (hST : S = T),
      (eqToIso (congrArg (fun U : (largeCatInfinity.{u}).Subcomplex ↦ (U : SSet.{u + 2})) hST)).hom ≫
        T.ι = S.ι := by
    rintro S _ rfl; simp
  exact h _ _ RTop_eq_homotopySubcategory.{u}

/-- **HTT §1.2.11 pullback characterization of `LTop`.**
`LTop.{u}` is canonically isomorphic over `largeCatInfinity.{u}` to the nerve pullback of
`LTopHInclusion : h(LTop) ⥤ h(Cat̂_∞)` along `nerveAdjunction.unit.app largeCatInfinity.{u}`. -/
@[expose] def LTopPullbackIso :
    (LTop.{u} : SSet.{u + 2}) ≅ homotopySubcategoryPullback LTopHInclusion.{u} :=
  homotopySubcategoryIsoPullback LTopHInclusion.{u} LTopHInclusion_obj_injective.{u}

@[reassoc (attr := simp)]
theorem LTopPullbackIso_hom_fst :
    LTopPullbackIso.{u}.hom ≫ pullback.fst _ _ = LTop.{u}.ι :=
  homotopySubcategoryIsoPullback_hom_fst LTopHInclusion.{u} LTopHInclusion_obj_injective.{u}

/-- The inclusion `RTop.{u} ⊆ largeCatInfinity.{u}` is an inner fibration. -/
theorem innerFibration_RTop_ι : InnerFibration RTop.{u}.ι :=
  ProperGeometricMorphisms.innerFibration_rTop_ι.{u}

/-- `RTop.{u}` is a quasicategory. -/
theorem quasicategory_RTop : (RTop.{u} : SSet.{u + 2}).Quasicategory :=
  ProperGeometricMorphisms.quasicategory_rTop.{u}

/-- `RTop.{u}` is determined by its vertices and edges inside `largeCatInfinity.{u}`. -/
theorem isVertexEdgeDetermined_RTop : IsVertexEdgeDetermined RTop.{u} := by
  rw [RTop_eq_homotopySubcategory.{u}]
  exact isVertexEdgeDetermined_homotopySubcategory RTopHInclusion.{u}
    RTopHInclusion_obj_injective.{u}

/-! ### Section 3: Symmetric Membership Clauses (HTT Definition 6.3.1.5(1)–(3)) -/

/-- **HTT Definition 6.3.1.5(1).** A vertex of `largeCatInfinity.{u}` lies in `RTop.{u}` if and
only if its underlying quasicategory is an ∞-topos. -/
theorem mem_RTop_vertex_iff (x : (largeCatInfinity.{u}) _⦋0⦌) :
    x ∈ RTop.{u}.obj (op ⦋0⦌) ↔ IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv x).1 :=
  ProperGeometricMorphisms.mem_rTop_vertex_iff x

/-- **HTT Definition 6.3.1.5(3).** An edge of `largeCatInfinity.{u}` lies in `RTop.{u}` if and
only if its endpoints are ∞-topoi and its underlying functor has a left-exact left adjoint. -/
theorem mem_RTop_edge_iff (e : (largeCatInfinity.{u}) _⦋1⦌) :
    e ∈ RTop.{u}.obj (op ⦋1⦌) ↔
      IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 ∧
      IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 ∧
      IsRTopMorphism.{u} (catInfinityOneSimplexFunctor e) :=
  ProperGeometricMorphisms.mem_rTop_edge_iff e

/-- **HTT Definition 6.3.1.5(3).** For ∞-topoi `X` and `Y`, the edge of `largeCatInfinity.{u}`
classifying a functor `f : X ⟶ Y` lies in `RTop.{u}` if and only if `f` has a left-exact left
adjoint. -/
theorem mem_RTop_edgeEquiv_symm_iff {X Y : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hY : IsInfinityTopos.{u, u + 1} Y.1)
    (f : X.1 ⟶ Y.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} X Y).symm f).val ∈ RTop.{u}.obj (op ⦋1⦌) ↔
      IsRTopMorphism.{u} f :=
  ProperGeometricMorphisms.mem_rTop_edgeEquiv_symm_iff hX hY f

/-- **HTT Definition 6.3.1.5(2).** For ∞-topoi `X` and `Y`, the edge of `largeCatInfinity.{u}`
classifying a functor `f : X ⟶ Y` lies in `LTop.{u}` if and only if `f` preserves `u`-small
colimits and finite limits. -/
theorem mem_LTop_edgeEquiv_symm_iff {X Y : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hY : IsInfinityTopos.{u, u + 1} Y.1)
    (f : X.1 ⟶ Y.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} X Y).symm f).val ∈ LTop.{u}.obj (op ⦋1⦌) ↔
      IsLTopMorphism.{u} f := by
  change SSet.yonedaEquiv (catInfinityEdgeOf f) ∈ LTop.{u}.obj (op ⦋1⦌) ↔ _
  rw [mem_LTop_catInfinityEdgeOf_iff]
  exact ⟨fun ⟨_, _, hCol, hFin⟩ ↦ ⟨hCol, hFin⟩, fun ⟨hCol, hFin⟩ ↦ ⟨hX, hY, hCol, hFin⟩⟩

/-! ### Section 4: Repleteness (Closure Under Equivalences in `Cat̂_∞`) -/

private theorem categoricalEquivalences_catInfinityOneSimplexFunctor_of_isIso
    (e : (largeCatInfinity.{u}) _⦋1⦌)
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' e))) :
    SSet.categoricalEquivalences (catInfinityOneSimplexFunctor e) := by
  let C := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)
  let D := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)
  let F := catInfinityOneSimplexFunctor e
  have hSymm : SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val = e := by
    dsimp only [F, catInfinityOneSimplexFunctor]
    rw [Equiv.symm_apply_apply]
    exact Equiv.apply_symm_apply _ _
  have hIso' : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val))) := by
    have hTransport : ∀ {s₁ s₂ : (largeCatInfinity.{u}) _⦋1⦌} (hs : s₁ = s₂),
        IsIso (HomotopyCategory.homMk (Edge.mk' s₁)) →
        IsIso (HomotopyCategory.homMk (Edge.mk' s₂)) := by
      rintro s _ rfl h; exact h
    exact hTransport hSymm.symm hIso
  exact (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1 hIso'

/-- Repleteness of `RTop.{u}` from the source: if an edge `e` of `largeCatInfinity.{u}` is an
isomorphism in the homotopy category and its source lies in `RTop.{u}`, then `e` lies in `RTop.{u}`
(and in particular its target is an ∞-topos). -/
theorem mem_RTop_of_isIso_source (e : (largeCatInfinity.{u}) _⦋1⦌)
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' e)))
    (hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) e ∈ RTop.{u}.obj (op ⦋0⦌)) :
    e ∈ RTop.{u}.obj (op ⦋1⦌) := by
  have hCat := categoricalEquivalences_catInfinityOneSimplexFunctor_of_isIso e hIso
  have h0 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 :=
    (mem_RTop_vertex_iff _).1 hSrc
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).2
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).2
  have h1 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 :=
    (isInfinityTopos_iff_of_categoricalEquivalences hCat).1 h0
  exact (mem_RTop_edge_iff e).2 ⟨h0, h1, isRTopMorphism_of_categoricalEquivalence h0 h1 hCat⟩

/-- Repleteness of `RTop.{u}` from the target: if an edge `e` of `largeCatInfinity.{u}` is an
isomorphism in the homotopy category and its target lies in `RTop.{u}`, then `e` lies in `RTop.{u}`
(and in particular its source is an ∞-topos). -/
theorem mem_RTop_of_isIso_target (e : (largeCatInfinity.{u}) _⦋1⦌)
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' e)))
    (hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) e ∈ RTop.{u}.obj (op ⦋0⦌)) :
    e ∈ RTop.{u}.obj (op ⦋1⦌) := by
  have hCat := categoricalEquivalences_catInfinityOneSimplexFunctor_of_isIso e hIso
  have h1 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 :=
    (mem_RTop_vertex_iff _).1 hTgt
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).2
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).2
  have h0 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 :=
    (isInfinityTopos_iff_of_categoricalEquivalences hCat).2 h1
  exact (mem_RTop_edge_iff e).2 ⟨h0, h1, isRTopMorphism_of_categoricalEquivalence h0 h1 hCat⟩

/-- Repleteness of `LTop.{u}` from the source: if an edge `e` of `largeCatInfinity.{u}` is an
isomorphism in the homotopy category and its source lies in `LTop.{u}`, then `e` lies in
`LTop.{u}`. -/
theorem mem_LTop_of_isIso_source (e : (largeCatInfinity.{u}) _⦋1⦌)
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' e)))
    (hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) e ∈ LTop.{u}.obj (op ⦋0⦌)) :
    e ∈ LTop.{u}.obj (op ⦋1⦌) := by
  have hCat := categoricalEquivalences_catInfinityOneSimplexFunctor_of_isIso e hIso
  have h0 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 :=
    (mem_LTop_vertex_iff _).1 hSrc
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).2
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).2
  have h1 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 :=
    (isInfinityTopos_iff_of_categoricalEquivalences hCat).1 h0
  exact (mem_LTop_edge_iff e).2 ⟨h0, h1, isLTopMorphism_of_categoricalEquivalence hCat⟩

/-- Repleteness of `LTop.{u}` from the target: if an edge `e` of `largeCatInfinity.{u}` is an
isomorphism in the homotopy category and its target lies in `LTop.{u}`, then `e` lies in
`LTop.{u}`. -/
theorem mem_LTop_of_isIso_target (e : (largeCatInfinity.{u}) _⦋1⦌)
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' e)))
    (hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) e ∈ LTop.{u}.obj (op ⦋0⦌)) :
    e ∈ LTop.{u}.obj (op ⦋1⦌) := by
  have hCat := categoricalEquivalences_catInfinityOneSimplexFunctor_of_isIso e hIso
  have h1 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 :=
    (mem_LTop_vertex_iff _).1 hTgt
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).2
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1.Quasicategory :=
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).2
  have h0 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 :=
    (isInfinityTopos_iff_of_categoricalEquivalences hCat).2 h1
  exact (mem_LTop_edge_iff e).2 ⟨h0, h1, isLTopMorphism_of_categoricalEquivalence hCat⟩

/-! ### Section 5: Canonical Subcategory Inclusions `LTop ⊆ Pr^L` and `RTop ⊆ Pr^R` -/

private theorem yonedaEquiv_edgeEquiv_symm_catInfinityOneSimplexFunctor
    (e : (largeCatInfinity.{u}) _⦋1⦌) :
    SSet.yonedaEquiv
      ((catInfinity.edgeEquiv.{u + 1}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e))
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e))).symm
        (catInfinityOneSimplexFunctor e)).val = e := by
  dsimp only [catInfinityOneSimplexFunctor]
  rw [Equiv.symm_apply_apply]
  exact Equiv.apply_symm_apply _ _

/-- Every ∞-topos is presentable and every `LTop` morphism preserves small colimits, so
`LTop.{u}` is a subcomplex (subcategory) of `prL.{u}` inside `largeCatInfinity.{u}`. -/
theorem LTop_le_prL : LTop.{u} ≤ prL.{u} := by
  intro n σ hσ
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · have hMap : stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map i.op σ) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have hV : (largeCatInfinity.{u}).map i.op σ ∈ LTop.{u}.obj (op ⦋0⦌) :=
      LTop.{u}.map i.op hσ
    have hTop := (mem_LTop_vertex_iff _).1 hV
    have hPres : IsPresentableQuasicategory.{u, u + 1}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).map i.op σ)).1 :=
      IsInfinityTopos.isPresentableQuasicategory hTop
    rw [hMap]
    simpa only [catInfinityVertex, Equiv.apply_symm_apply] using hPres
  · have hMap : stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map θ.op σ) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    let e := (largeCatInfinity.{u}).map θ.op σ
    have hE : e ∈ LTop.{u}.obj (op ⦋1⦌) := LTop.{u}.map θ.op hσ
    obtain ⟨h0, h1, hCol, -⟩ := (mem_LTop_edge_iff e).1 hE
    have hMemPrL : e ∈ prL.{u}.obj (op ⦋1⦌) := by
      rw [← yonedaEquiv_edgeEquiv_symm_catInfinityOneSimplexFunctor e]
      exact (mem_prL_edgeEquiv_symm_iff (catInfinityOneSimplexFunctor e)).2
        ⟨IsInfinityTopos.isPresentableQuasicategory h0,
         IsInfinityTopos.isPresentableQuasicategory h1, hCol⟩
    change PresheafAmbient.PreservesSmallColimits.{u, u + 1}
      (catInfinityEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ))
    rw [hMap]
    have hColPrL : PresheafAmbient.PreservesSmallColimits.{u, u + 1}
        (catInfinityEdgeFunctor (stdSimplex.map (𝟙 ⦋1⦌) ≫ SSet.yonedaEquiv.symm e)) :=
      hMemPrL.2 (𝟙 ⦋1⦌)
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at hColPrL

/-- Every ∞-topos is presentable and every geometric morphism pushforward is accessible and
preserves small limits (HTT Corollary 5.5.2.9(2)), so `RTop.{u}` is a subcomplex (subcategory) of
`prR.{u}` inside `largeCatInfinity.{u}`. -/
theorem RTop_le_prR : RTop.{u} ≤ prR.{u} := by
  intro n σ hσ
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · have hMap : stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map i.op σ) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have hV : (largeCatInfinity.{u}).map i.op σ ∈ RTop.{u}.obj (op ⦋0⦌) :=
      RTop.{u}.map i.op hσ
    have hTop := (mem_RTop_vertex_iff _).1 hV
    have hPres : IsPresentableQuasicategory.{u, u + 1}
        (catInfinity.vertexEquiv ((largeCatInfinity.{u}).map i.op σ)).1 :=
      IsInfinityTopos.isPresentableQuasicategory hTop
    rw [hMap]
    simpa only [catInfinityVertex, Equiv.apply_symm_apply] using hPres
  · have hMap : stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).map θ.op σ) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    let e := (largeCatInfinity.{u}).map θ.op σ
    have hE : e ∈ RTop.{u}.obj (op ⦋1⦌) := RTop.{u}.map θ.op hσ
    obtain ⟨h0, h1, fL, hadj, -⟩ := (mem_RTop_edge_iff e).1 hE
    let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1.Quasicategory :=
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).2
    let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1.Quasicategory :=
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).2
    have hP0 := IsInfinityTopos.isPresentableQuasicategory h0
    have hP1 := IsInfinityTopos.isPresentableQuasicategory h1
    obtain ⟨⟨κ, hκ⟩, hLim⟩ :=
      (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
        (catInfinityOneSimplexFunctor e) hP0 hP1).1 ⟨fL, hadj⟩
    have hMemPrR : e ∈ prR.{u}.obj (op ⦋1⦌) := by
      rw [← yonedaEquiv_edgeEquiv_symm_catInfinityOneSimplexFunctor e]
      exact (mem_prR_edgeEquiv_symm_iff (catInfinityOneSimplexFunctor e)).2
        ⟨hP0, hP1, ⟨κ, hκ⟩, hLim⟩
    have hEdgePrR := hMemPrR.2 (𝟙 ⦋1⦌)
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hEdgePrR
    rw [hMap]
    exact hEdgePrR

/-! ### Section 6: Limit Detection in `RTop` -/

private theorem isRTopMorphism_of_eqToHom_right {X Y Y' : SSet.{u + 1}} (hY : Y = Y')
    {f : X ⟶ Y} (hf : IsRTopMorphism.{u} (f ≫ eqToHom hY)) : IsRTopMorphism.{u} f := by
  cases hY
  simpa using hf

private theorem isRTopMorphism_of_eqToHom_both {X X' Y Y' : SSet.{u + 1}}
    (hX : X' = X) (hY : Y = Y') {f : X ⟶ Y} (hf : IsRTopMorphism.{u} f) :
    IsRTopMorphism.{u} (eqToHom hX ≫ f ≫ eqToHom hY) := by
  cases hX; cases hY
  simpa using hf

/-- **Limit Detection in `RTop`.** A left cone `q : Δ⁰ ⋆ K ⟶ RTop` whose underlying cone in
`largeCatInfinity.{u}` is a limit diagram is already a limit diagram in `RTop`, provided that
for every ∞-topos `Z` and functor `f : Z ⟶ apex(q)` such that `f ≫ π_k` admits a left-exact
left adjoint for every `k ∈ K`, `f` itself admits a left-exact left adjoint. -/
theorem isLimitDiagram_RTop_of_detection {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ RTop.{u})
    (hLim : IsLimitDiagram (q ≫ RTop.{u}.ι))
    (hDetect : ∀ (Z : SmallQuasicategory.{u + 1}),
      IsInfinityTopos.{u, u + 1} Z.1 →
      ∀ f : Z.1 ⟶ (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ RTop.{u}.ι))).1,
      (∀ k : K _⦋0⦌,
        IsRTopMorphism.{u} (f ≫
          eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) (by
            rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
              stdSimplex_δ_one_joinStdIso_inv]
            congr 1
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl :
            SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ RTop.{u}.ι) =
              (largeCatInfinity.{u}).δ (1 : Fin 2)
                (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k)))) ≫
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k)))) →
      IsRTopMorphism.{u} f) :
    IsLimitDiagram q := by
  apply isLimitDiagram_of_subcomplex_edgeDetection isVertexEdgeDetermined_RTop q hLim
  intro z e he₁ he₀ hComp
  rw [mem_RTop_edge_iff]
  have hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) =
      RTop.{u}.ι.app (op ⦋0⦌) z := by
    rw [delta_yonedaEquiv, he₁, Equiv.apply_symm_apply]
  have hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ RTop.{u}.ι) := by
    rw [delta_yonedaEquiv, he₀]
  have hZ : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hSrc]
    exact (mem_RTop_vertex_iff _).1 z.property
  have hA : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hTgt]
    have hMem : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ RTop.{u}.ι) ∈
        RTop.{u}.obj (op ⦋0⦌) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)).property
    exact (mem_RTop_vertex_iff _).1 hMem
  refine ⟨hZ, hA, ?_⟩
  let Z := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))
  let A := catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ RTop.{u}.ι))
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e)) = A :=
    congrArg catInfinity.vertexEquiv hTgt
  let f : Z.1 ⟶ A.1 :=
      catInfinityOneSimplexFunctor (SSet.yonedaEquiv e) ≫ eqToHom (congrArg Subtype.val hTgtEq)
  apply isRTopMorphism_of_eqToHom_right (congrArg Subtype.val hTgtEq)
  apply hDetect Z hZ f
  intro k
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hComp k
  have hLong : IsRTopMorphism.{u} (
      catInfinityOneSimplexFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) :=
    ((mem_RTop_edge_iff _).1 hσ₁).2.2
  have hConeSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ RTop.{u}.ι) := by
    rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
      stdSimplex_δ_one_joinStdIso_inv]
    congr 1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl
  let B := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k)))
  have hConeSrcEq : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k))) = A :=
    congrArg catInfinity.vertexEquiv hConeSrc
  let g : A.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hConeSrcEq.symm) ≫
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k))
  have hLongSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₂, ← Category.assoc]
    congr 1; congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
  have hLongTgt : (largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k)) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₀, ← Category.assoc]
    congr 1
  have hLS : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = Z :=
    congrArg catInfinity.vertexEquiv hLongSrc
  have hLT : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = B :=
    congrArg catInfinity.vertexEquiv hLongTgt
  let h : Z.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hLS.symm) ≫
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) ≫
    eqToHom (congrArg Subtype.val hLT)
  have hHom : AreHomotopic h (f ≫ g) := by
    apply areHomotopic_catInfinity_twoSimplex σ
    · rw [hσ₂]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := A) rfl rfl
        (SSet.yonedaEquiv e) rfl hTgtEq
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv e).symm.trans hEq.symm
    · rw [hσ₀]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (q ≫ RTop.{u}.ι) k)) hConeSrcEq rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
    · have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) hLS hLT
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
  let : Z.1.Quasicategory := Z.2
  let : B.1.Quasicategory := B.2
  have hRTopH : IsRTopMorphism.{u} h :=
    isRTopMorphism_of_eqToHom_both (congrArg Subtype.val hLS.symm) (congrArg Subtype.val hLT) hLong
  exact (isRTopMorphism_iff_of_areHomotopic hHom).1 hRTopH

/-! ### Section 7: Summary Bridge to the Canonical Antiequivalence `LTop ≃ RTopᵒᵖ` -/

/-- **HTT Definition 6.3.1.5 and Corollary 6.3.1.8 (antiequivalence `LTop ≃ RTopᵒᵖ`).**
The canonical subcategories `LTop.{u}, RTop.{u} ⊆ largeCatInfinity.{u}` are canonically
antiequivalent via the inverse categorical equivalences `lTopToRTopOp : LTop.{u} ⟶ (RTop.{u}).op`
and `rTopOpToLTop : (RTop.{u}).op ⟶ LTop.{u}` (from `LTopRTopDuality`), which pass to adjoints on
morphisms and induce a canonical isomorphism in the localization of `SSet.{u + 2}` at categorical
equivalences. -/
theorem canonicalAntiequivalence_LTop_RTop :
    SimplicialMap.IsCategoricalEquivalence (lTopToRTopOp.{u} :
      (LTop.{u} : SSet.{u + 2}) ⟶ (RTop.{u} : SSet.{u + 2}).op) ∧
    SimplicialMap.IsCategoricalEquivalence (rTopOpToLTop.{u} :
      (RTop.{u} : SSet.{u + 2}).op ⟶ (LTop.{u} : SSet.{u + 2})) ∧
    AreHomotopic (lTopToRTopOp.{u} ≫ rTopOpToLTop.{u}) (𝟙 (LTop.{u} : SSet.{u + 2})) ∧
    AreHomotopic (rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}) (𝟙 (RTop.{u} : SSet.{u + 2}).op) :=
  ⟨isCategoricalEquivalence_lTopToRTopOp.{u},
   isCategoricalEquivalence_rTopOpToLTop.{u},
   areHomotopic_lTopToRTopOp_comp.{u},
   areHomotopic_rTopOpToLTop_comp.{u}⟩

end

end HigherToposTheory
