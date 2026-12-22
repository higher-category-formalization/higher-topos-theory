module

public import HigherToposTheory.Chapter6.SliceCounitSquares

import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Section cylinders

Let `φ : X ⟶ W` be a functor and let `s : o ⟶ φ(U)` be an arrow of `W`. A *section cylinder* is a
functor from the slice to the squares of `W` which takes `a ⟶ U` to a pullback square
```
  F(a) ⟶ φ(a)
    ↓       ↓
    o  ⟶  φ(U)
```
It defines the functor `cylinderFunctor`, `a ↦ φ(a) ×_{φ(U)} o`. This is the inverse of the
restriction to `X` in the universal property of the slice ∞-topos.

- `exists_isSectionCylinder` and `IsSectionCylinder.areHomotopic`: existence, if `W` has pullbacks,
  and uniqueness up to equivalence.
- `IsSectionCylinder.isColimitDiagram`: the functor preserves the colimits which `φ` preserves if
  the colimits of `W` are universal.
- `exists_isSectionCylinder_of_functor`: a functor `F` on the slice which preserves pullback squares
  is the functor of a section cylinder for `F ∘ r` and the image of the unit `1_U ⟶ r(U)`.
- `IsSectionCylinder.exists_homotopy`: the composite with `r` is equivalent to `φ` if `o` is final,
  and the equivalence is compatible with `s`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SliceClassification

/-! ### Uniqueness of Cartesian cylinders -/

private theorem uncurry_functionSpaceVertexEquiv {A C : SSet.{u}} (F : A ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F)) =
      fst A (Δ[0] : SSet.{u}) ≫ F := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F Δ[0]

/-- **Uniqueness of Cartesian lifts in families.** Let `p` be a Cartesian fibration. Two pointwise
`p`-Cartesian natural transformations with the same target and the same image under `p` have
homotopic sources. -/
theorem areHomotopic_source_of_isCartesianEdge {T E S : SSet.{u}} [S.Quasicategory] {p : E ⟶ S}
    (hp : IsCartesianFibration p) {Q₁ Q₂ : T ⊗ (Δ[1] : SSet.{u}) ⟶ E}
    (hbase : Q₁ ≫ p = Q₂ ≫ p) (htop : SSet.ι₁ ≫ Q₁ = SSet.ι₁ ≫ Q₂)
    (h₁ : ∀ x : T _⦋0⦌, IsCartesianEdge p (intervalEdge x ≫ Q₁))
    (h₂ : ∀ x : T _⦋0⦌, IsCartesianEdge p (intervalEdge x ≫ Q₂)) :
    AreHomotopic (SSet.ι₀ ≫ Q₁) (SSet.ι₀ ≫ Q₂) := by
  let q : (ihom T).obj E ⟶ (ihom T).obj S := (ihom T).map p
  have hq : IsCartesianFibration q := isCartesianFibration_ihom_map hp T
  have : InnerFibration p := hp.innerFibration
  have : InnerFibration q := hq.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration p
  have : ((ihom T).obj S).Quasicategory := functorSimplicialSet_quasicategory T S
  have hc (Q : T ⊗ (Δ[1] : SSet.{u}) ⟶ E)
      (h : ∀ x : T _⦋0⦌, IsCartesianEdge p (intervalEdge x ≫ Q)) : IsCartesianEdge q (curry Q) :=
    (isCartesianEdge_ihom_map_iff hp T _).2 fun x ↦ by
      rw [comp_evalAtVertex, uncurry_curry]
      exact h x
  have hface (Q : T ⊗ (Δ[1] : SSet.{u}) ⟶ E) (i : Fin 2) :
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ curry Q =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv T E
          (lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Q)) := by
    apply uncurry_injective
    rw [uncurry_functionSpaceVertexEquiv, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ Q) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  obtain ⟨t, ht₀, ht₁, ht⟩ := exists_triangle_of_isCartesianEdge q (c := curry Q₂) (e := curry Q₁)
    (hc Q₂ h₂) (by
      rw [stdSimplex.δ_zero_eq_const, hface, hface]
      exact congrArg (fun k ↦ SSet.yonedaEquiv.symm
        (functionSpaceVertexEquiv T E k)) htop.symm)
    (by rw [← curry_natural_right, ← curry_natural_right, hbase])
  rw [areHomotopic_iff_exists_equivalenceEdge]
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ _) :=
    stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ _) :=
    stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ _) := by
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1
    ext i
    fin_cases i <;> rfl
  refine ⟨SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t), ?_, ?_, ?_⟩
  · have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ t) =
        functionSpaceVertexEquiv T E (SSet.ι₀ ≫ Q₁) := by
      rw [← Category.assoc, hδ₁, Category.assoc, ht₁, stdSimplex.δ_one_eq_const, hface,
        Equiv.apply_symm_apply]
      rfl
    exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      (h.trans (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)
  · have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ t) =
        functionSpaceVertexEquiv T E (SSet.ι₀ ≫ Q₂) := by
      rw [← Category.assoc, hδ₀, Category.assoc, ht₀, stdSimplex.δ_one_eq_const, hface,
        Equiv.apply_symm_apply]
      rfl
    exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      (h.trans (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)
  · refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map q
      (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t)))).2 ⟨?_, ?_⟩
    · refine (Equiv.symm_apply_apply SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t)).symm ▸
        (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last q t ?_).2 ?_
      · rw [ht₀]
        exact hc Q₂ h₂
      · rw [ht₁]
        exact hc Q₁ h₁
    · let v := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry Q₁ ≫ q)
      refine isIso_homMk_of_edge_eq (Edge.id v) _ ?_ (by
        rw [HomotopyCategory.homMk_id]; infer_instance)
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp (stdSimplex.δ (2 : Fin 3) ≫ t) q)
      rw [Category.assoc, ht, ← Category.assoc, hσ, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
      rfl

/-! ### Cylinders of arrows -/

section Cylinder

variable {T K Y Z : SSet.{u}} {f g : K ⟶ Y}

/-- A natural transformation `H : f ⟶ g` gives, for every family `J` of arrows of `K`, the family of
naturality squares of `H` at these arrows. -/
def arrowCylinder (H : SSet.Homotopy f g) (J : T ⟶ (ihom (Δ[1] : SSet.{u})).obj K) :
    T ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
  curry ((α_ _ _ _).inv ≫ (uncurry J ▷ (Δ[1] : SSet.{u})) ≫ H.h)

theorem ι₀_arrowCylinder (H : SSet.Homotopy f g) (J : T ⟶ (ihom (Δ[1] : SSet.{u})).obj K) :
    SSet.ι₀ ≫ arrowCylinder H J = J ≫ (ihom (Δ[1] : SSet.{u})).map f := by
  apply uncurry_injective
  rw [uncurry_natural_right, arrowCylinder, uncurry_natural_left, uncurry_curry]
  have h : ((Δ[1] : SSet.{u}) ◁ (SSet.ι₀ : T ⟶ _)) ≫ (α_ _ _ _).inv = SSet.ι₀ := rfl
  rw [← Category.assoc, h, ← Category.assoc, SSet.ι₀_comp, Category.assoc]
  exact congrArg (uncurry J ≫ ·) H.h₀

theorem ι₁_arrowCylinder (H : SSet.Homotopy f g) (J : T ⟶ (ihom (Δ[1] : SSet.{u})).obj K) :
    SSet.ι₁ ≫ arrowCylinder H J = J ≫ (ihom (Δ[1] : SSet.{u})).map g := by
  apply uncurry_injective
  rw [uncurry_natural_right, arrowCylinder, uncurry_natural_left, uncurry_curry]
  have h : ((Δ[1] : SSet.{u}) ◁ (SSet.ι₁ : T ⟶ _)) ≫ (α_ _ _ _).inv = SSet.ι₁ := rfl
  rw [← Category.assoc, h, ← Category.assoc, SSet.ι₁_comp, Category.assoc]
  exact congrArg (uncurry J ≫ ·) H.h₁

theorem arrowCylinder_endpoint (H : SSet.Homotopy f g) (J : T ⟶ (ihom (Δ[1] : SSet.{u})).obj K)
    (i : Fin 2) : arrowCylinder H J ≫ arrowEndpoint Y i =
      ((J ≫ arrowEndpoint K i) ▷ (Δ[1] : SSet.{u})) ≫ H.h := by
  have hev {A B : SSet.{u}} (e : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B) :
      e ≫ arrowEndpoint B i = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ uncurry e :=
    comp_evalAtVertex _ e
  rw [hev, hev, arrowCylinder, uncurry_curry, comp_whiskerRight, Category.assoc,
    ← Category.assoc _ (α_ _ _ _).inv]
  rfl

/-- The squares of `arrowCylinder` are naturality squares. -/
theorem isCartesianEdge_arrowCylinder [Y.Quasicategory] (H : SSet.Homotopy f g)
    (J : T ⟶ (ihom (Δ[1] : SSet.{u})).obj K)
    (h : ∀ {x y : K _⦋0⦌} (e : Edge x y),
      IsPullbackSquare ((SSet.yonedaEquiv.symm e.edge ▷ (Δ[1] : SSet.{u})) ≫ H.h)) (x : T _⦋0⦌) :
    IsCartesianEdge (arrowEndpoint Y 1) (intervalEdge x ≫ arrowCylinder H J) := by
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  let k : (Δ[1] : SSet.{u}) ⟶ K := lift (𝟙 _) (SSet.const x) ≫ uncurry J
  have hk : uncurry (intervalEdge x ≫ arrowCylinder H J) = (k ▷ (Δ[1] : SSet.{u})) ≫ H.h := by
    rw [uncurry_natural_left, arrowCylinder, uncurry_curry]
    rfl
  have := h (Edge.mk' (SSet.yonedaEquiv k))
  rw [hk]
  rwa [show (Edge.mk' (SSet.yonedaEquiv k)).edge = SSet.yonedaEquiv k from rfl,
    Equiv.symm_apply_apply] at this

end Cylinder

/-! ### Cylinders of pullback squares over the slice -/

section SectionCylinder

variable {X W : SSet.{u}} {U : X _⦋0⦌}

/-- Let `φ : X ⟶ W` be a functor and `s : o ⟶ φ(U)` an edge. A section cylinder is a natural family
of pullback squares
```
  R(V) ⟶ φ(V)
    ↓       ↓
    o  ⟶ φ(U)
```
where `V ⟶ U` runs through the slice over `U`. -/
structure IsSectionCylinder (φ : X ⟶ W) (s : (Δ[1] : SSet.{u}) ⟶ W)
    (Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W) : Prop where
  /-- The right sides are the images of the structure morphisms. -/
  right : SSet.ι₁ ≫ Q = overcategoryArrow (SSet.const U) ≫ (ihom (Δ[1] : SSet.{u})).map φ
  /-- The lower sides are `s`. -/
  bottom : Q ≫ arrowEndpoint W 1 = snd _ _ ≫ s
  /-- The squares are pullback squares. -/
  isCartesianEdge (x : (sliceOver U) _⦋0⦌) :
    IsCartesianEdge (arrowEndpoint W 1) (intervalEdge x ≫ Q)

/-- The functor `V ↦ R(V)` of a section cylinder. -/
abbrev cylinderFunctor (Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W) :
    sliceOver U ⟶ W :=
  SSet.ι₀ ≫ Q ≫ arrowEndpoint W 0

/-- The functor of a section cylinder is determined by `φ` and `s`. -/
theorem IsSectionCylinder.areHomotopic [W.Quasicategory]
    (hW : IsCartesianFibration (arrowEndpoint W 1)) {φ : X ⟶ W} {s : (Δ[1] : SSet.{u}) ⟶ W}
    {Q₁ Q₂ : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W}
    (h₁ : IsSectionCylinder φ s Q₁) (h₂ : IsSectionCylinder φ s Q₂) :
    AreHomotopic (cylinderFunctor Q₁) (cylinderFunctor Q₂) := by
  have h := areHomotopic_source_of_isCartesianEdge hW (h₁.bottom.trans h₂.bottom.symm)
    (h₁.right.trans h₂.right.symm) h₁.isCartesianEdge h₂.isCartesianEdge
  simpa only [Category.assoc] using h.comp_right (arrowEndpoint W 0)

/-- Functors which preserve pullback squares preserve section cylinders. -/
theorem IsSectionCylinder.map [W.Quasicategory] {W' : SSet.{u}} [W'.Quasicategory] {φ : X ⟶ W}
    {s : (Δ[1] : SSet.{u}) ⟶ W}
    {Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W}
    (h : IsSectionCylinder φ s Q) (G : W ⟶ W')
    (hG : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W, IsPullbackSquare σ → IsPullbackSquare (σ ≫ G)) :
    IsSectionCylinder (φ ≫ G) (s ≫ G) (Q ≫ (ihom (Δ[1] : SSet.{u})).map G) where
  right := by rw [← Category.assoc, h.right, Category.assoc, ← Functor.map_comp]
  bottom := by
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
      ← Category.assoc, h.bottom, Category.assoc]
  isCartesianEdge x := by
    have hx := h.isCartesianEdge x
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare] at hx ⊢
    rw [← Category.assoc, uncurry_natural_right]
    exact hG _ hx

theorem cylinderFunctor_map {W' : SSet.{u}}
    (Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W) (G : W ⟶ W') :
    cylinderFunctor (Q ≫ (ihom (Δ[1] : SSet.{u})).map G) = cylinderFunctor Q ≫ G := by
  rw [cylinderFunctor, Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
  simp only [cylinderFunctor, Category.assoc]

/-- **Existence of section cylinders.** If `o` is final, then the functor `V ↦ o ×_{φ(U)} φ(V)`
preserves all limits of a shape `K` for which `φ` preserves limits of shape `K ⋆ Δ⁰`. -/
theorem exists_isSectionCylinder [W.Quasicategory]
    (hW : IsCartesianFibration (arrowEndpoint W 1)) (φ : X ⟶ W) {o : W _⦋0⦌}
    (s : Edge o (φ.app (op ⦋0⦌) U)) (ho : IsFinal W o) :
    ∃ Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W,
      IsSectionCylinder φ (SSet.yonedaEquiv.symm s.edge) Q ∧
      ∀ (K : SSet.{u}) (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ sliceOver U), IsLimitDiagram q →
        (∀ r : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ⟶ X,
          IsLimitDiagram r → IsLimitDiagram (r ≫ φ)) →
        IsLimitDiagram (q ≫ cylinderFunctor Q) := by
  obtain ⟨P⟩ := nonempty_slicePullback hW s
  refine ⟨(pointSliceMap φ U ▷ (Δ[1] : SSet.{u})) ≫ P.square, ⟨?_, ?_, fun x ↦ ?_⟩,
    fun K q hq hφ ↦ ?_⟩
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, P.square_one,
      pointSliceMap_overcategoryArrow]
  · rw [Category.assoc, P.square_target, whiskerRight_snd_assoc]
  · have h := P.isCartesianEdge_square ((pointSliceMap φ U).app (op ⦋0⦌) x)
    rwa [← Category.assoc, lift_whiskerRight, SSet.const_comp]
  · have h := P.isLimitDiagram_comp_functor_projection ho
      (isLimitDiagram_comp_pointSliceMap φ U hq hφ)
    have h' : cylinderFunctor ((pointSliceMap φ U ▷ (Δ[1] : SSet.{u})) ≫ P.square) =
        pointSliceMap φ U ≫ P.functor ≫ simplicialOvercategoryProjection _ := by
      rw [cylinderFunctor, Category.assoc, ← Category.assoc, SSet.ι₀_comp, Category.assoc,
        ← Category.assoc SSet.ι₀, P.square_zero, Category.assoc, overcategoryArrow_source]
    rwa [h', ← Category.assoc]

/-- The functor of a section cylinder preserves the colimits which are preserved by `φ` and
universal in `W`. -/
theorem IsSectionCylinder.isColimitDiagram [W.Quasicategory] {φ : X ⟶ W}
    {s : (Δ[1] : SSet.{u}) ⟶ W}
    {Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W}
    (h : IsSectionCylinder φ s Q) {K : SSet.{u}}
    (hK : ∀ α : simplicialRightCone K ⟶ (ihom Δ[1]).obj W, IsCartesianTransformation α →
      IsColimitDiagram (α ≫ arrowEndpoint W 1) → IsColimitDiagram (α ≫ arrowEndpoint W 0))
    (q : simplicialRightCone K ⟶ sliceOver U) (hq : IsColimitDiagram (q ≫ sliceProj U ≫ φ)) :
    IsColimitDiagram (q ≫ cylinderFunctor Q) := by
  let P := Q ≫ arrowEndpoint W 0
  let α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj W := q ≫ curry ((β_ _ _).hom ≫ P)
  have hα (i : Fin 2) : α ≫ arrowEndpoint W i =
      q ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ P := by
    rw [Category.assoc]
    refine congrArg (q ≫ ·) ((comp_evalAtVertex _ _).trans ?_)
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]
  have h₀ : α ≫ arrowEndpoint W 0 = q ≫ cylinderFunctor Q := hα 0
  have h₁ : α ≫ arrowEndpoint W 1 = q ≫ sliceProj U ≫ φ := by
    refine (hα 1).trans (congrArg (q ≫ ·) ?_)
    change SSet.ι₁ ≫ Q ≫ arrowEndpoint W 0 = _
    rw [← Category.assoc, h.right, Category.assoc,
      LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
      overcategoryArrow_source]
  refine (congrArg (IsColimitDiagram (K := K)) h₀).mp (hK α ?_ (h₁ ▸ hq))
  rw [isCartesianTransformation_iff_cartesianEdges]
  intro e
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  let k : (Δ[1] : SSet.{u}) ⟶ sliceOver U := e ≫ q
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj W :=
    lift (snd _ _ ≫ k) (fst _ _) ≫ Q
  have hσ : uncurry (e ≫ α) = σ ≫ arrowEndpoint W 0 := by
    rw [← Category.assoc, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (· ≫ P) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [k]
  rw [hσ]
  refine isPullbackSquare_source_of_isCartesianEdge_sides (fun b ↦ ?_) ?_
  · have hb : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ σ =
        intervalEdge (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) ≫ Q := by
      rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
    rw [hb]
    exact h.isCartesianEdge _
  · rw [Category.assoc, h.bottom, lift_snd_assoc]
    exact SlicePullback.isPullbackSquare_fst s

end SectionCylinder

/-! ### Section cylinders and the unit -/

section Unit

variable {X W : SSet.{u}} [X.Quasicategory] [W.Quasicategory] {U : X _⦋0⦌}
  [(sliceOver U).Quasicategory] {r : X ⟶ sliceOver U}

/-- **Every functor on the slice comes from a section.** Let `F : X_{/U} ⟶ W` preserve pullback
squares. Then `F` is the functor of a section cylinder over the image of the unit `1 ⟶ r(U)`. -/
theorem exists_isSectionCylinder_of_functor (hX : IsCartesianFibration (arrowEndpoint X 1))
    (hfin : ∃ t, IsFinal X t) (η : AdjunctionUnitTransformation (sliceProj U) r) (hη : η.IsUnit)
    (F : sliceOver U ⟶ W)
    (hF : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ sliceOver U,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ F)) :
    ∃ Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W,
      IsSectionCylinder (r ≫ F) (SSet.yonedaEquiv.symm (homEdge η (sliceOne U)).edge ≫ F) Q ∧
        cylinderFunctor Q = F := by
  obtain ⟨ε, hηε, hε⟩ := exists_counit η hη
  let H : SSet.Homotopy (𝟙 _ ≫ F) ((sliceProj U ≫ r) ≫ F) := homotopyPostcomp F η
  refine ⟨arrowCylinder H (tautologicalArrow U), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ι₁_arrowCylinder, Category.assoc, Functor.map_comp, ← Category.assoc,
      tautologicalArrow_projection]
  · rw [arrowCylinder_endpoint, tautologicalArrow_target, homEdge_yoneda]
    change _ ≫ η.h ≫ F = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun k ↦ (k ≫ η.h) ≫ F) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  · refine isCartesianEdge_arrowCylinder H _ fun e ↦ ?_
    have h := hF _ (isPullbackSquare_unit U η ε hX hfin hηε hε e)
    rw [Category.assoc] at h
    exact h
  · rw [cylinderFunctor, ← Category.assoc, ι₀_arrowCylinder, Category.assoc,
      LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
      tautologicalArrow_source, Category.id_comp, Category.id_comp]

/-- The upper sides `R(V) ⟶ φ(V)` of a section cylinder. -/
@[expose] def IsSectionCylinder.homotopy {φ : X ⟶ W} {s : (Δ[1] : SSet.{u}) ⟶ W}
    {Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W}
    (h : IsSectionCylinder φ s Q) : SSet.Homotopy (cylinderFunctor Q) (sliceProj U ≫ φ) where
  h := Q ≫ arrowEndpoint W 0
  h₀ := rfl
  h₁ := by
    rw [← Category.assoc, h.right, Category.assoc,
      LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
      overcategoryArrow_source]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := sliceOver U)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

omit [X.Quasicategory] [(sliceOver U).Quasicategory] in
/-- The squares of a section cylinder and their sides. -/
theorem IsSectionCylinder.exists_square {φ : X ⟶ W} {o : W _⦋0⦌} {s : Edge o (φ.app (op ⦋0⦌) U)}
    {Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W}
    (h : IsSectionCylinder φ (SSet.yonedaEquiv.symm s.edge) Q) (V : (sliceOver U) _⦋0⦌) :
    ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W) (w : Edge ((cylinderFunctor Q).app (op ⦋0⦌) V) o),
      IsPullbackSquare σ ∧
        IsSquareWithSides σ w (homEdge h.homotopy V) s ((structEdge U V).map φ) := by
  let σ := uncurry (intervalEdge V ≫ Q)
  let k := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ
  have hside (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫
      σ = intervalEdge V ≫ Q ≫ arrowEndpoint W i :=
    (comp_evalAtVertex _ _).symm.trans (Category.assoc _ _ _)
  have htop : SSet.yonedaEquiv.symm (homEdge h.homotopy V).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ :=
    (homEdge_yoneda _ _).trans (hside 0).symm
  have hbottom : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm s.edge := by
    rw [hside, h.bottom, lift_snd_assoc, Category.id_comp]
  have h₀ : W.δ 1 (SSet.yonedaEquiv k) = (cylinderFunctor Q).app (op ⦋0⦌) V := by
    have hs := (homEdge h.homotopy V).δ_one_yonedaEquiv_symm
    rw [htop, stdSimplex.δ_one_eq_const, SSet.const_comp] at hs
    have hs' := congrArg SSet.yonedaEquiv hs
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hs'
    rw [edge_δ_one]
    exact hs'
  have h₁ : W.δ 0 (SSet.yonedaEquiv k) = o := by
    have hs := s.δ_one_yonedaEquiv_symm
    rw [← hbottom, stdSimplex.δ_one_eq_const, SSet.const_comp] at hs
    have hs' := congrArg SSet.yonedaEquiv hs
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hs'
    rw [edge_δ_zero]
    exact hs'
  refine ⟨σ, Edge.mk (SSet.yonedaEquiv k) h₀ h₁, ?_, ⟨?_, ?_, hbottom.symm, ?_⟩⟩
  · rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    exact h.isCartesianEdge V
  · exact Equiv.symm_apply_apply _ _
  · exact htop
  · let J := overcategoryArrow (SSet.const U : (Δ[0] : SSet.{u}) ⟶ X)
    have h₂ : SSet.yonedaEquiv.symm (structEdge U V).edge =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const V) ≫ uncurry J := by
      rw [← arrowVertexEdge_overcategoryArrow]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm _))) = _
      rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left,
        ← Category.assoc]
      refine congrArg (· ≫ uncurry J) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    have h₃ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const V) ≫ uncurry (SSet.ι₁ ≫ Q) := by
      change _ ≫ uncurry (intervalEdge V ≫ Q) = _
      rw [uncurry_natural_left, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ uncurry Q) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rfl
    refine ((SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (· ≫ φ) h₂)).trans ?_
    rw [h₃, h.right, uncurry_natural_right, Category.assoc]

/-- **The functor of a section cylinder on objects `r(x)`.** Let `φ` preserve pullback squares and
the final object. The functor `R` of a section cylinder of `φ` at `s : o ⟶ φ(U)`, where `o` is
final, satisfies `R ∘ r ≃ φ`, and this equivalence takes `R(1) ⟶ R(r(U))` to `s`. -/
theorem IsSectionCylinder.exists_homotopy (hX : IsCartesianFibration (arrowEndpoint X 1))
    {t : X _⦋0⦌} (ht : IsFinal X t) (η : AdjunctionUnitTransformation (sliceProj U) r)
    (hη : η.IsUnit) {φ : X ⟶ W}
    (hφ : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare σ → IsPullbackSquare (σ ≫ φ))
    (hφt : IsFinal W (φ.app (op ⦋0⦌) t)) {o : W _⦋0⦌} (ho : IsFinal W o)
    {s : Edge o (φ.app (op ⦋0⦌) U)}
    {Q : sliceOver U ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj W}
    (h : IsSectionCylinder φ (SSet.yonedaEquiv.symm s.edge) Q)
    (α : Edge (sliceOne U) (r.app (op ⦋0⦌) U)) (hα : α.edge = (homEdge η (sliceOne U)).edge) :
    ∃ (e : SSet.Homotopy (r ≫ cylinderFunctor Q) φ)
      (w : Edge ((cylinderFunctor Q).app (op ⦋0⦌) (sliceOne U)) o),
      (∀ x, IsIso (homMk (homEdge e x))) ∧ IsIso (homMk w) ∧
        homMk (α.map (cylinderFunctor Q)) ≫ homMk (homEdge e U) = homMk w ≫ homMk s := by
  obtain ⟨ε, hηε, hε⟩ := exists_counit η hη
  let H₁ : SSet.Homotopy (r ≫ cylinderFunctor Q) (r ≫ sliceProj U ≫ φ) :=
    homotopyPrecomp r h.homotopy
  let H₂ : SSet.Homotopy (r ≫ sliceProj U ≫ φ) φ := homotopyPostcomp φ ε
  obtain ⟨e, he⟩ := exists_homotopy_comp H₁ H₂
  have he' (x : X _⦋0⦌) : homMk (homEdge e x) =
      homMk (homEdge h.homotopy (r.app (op ⦋0⦌) x)) ≫ homMk ((homEdge ε x).map φ) :=
    (he x).symm.trans (congrArg₂ (· ≫ ·)
      (congrArg homMk (homEdge_homotopyPrecomp r h.homotopy x))
      (congrArg homMk (homEdge_homotopyPostcomp φ ε x)))
  obtain ⟨σ, w, hσ, hσ'⟩ := h.exists_square (sliceOne U)
  refine ⟨e, w, fun x ↦ ?_, ?_, ?_⟩
  · rw [he']
    obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
    obtain ⟨ut, -⟩ := exists_homMk_eq (ht'.from (HomotopyCategory.mk U))
    obtain ⟨xt, -⟩ := exists_homMk_eq (ht'.from (HomotopyCategory.mk x))
    obtain ⟨τ, hτ, hτ'⟩ := isPullbackSquare_counit U ε hX hε ht x ut xt
    obtain ⟨σ', w', hσ₁, hσ₂⟩ := h.exists_square (r.app (op ⦋0⦌) x)
    refine isIso_top_of_adjacent_isPullbackSquare hσ₂ (hτ'.comp φ) hσ₁ (hφ τ hτ) ?_
    obtain ⟨h₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ho).isTerminal_homotopyCategory
    obtain ⟨h₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hφt).isTerminal_homotopyCategory
    exact isIso_of_isTerminal h₁ h₂ _
  · refine isIso_top_of_isPullbackSquare hσ'.swap ((isPullbackSquare_swap σ).2 hσ) ?_
    have key {x : X _⦋0⦌} (k : Edge x U) (hk : k.edge = (Edge.id U).edge) :
        IsIso (homMk (k.map φ)) := by
      obtain rfl : x = U := k.src_eq.symm.trans ((congrArg (X.δ 1) hk).trans (Edge.id U).src_eq)
      obtain rfl := Edge.ext hk
      change IsIso ((mapHomotopyCategory φ).map (homMk (Edge.id x)))
      rw [HomotopyCategory.homMk_id]
      infer_instance
    exact key _ (overVertexEdgeStruct_overcategoryVertex _)
  · have key {x : X _⦋0⦌} (hx : (sliceProj U).app (op ⦋0⦌) (sliceOne U) = x)
        (α : Edge (sliceOne U) (r.app (op ⦋0⦌) x)) (hα : α.edge = (homEdge η (sliceOne U)).edge)
        (k : Edge x U) (hk : k.edge = (structEdge U (sliceOne U)).edge) :
        homMk (α.map (cylinderFunctor Q)) ≫ homMk (homEdge e x) ≫ homMk (k.map φ) =
          homMk w ≫ homMk s := by
      subst hx
      obtain rfl := Edge.ext hα
      obtain rfl := Edge.ext hk
      have h₁ : homMk ((homEdge η (sliceOne U)).map (cylinderFunctor Q)) ≫
          homMk (homEdge h.homotopy _) = homMk (homEdge h.homotopy (sliceOne U)) ≫
            homMk ((homEdge η (sliceOne U)).map (sliceProj U ≫ φ)) :=
        homEdge_naturality h.homotopy (homEdge η (sliceOne U))
      have h₂ : homMk ((homEdge η (sliceOne U)).map (sliceProj U ≫ φ)) ≫
          homMk ((homEdge ε ((sliceProj U).app (op ⦋0⦌) (sliceOne U))).map φ) = 𝟙 _ :=
        ((mapHomotopyCategory φ).map_comp _ _).symm.trans
          ((congrArg (mapHomotopyCategory φ).map (hηε (sliceOne U))).trans
            ((mapHomotopyCategory φ).map_id _))
      have h₃ := homMk_comp_eq_of_square hσ'.left hσ'.top hσ'.bottom hσ'.right
      refine Eq.trans ?_ h₃.symm
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      refine (congrArg (homMk ((homEdge η (sliceOne U)).map (cylinderFunctor Q)) ≫ ·)
        (he' _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.comp_id _))
    have h' := key (simplicialOvercategoryProjection_overcategoryVertex _) α hα (Edge.id U)
      (overVertexEdgeStruct_overcategoryVertex _).symm
    have hid : homMk ((Edge.id U).map φ) = 𝟙 _ :=
      (congrArg (mapHomotopyCategory φ).map (HomotopyCategory.homMk_id U)).trans
        ((mapHomotopyCategory φ).map_id _)
    rwa [hid, Category.comp_id] at h'

end Unit

end SliceClassification

end

end HigherToposTheory
