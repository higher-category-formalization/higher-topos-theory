module

public import HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
public import HigherToposTheory.Chapter6.OriginalHemisphereBoundaryAssembly
import all HigherToposTheory.Chapter6.OriginalHemisphereBoundaryAssembly
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.MonomorphismCriteria
public import HigherToposTheory.Chapter6.CechShiftedSquares
import all HigherToposTheory.Chapter6.CechShiftedSquares
public import HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.CechMonomorphism
public import HigherToposTheory.Chapter6.CechTruncation
import all HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SliceConnectivity
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
public import HigherToposTheory.Chapter6.RelativeHomotopyOriginalBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalBoundary
public import HigherToposTheory.Chapter4.SpacesColimitExistence
import all HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Pointed exactness in `Disc(X/x)` and the long exact sequence in `spaces.{u}`

This module develops the native quasicategorical exactness framework for
[HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
(April 2017, printed p. 660):

1. **Pointed objects, kernel pullback squares, and `IsExactPointedPair`** in any
   quasicategory `D` (specialized to `pointSlice C x` and `Disc(C/x)`):
   - Invariance of `IsEffectiveEpimorphism` and `IsExactPointedPair` under
     homotopy-category isomorphism squares (`isEffectiveEpimorphism_iff_of_iso_square`,
     `IsExactPointedPair.of_iso_square`).
   - Functorial preservation of `IsExactPointedPair` under left-exact functors
     preserving `N(Δ)ᵒᵖ`-colimits (`IsExactPointedPair.map`,
     `IsExactPointedPair.map_of_isLeftExact`).
   - Unconditional equivalence criterion: a morphism in any quasicategory that is
     both a monomorphism and an effective epimorphism is an equivalence
     (`isIso_of_isMonomorphism_of_isEffectiveEpimorphism`).
   - Auxiliary vanishing criterion for `0`-truncated objects
     (`IsExactPointedPair.isTruncatedObject_neg_two_of_ends`): if `t, A, C` are `(-2)`-truncated and
     `B` is `0`-truncated in an exact pointed pair `A → B → C`, then `B` is
     `(-2)`-truncated.
2. **Effective epimorphisms in `spaces.{u}`**:
   - Any point-surjective monomorphism in `spaces.{u}` is an equivalence
     (`isIso_spaces_of_isMonomorphism_of_pointSurjective`).
   - Any point-surjective morphism in `spaces.{u}` is an effective epimorphism
     (`isEffectiveEpimorphism_spaces_of_pointSurjective`), from HTT Corollary 7.2.1.15
     (`isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀`). The truncation step uses
     `isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀`.
3. **Long exact sequence in `spaces.{u}`**:
   - Unconditional strict Kan-slice long exactness package (`strictKan_longExactSequence`)
     combining all three positions for all `n ≥ 1`, the pointed-set tail at `n = 0`,
     and `degreeOneFiberComponentAction` orbit exactness.
   - A private conditional comparison of `OriginalTriangleBoundary.boundary` with the strict
     hemisphere restriction from `OriginalHemisphereBoundaryAssembly`. Under hypotheses that are
     not discharged here it gives an isomorphism square in the homotopy category; it does not
     transfer exactness to the native `Disc(spaces.{u}/x)` sequence of HTT Remark 6.5.1.5.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section PointedExactness

/-- A pointed object in a quasicategory `D` relative to a chosen base/terminal vertex `t`. -/
structure PointedVertex (D : SSet.{u}) (t : D _⦋0⦌) where
  obj : D _⦋0⦌
  point : Edge t obj

/-- A pointed morphism in `D` relative to `t`, preserving the basepoint in `D.HomotopyCategory`. -/
structure PointedMorphism {D : SSet.{u}} {t : D _⦋0⦌} (A B : PointedVertex D t) where
  edge : Edge A.obj B.obj
  pointed : HomotopyCategory.homMk A.point ≫ HomotopyCategory.homMk edge =
    HomotopyCategory.homMk B.point

/-- Map a pointed vertex along a simplicial map `F : D ⟶ E`. -/
@[simps]
def PointedVertex.map {D E : SSet.{u}} {t : D _⦋0⦌} (F : D ⟶ E) (A : PointedVertex D t) :
    PointedVertex E (F.app (op ⦋0⦌) t) where
  obj := F.app (op ⦋0⦌) A.obj
  point := A.point.map F

/-- Map a pointed morphism along a simplicial map `F : D ⟶ E`. -/
@[simps]
def PointedMorphism.map {D E : SSet.{u}} {t : D _⦋0⦌} {A B : PointedVertex D t}
    (F : D ⟶ E) (α : PointedMorphism A B) : PointedMorphism (A.map F) (B.map F) where
  edge := α.edge.map F
  pointed := by
    have h := congrArg (mapHomotopyCategory F).map α.pointed
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at h
    exact h

/-- A kernel pullback square for a pointed morphism `β : B ⟶ C` in a quasicategory `D`:
an edge `square : Δ¹ ⟶ Fun(Δ¹, D)` Cartesian for `arrowEndpoint D 1` exhibiting
`obj = B.obj ×_{C.obj} t` with left vertical leg `inclusion : obj ⟶ B.obj`, right vertical leg
`C.point : t ⟶ C.obj`, bottom edge `β.edge : B.obj ⟶ C.obj`, and top edge `toTerminal : obj ⟶ t`. -/
structure KernelSquare {D : SSet.{u}} {t : D _⦋0⦌} {B C : PointedVertex D t}
    (β : PointedMorphism B C) where
  obj : D _⦋0⦌
  inclusion : Edge obj B.obj
  toTerminal : Edge obj t
  square : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D
  isCartesian : IsCartesianEdge (arrowEndpoint D 1) square
  bottom_eq : square ≫ arrowEndpoint D 1 = SSet.yonedaEquiv.symm β.edge.edge
  top_eq : square ≫ arrowEndpoint D 0 = SSet.yonedaEquiv.symm toTerminal.edge
  left_eq : arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ square)) =
    SSet.yonedaEquiv.symm inclusion.edge
  right_eq : arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ square)) =
    SSet.yonedaEquiv.symm C.point.edge

/-- A composable pair of pointed morphisms `A --α--> B --β--> C` in a quasicategory `D` is
**exact at `B`** if `β` admits a kernel pullback square `K = B ×_C t` and `α` factors through
`K.inclusion : K ⟶ B` via an effective epimorphism `αBar : A ⟶ K`. -/
def IsExactPointedPair {D : SSet.{u}} {t : D _⦋0⦌} {A B C : PointedVertex D t}
    (α : PointedMorphism A B) (β : PointedMorphism B C) : Prop :=
  ∃ (K : KernelSquare β) (αBar : Edge A.obj K.obj),
    HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk K.inclusion =
      HomotopyCategory.homMk α.edge ∧
    IsEffectiveEpimorphism αBar

private theorem arrowEndpoint_postcomp_any {D E : SSet.{u}} (F : D ⟶ E) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint E i = arrowEndpoint D i ≫ F := by
  have hL : (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint E i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        uncurry ((ihom (Δ[1] : SSet.{u})).map F) := by
    rw [← curry_uncurry ((ihom (Δ[1] : SSet.{u})).map F), curry_arrowEndpoint, curry_uncurry]
    rfl
  have hR : arrowEndpoint D i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj D)) := by
    have h1 := curry_arrowEndpoint (f := uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj D))) i
    rw [curry_uncurry, Category.id_comp] at h1
    exact h1
  have hU : uncurry ((ihom (Δ[1] : SSet.{u})).map F) =
      uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj D)) ≫ F := by
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map F), uncurry_natural_right]
  rw [hL, hR, Category.assoc, hU]

private theorem arrowVertexEquiv_postcomp_any {D E : SSet.{u}} (F : D ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D) (i : Fin 2) :
    arrowVertexEquiv E (SSet.yonedaEquiv (stdSimplex.δ i ≫ e ≫ (ihom (Δ[1] : SSet.{u})).map F)) =
      arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ i ≫ e)) ≫ F := by
  rw [arrowVertexEquiv_δ_comp, arrowVertexEquiv_δ_comp, uncurry_natural_right, Category.assoc]

/-- A pullback-preserving map sends any `KernelSquare` to a `KernelSquare`. -/
def KernelSquare.map {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    {t : D _⦋0⦌} {B C : PointedVertex D t} {β : PointedMorphism B C}
    (K : KernelSquare β) {F : D ⟶ E}
    (hF : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F)) :
    KernelSquare (β.map F) where
  obj := F.app (op ⦋0⦌) K.obj
  inclusion := K.inclusion.map F
  toTerminal := K.toTerminal.map F
  square := K.square ≫ (ihom (Δ[1] : SSet.{u})).map F
  isCartesian := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    have hSq : arrowCoherentSquare (K.square ≫ (ihom (Δ[1] : SSet.{u})).map F) =
        arrowCoherentSquare K.square ≫ F := by
      simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
    rw [hSq]
    exact hF _ ((isCartesianEdge_arrowTarget_iff_isLimitDiagram K.square).1 K.isCartesian)
  bottom_eq := by
    rw [Category.assoc, arrowEndpoint_postcomp_any F 1, ← Category.assoc, K.bottom_eq,
      SSet.yonedaEquiv_symm_comp]
    rfl
  top_eq := by
    rw [Category.assoc, arrowEndpoint_postcomp_any F 0, ← Category.assoc, K.top_eq,
      SSet.yonedaEquiv_symm_comp]
    rfl
  left_eq := by
    rw [arrowVertexEquiv_postcomp_any F K.square 1, K.left_eq, SSet.yonedaEquiv_symm_comp]
    rfl
  right_eq := by
    rw [arrowVertexEquiv_postcomp_any F K.square 0, K.right_eq, SSet.yonedaEquiv_symm_comp]
    rfl

/-- Functorial preservation of `IsExactPointedPair` under a functor that preserves pullbacks,
is left exact at the source and kernel, and preserves `N(Δ)ᵒᵖ`-colimits (in particular, any
left-exact left adjoint `L : P(A) ⟶ X` or evaluation `ev_a : P(A) ⟶ spaces`). -/
theorem IsExactPointedPair.map {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    {t : D _⦋0⦌} {A B C : PointedVertex D t} {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β) {F : D ⟶ E}
    (hPb : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hLE : ∀ z : D _⦋0⦌, IsLeftExactAt F z)
    (hColim : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ D,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F)) :
    IsExactPointedPair (α.map F) (β.map F) := by
  obtain ⟨K, αBar, hFac, hEpi⟩ := h
  refine ⟨K.map hPb, αBar.map F, ?_, hEpi.map (hLE A.obj) (hLE K.obj) hColim⟩
  have h1 := congrArg (mapHomotopyCategory F).map hFac
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h1
  exact h1

/-- Left-exact colimit-preserving variant of `IsExactPointedPair.map`. -/
theorem IsExactPointedPair.map_of_isLeftExact {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    {t : D _⦋0⦌} {A B C : PointedVertex D t} {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β) {F : D ⟶ E}
    (hF : IsLeftExact F)
    (hPb : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hColim : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ D,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F)) :
    IsExactPointedPair (α.map F) (β.map F) :=
  h.map hPb (fun z ↦ hF.isLeftExactAt z) hColim

/-- Postcomposing an edge with an equivalence yields an equivalent object of `Fun(Δ¹, C)`. -/
theorem areHomotopic_of_comp_isIso_right {C : SSet.{u}} [C.Quasicategory]
    {a b c : C _⦋0⦌} {f : Edge a b} {e : Edge b c} {g : Edge a c}
    (σ : Edge.CompStruct f e g) (he : IsIso (HomotopyCategory.homMk e)) :
    AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge) := by
  let kOrd : Fin 2 × Fin 2 →o Fin 3 :=
    ⟨fun p ↦ if p.1 = 0 then 0 else if p.2 = 0 then 1 else 2, by
      rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩
      revert hx hy x y x' y'
      decide⟩
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    ordinalProductMap kOrd ≫ SSet.yonedaEquiv.symm σ.simplex
  have h₀ : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 2 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have h₁ : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have hv₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have hv₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = stdSimplex.δ 0 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have hsq := areHomotopic_of_square B (fun v ↦ by
    rcases stdSimplex_one_vertex_cases v with rfl | rfl
    · rw [← Category.assoc, hv₀, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [← Category.assoc, hv₁, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
      exact isEquivalenceEdge_yonedaEquiv_symm e he)
  rwa [← Category.assoc, ← Category.assoc, h₀, h₁, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, σ.d₁] at hsq

/-- Precomposing an edge with an equivalence yields an equivalent object of `Fun(Δ¹, C)`. -/
theorem areHomotopic_of_comp_isIso_left {C : SSet.{u}} [C.Quasicategory]
    {a b c : C _⦋0⦌} {e : Edge a b} {f : Edge b c} {g : Edge a c}
    (σ : Edge.CompStruct e f g) (he : IsIso (HomotopyCategory.homMk e)) :
    AreHomotopic (SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm f.edge) := by
  let kOrd : Fin 2 × Fin 2 →o Fin 3 :=
    ⟨fun p ↦ if p.1 = 1 then 2 else if p.2 = 0 then 0 else 1, by
      rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩
      revert hx hy x y x' y'
      decide⟩
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    ordinalProductMap kOrd ≫ SSet.yonedaEquiv.symm σ.simplex
  have h₀ : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have h₁ : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 0 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have hv₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = stdSimplex.δ 2 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have hv₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;>
      (with_unfolding_all rfl)
  have hsq := areHomotopic_of_square B (fun v ↦ by
    rcases stdSimplex_one_vertex_cases v with rfl | rfl
    · rw [← Category.assoc, hv₀, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂]
      exact isEquivalenceEdge_yonedaEquiv_symm e he
    · rw [← Category.assoc, hv₁, SSet.const_comp]
      exact isEquivalenceEdge_const _)
  rwa [← Category.assoc, ← Category.assoc, h₀, h₁, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁, σ.d₀] at hsq

/-- Effective epimorphisms are invariant under homotopy-category isomorphism squares. -/
theorem isEffectiveEpimorphism_iff_of_iso_square {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} (f : Edge a b) (g : Edge a' b')
    (eA : HomotopyCategory.mk a ≅ HomotopyCategory.mk a')
    (eB : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (hSq : HomotopyCategory.homMk f ≫ eB.hom = eA.hom ≫ HomotopyCategory.homMk g) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism g := by
  obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom eA.hom
  obtain ⟨v, hv⟩ := exists_edge_of_homotopyCategory_hom eB.hom
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom (HomotopyCategory.homMk f ≫ eB.hom)
  have huIso : IsIso (HomotopyCategory.homMk u) := hu.symm ▸ inferInstance
  have hvIso : IsIso (HomotopyCategory.homMk v) := hv.symm ▸ inferInstance
  obtain ⟨σ₁⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hv.symm ▸ hd.symm)
  obtain ⟨σ₂⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (hu.symm ▸ (hSq.symm.trans hd.symm))
  have h1 := areHomotopic_of_comp_isIso_right σ₁ hvIso
  have h2 := areHomotopic_of_comp_isIso_left σ₂ huIso
  exact isEffectiveEpimorphism_iff_of_areHomotopic (h1.trans h2)

/-- Evaluating the `0`-endpoint (source) or `1`-endpoint (target) of a vertex of `Fun(Δ¹, D)`
recovers the corresponding face of the underlying arrow. -/
private theorem point_comp_arrowEndpoint {D : SSet.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D) (i : Fin 2) :
    v ≫ arrowEndpoint D i =
      stdSimplex.δ (if i = 0 then (1 : Fin 2) else 0) ≫ arrowVertexEquiv D (SSet.yonedaEquiv v) := by
  rw [arrowEndpoint_of_point]
  fin_cases i
  · exact edgeEndpointPoint_zero _
  · exact edgeEndpointPoint_one _

/-- Existence of a `KernelSquare` in any quasicategory admitting pullbacks. -/
theorem exists_kernelSquare {D : SSet.{u}} [D.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint D 1))
    {t : D _⦋0⦌} {B C : PointedVertex D t} (β : PointedMorphism B C) :
    Nonempty (KernelSquare β) := by
  let ptV := (arrowVertexEquiv D).symm (SSet.yonedaEquiv.symm C.point.edge)
  have hPt : SSet.const ptV ≫ arrowEndpoint D 1 =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm β.edge.edge := by
    rw [point_comp_arrowEndpoint (SSet.const ptV) 1, SSet.yonedaEquiv_const]
    dsimp only [ptV]
    rw [Equiv.apply_symm_apply]
    change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm C.point.edge = _
    rw [C.point.δ_zero_yonedaEquiv_symm, β.edge.δ_zero_yonedaEquiv_symm]
  obtain ⟨F, hF0, hF1, hFCart⟩ := hPb.2 (SSet.yonedaEquiv.symm β.edge.edge)
    (SSet.const ptV) hPt
  let kRaw : D _⦋1⦌ := SSet.yonedaEquiv (arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)))
  let pRaw : D _⦋1⦌ := SSet.yonedaEquiv (F ≫ arrowEndpoint D 0)
  let kEdge := Edge.mk' kRaw
  let pEdge := Edge.mk' pRaw
  have hkTgt : D.δ 0 kRaw = B.obj := by
    dsimp only [kRaw]
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h1 := point_comp_arrowEndpoint (stdSimplex.δ (1 : Fin 2) ≫ F) 1
    change (stdSimplex.δ (1 : Fin 2) ≫ F) ≫ arrowEndpoint D 1 =
      stdSimplex.δ (0 : Fin 2) ≫ arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) at h1
    rw [← h1, Category.assoc, hF1, β.edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hpTgt : D.δ 0 pRaw = t := by
    dsimp only [pRaw]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc (stdSimplex.δ 0), hF0]
    have h1 := point_comp_arrowEndpoint (SSet.const ptV) 0
    change SSet.const ptV ≫ arrowEndpoint D 0 =
      stdSimplex.δ (1 : Fin 2) ≫ arrowVertexEquiv D (SSet.yonedaEquiv (SSet.const ptV)) at h1
    rw [SSet.yonedaEquiv_const] at h1
    dsimp only [ptV] at h1
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, C.point.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hkSrc_eq_hpSrc : D.δ 1 kRaw = D.δ 1 pRaw := by
    dsimp only [kRaw, pRaw]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    have h1 := point_comp_arrowEndpoint (stdSimplex.δ (1 : Fin 2) ≫ F) 0
    change (stdSimplex.δ (1 : Fin 2) ≫ F) ≫ arrowEndpoint D 0 =
      stdSimplex.δ (1 : Fin 2) ≫ arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) at h1
    rw [← h1, Category.assoc]
  refine ⟨⟨D.δ 1 kRaw, kEdge.ofEq rfl hkTgt, pEdge.ofEq hkSrc_eq_hpSrc.symm hpTgt,
    F, hFCart, hF1, ?_, ?_, ?_⟩⟩
  · change F ≫ arrowEndpoint D 0 = SSet.yonedaEquiv.symm pRaw
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  · change arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) =
      SSet.yonedaEquiv.symm kRaw
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  · rw [hF0, SSet.yonedaEquiv_const]
    dsimp only [ptV]
    exact Equiv.apply_symm_apply _ _

set_option maxHeartbeats 600000 in
/-- Two edges in a `KernelSquare` commute in the homotopy category:
`inclusion ≫ β = toTerminal ≫ C.point`. -/
theorem KernelSquare.comm {D : SSet.{u}} [D.Quasicategory]
    {t : D _⦋0⦌} {B C : PointedVertex D t} {β : PointedMorphism B C}
    (K : KernelSquare β) :
    HomotopyCategory.homMk K.inclusion ≫ HomotopyCategory.homMk β.edge =
      HomotopyCategory.homMk K.toTerminal ≫ HomotopyCategory.homMk C.point := by
  let Ta : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let Tb : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  have ext2 {f g : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      (h₁ : f ≫ fst _ _ = g ≫ fst _ _) (h₂ : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
    CartesianMonoidalCategory.hom_ext _ _ h₁ h₂
  have hmap {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
      (h : ∀ i : Fin 2, (SSet.yonedaEquiv f) i = (SSet.yonedaEquiv g) i) : f = g := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; exact h
  have ha₂ : stdSimplex.δ 2 ≫ Ta ≫ uncurry K.square = SSet.yonedaEquiv.symm K.inclusion.edge := by
    rw [← K.left_eq, arrowVertexEquiv_δ_comp, ← Category.assoc]
    congr 1; apply ext2 <;> simp only [Ta, comp_lift, lift_fst, lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have ha₀ : stdSimplex.δ 0 ≫ Ta ≫ uncurry K.square = SSet.yonedaEquiv.symm β.edge.edge := by
    rw [← K.bottom_eq, MonomorphismCriteria.curry_arrowEndpoint_eq, ← Category.assoc]
    congr 1; apply ext2 <;> simp only [Ta, comp_lift, lift_fst, lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hb₂ : stdSimplex.δ 2 ≫ Tb ≫ uncurry K.square = SSet.yonedaEquiv.symm K.toTerminal.edge := by
    rw [← K.top_eq, MonomorphismCriteria.curry_arrowEndpoint_eq, ← Category.assoc]
    congr 1; apply ext2 <;> simp only [Tb, comp_lift, lift_fst, lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hb₀ : stdSimplex.δ 0 ≫ Tb ≫ uncurry K.square = SSet.yonedaEquiv.symm C.point.edge := by
    rw [← K.right_eq, arrowVertexEquiv_δ_comp, ← Category.assoc]
    congr 1; apply ext2 <;> simp only [Tb, comp_lift, lift_fst, lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hdiag : stdSimplex.δ 1 ≫ Ta ≫ uncurry K.square = stdSimplex.δ 1 ≫ Tb ≫ uncurry K.square := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1; apply ext2 <;> simp only [Ta, Tb, comp_lift, lift_fst, lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  let dEdge : Edge K.obj C.obj :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ Ta ≫ uncurry K.square))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i
          with_unfolding_all rfl
        rw [h, Category.assoc, ha₂, K.inclusion.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i
          with_unfolding_all rfl
        rw [h, Category.assoc, ha₀, β.edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hA : Edge.CompStruct K.inclusion β.edge dEdge :=
    { simplex := SSet.yonedaEquiv (Ta ≫ uncurry K.square)
      d₂ := by
        change D.δ 2 (SSet.yonedaEquiv (Ta ≫ uncurry K.square)) = K.inclusion.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ha₂, Equiv.apply_symm_apply]
      d₀ := by
        change D.δ 0 (SSet.yonedaEquiv (Ta ≫ uncurry K.square)) = β.edge.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ha₀, Equiv.apply_symm_apply]
      d₁ := by
        change D.δ 1 (SSet.yonedaEquiv (Ta ≫ uncurry K.square)) = dEdge.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl }
  have hB : Edge.CompStruct K.toTerminal C.point dEdge :=
    { simplex := SSet.yonedaEquiv (Tb ≫ uncurry K.square)
      d₂ := by
        change D.δ 2 (SSet.yonedaEquiv (Tb ≫ uncurry K.square)) = K.toTerminal.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hb₂, Equiv.apply_symm_apply]
      d₀ := by
        change D.δ 0 (SSet.yonedaEquiv (Tb ≫ uncurry K.square)) = C.point.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hb₀, Equiv.apply_symm_apply]
      d₁ := by
        change D.δ 1 (SSet.yonedaEquiv (Tb ≫ uncurry K.square)) = dEdge.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← hdiag]; rfl }
  rw [HomotopyCategory.homMk_comp_homMk hA, HomotopyCategory.homMk_comp_homMk hB]

/-- Exactness of a pointed pair is invariant under homotopy-category isomorphism squares
preserving the basepoint when the target morphism also admits a kernel square (in particular
in any quasicategory with pullbacks). -/
theorem IsExactPointedPair.of_iso_square {D : SSet.{u}} [D.Quasicategory]
    {t : D _⦋0⦌} {A B C A' B' C' : PointedVertex D t}
    {α : PointedMorphism A B} {β : PointedMorphism B C}
    {α' : PointedMorphism A' B'} {β' : PointedMorphism B' C'}
    (h : IsExactPointedPair α β)
    (K' : KernelSquare β')
    (eA : HomotopyCategory.mk A.obj ≅ HomotopyCategory.mk A'.obj)
    (eB : HomotopyCategory.mk B.obj ≅ HomotopyCategory.mk B'.obj)
    (hα : HomotopyCategory.homMk α.edge ≫ eB.hom = eA.hom ≫ HomotopyCategory.homMk α'.edge)
    (hK : ∃ eK : HomotopyCategory.mk (h.choose.obj) ≅ HomotopyCategory.mk K'.obj,
      HomotopyCategory.homMk h.choose.inclusion ≫ eB.hom =
        eK.hom ≫ HomotopyCategory.homMk K'.inclusion) :
    IsExactPointedPair α' β' := by
  obtain ⟨αBar, hFac, hEpi⟩ := h.choose_spec
  obtain ⟨eK, heK⟩ := hK
  obtain ⟨αBar', hαBar'⟩ := exists_edge_of_homotopyCategory_hom (eA.inv ≫ HomotopyCategory.homMk αBar ≫ eK.hom)
  have hFac' : HomotopyCategory.homMk αBar' ≫ HomotopyCategory.homMk K'.inclusion =
      HomotopyCategory.homMk α'.edge := by
    calc HomotopyCategory.homMk αBar' ≫ HomotopyCategory.homMk K'.inclusion
        = (eA.inv ≫ HomotopyCategory.homMk αBar ≫ eK.hom) ≫ HomotopyCategory.homMk K'.inclusion := by
          rw [hαBar']
      _ = eA.inv ≫ HomotopyCategory.homMk αBar ≫ (eK.hom ≫ HomotopyCategory.homMk K'.inclusion) := by
          simp only [Category.assoc]
      _ = eA.inv ≫ (HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk h.choose.inclusion) ≫ eB.hom := by
          rw [← heK, Category.assoc]
      _ = eA.inv ≫ eA.hom ≫ HomotopyCategory.homMk α'.edge := by
          rw [hFac, hα]
      _ = HomotopyCategory.homMk α'.edge := by
          rw [← Category.assoc, eA.inv_hom_id, Category.id_comp]
  have hSq : HomotopyCategory.homMk αBar ≫ eK.hom = eA.hom ≫ HomotopyCategory.homMk αBar' := by
    calc HomotopyCategory.homMk αBar ≫ eK.hom
        = (eA.hom ≫ eA.inv) ≫ HomotopyCategory.homMk αBar ≫ eK.hom := by
          rw [eA.hom_inv_id, Category.id_comp]
      _ = eA.hom ≫ HomotopyCategory.homMk αBar' := by
          rw [Category.assoc, ← hαBar']
  exact ⟨K', αBar', hFac', (isEffectiveEpimorphism_iff_of_iso_square αBar αBar' eA eK hSq).1 hEpi⟩

/-- Every object of `Fun(Δ¹, C)` coming from `W.decalageTransformation` at `[n]` is the
last face map `d_{n+1} : W_{n+1} → W_n`. -/
private theorem arrowVertexEquiv_decalageTransformation_of_nat {C : SSet.{u}}
    (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    arrowVertexEquiv C (SSet.yonedaEquiv
      (SSet.const (augmentedSimplexVertex.{u} n) ≫ W.decalageTransformation)) =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (augmentedShiftProjection.{u}.app (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)))) :
          augmentedSimplicialObjectIndex.{u} _⦋1⦌) ≫ W := by
  rw [AugmentedSimplicialObjectIn.decalageTransformation, ← curry_natural_left,
    arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc, ← Category.assoc, lift_whiskerLeft,
    SSet.comp_const]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option maxHeartbeats 600000 in
/-- Restricting `arrowCoherentSquare E` to `Λ[2, 2]` recovers the cospan of its base and
target arrows. -/
private theorem simplicialJoinInr_arrowCoherentSquare_eq_cospanDiag {C : SSet.{u}}
    {a b : C _⦋0⦌} (f : Edge a b)
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hBase : E ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge)
    (hTgt : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E)) =
      SSet.yonedaEquiv.symm f.edge) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ arrowCoherentSquare E =
      cospanDiag f := by
  apply SSet.horn₂₂.isPushout.hom_ext
  · rw [cospanDiag, SSet.horn₂₂.isPushout.inl_desc, arrowCoherentSquare_eq]
    have hL : SSet.horn₂₂.ι₀₂ ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
      have h1 : (SSet.horn₂₂.ι₀₂ ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
          SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
        congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) productSquareCospan_first
      calc SSet.horn₂₂.ι₀₂ ≫
            simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (SSet.horn₂₂.ι₀₂ ≫
              simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
              cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
            simp only [Category.assoc]
        _ = SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := h1
        _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁]
            · simp [SSet.ι₁]
    calc SSet.horn₂₂.ι₀₂ ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry E
        = (SSet.horn₂₂.ι₀₂ ≫
            simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫ uncurry E := by
          simp only [Category.assoc]
      _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry E := by
          rw [hL]
      _ = SSet.yonedaEquiv.symm f.edge := by
          rw [← MonomorphismCriteria.curry_arrowEndpoint_eq E 1, hBase]
  · rw [cospanDiag, SSet.horn₂₂.isPushout.inr_desc, arrowCoherentSquare_eq]
    have hR : SSet.horn₂₂.ι₁₂ ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) := by
      have h1 : (SSet.horn₂₂.ι₁₂ ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
            (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
        congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) productSquareCospan_second
      calc SSet.horn₂₂.ι₁₂ ≫
            simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (SSet.horn₂₂.ι₁₂ ≫
              simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
              cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
            simp only [Category.assoc]
        _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
              (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := h1
        _ = lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    calc SSet.horn₂₂.ι₁₂ ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry E
        = (SSet.horn₂₂.ι₁₂ ≫
            simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫ uncurry E := by
          simp only [Category.assoc]
      _ = lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) ≫
            uncurry E := by
          rw [hR]
      _ = SSet.yonedaEquiv.symm f.edge := by
          rw [← arrowVertexEquiv_δ_comp E 0, hTgt]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In any quasicategory `C`, a morphism that is both a monomorphism and an effective
epimorphism is an equivalence. -/
theorem isIso_of_isMonomorphism_of_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (f : Edge a b) (hMono : IsMonomorphism f) (hEpi : IsEffectiveEpimorphism f) :
    IsIso (HomotopyCategory.homMk f) := by
  obtain ⟨V, hV, hRes⟩ := hEpi
  have hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun y ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj y.unop))).op)
      (fun y g ↦ by
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hWCNerve : IsWeaklyContractible (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    isWeaklyContractible_nerve_of_isInitial hInit
  have hWC : IsWeaklyContractible (simplexCategoryNerve.{u}).op := by
    have hIso : (simplexCategoryNerve.{u}).op ≅ nerve (AsSmall.{u} SimplexCategory)ᵒᵖ :=
      (nerveOpIso (AsSmall.{u} SimplexCategory)).symm
    exact (isWeaklyContractible_iff_of_iso hIso).2 hWCNerve
  -- Step 1: Since `f` is a monomorphism and the degree-1 square `E₀` of the Čech nerve `V` is
  -- a pullback of `f` along `f`, `minSquare f` is Cartesian, so `V₁ → V₀` is an equivalence.
  let f' : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  let E₀ : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫ V.decalageTransformation
  have hE₀Cart : IsCartesianEdge (arrowEndpoint C 1) E₀ :=
    CechShiftedSquares.isCartesianEdge_shiftedSquare_zero hV.1
  have hAug0 : augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) =
      augmentationEdgeMap := by
    apply SSet.yonedaEquiv.injective
    simp only [augmentedEdgeToEmpty, augmentationEdgeMap, Equiv.apply_symm_apply]
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (subsingleton_augIdx_hom _ _ (augmentationEdge_obj_degree.{u} 0)
      (augmentationEdge_obj_degree.{u} 1)).elim _ _
  have hE₀base : E₀ ≫ arrowEndpoint C 1 = f' := by
    dsimp only [E₀, f']
    rw [Category.assoc, V.decalageTransformation_comp_arrowEndpoint_one, hAug0,
      augmentationEdgeMap_comp, hV.2]
  have hE₀tgt : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E₀)) = f' := by
    dsimp only [E₀, f']
    rw [← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫
        augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) =
        simplicialObjectAugmentationPoint := by
      apply SSet.yonedaEquiv.injective
      rw [hAug0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, augmentationEdge_δ_zero]
      rfl
    rw [h0, V.arrowVertexEquiv_decalageTransformation_augmentation, augmentationEdgeMap_comp, hV.2]
  have hMinCart : IsCartesianEdge (arrowEndpoint C 1) (minSquare f') := by
    have : (simplicialOvercategory (cospanDiag f)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hLimSq : IsLimitDiagram (arrowCoherentSquare E₀) :=
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram E₀).1 hE₀Cart
    have hInr : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ arrowCoherentSquare E₀ =
        cospanDiag f :=
      simplicialJoinInr_arrowCoherentSquare_eq_cospanDiag f E₀ hE₀base hE₀tgt
    let vQ := (simplicialOvercategoryVertexEquiv (cospanDiag f)).symm ⟨arrowCoherentSquare E₀, hInr⟩
    have hvQ : IsInfinityLimit (cospanDiag f) vQ := by
      rw [isInfinityLimit_iff_isLimitDiagram]
      simpa only [vQ, Equiv.apply_symm_apply] using hLimSq
    obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hvQ
      (selfPullbackVertex f)
    let eDiag : Edge (selfPullbackVertex f) vQ := Edge.mk e he₁ he₀
    have hδ := (isTruncatedMorphism_iff_diagonal (le_refl _) f hvQ eDiag).1 hMono
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, isTruncatedMorphism_neg_two_iff_isIso] at hδ
    have hiso : IsIso (HomotopyCategory.homMk eDiag) :=
      isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _) eDiag hδ
    rw [isCartesianEdge_minSquare_iff]
    have hfin : IsTruncatedObject (-2) vQ := (isTruncatedObject_neg_two_iff_isFinal _).2 hvQ
    exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso (asIso (HomotopyCategory.homMk eDiag)) (-2)).2 hfin)
  have hV10 : IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv
      (SSet.const (augmentedSimplexVertex.{u} 0) ≫ V.decalageTransformation))) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ E₀ =
        SSet.const (augmentedSimplexVertex.{u} 0) ≫ V.decalageTransformation := by
      dsimp only [E₀]; rw [← Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective
      rw [hAug0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, augmentationEdge_δ_one]
      rfl
    rw [← h1]
    have htgtEq : stdSimplex.δ (0 : Fin 2) ≫ E₀ = stdSimplex.δ (0 : Fin 2) ≫ minSquare f' := by
      apply SSet.yonedaEquiv.injective; apply (arrowVertexEquiv C).injective
      rw [hE₀tgt, arrowVertexEquiv_δ_zero_minSquare]
    have hbaseEq : E₀ ≫ arrowEndpoint C 1 = minSquare f' ≫ arrowEndpoint C 1 := by
      rw [hE₀base, minSquare_comp_arrowEndpoint_one]
    rw [isEquivalenceEdge_source_iff_of_isCartesianEdge hE₀Cart hMinCart htgtEq hbaseEq,
      arrowVertexEquiv_δ_one_minSquare]
    rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact isEquivalenceEdge_const a
  -- Step 2: By `isCartesianEdge_shiftedSquare_lastVertexEdge`, `V_{n+1} → V_n` is an equivalence
  -- for every `n : ℕ`.
  have hShiftIso (n : ℕ) : IsEquivalenceEdge (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (augmentedShiftProjection.{u}.app
        (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)))) :
          augmentedSimplicialObjectIndex.{u} _⦋1⦌) ≫ V) := by
    rw [← arrowVertexEquiv_decalageTransformation_of_nat V n]
    let En := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (CechShiftedSquares.lastVertexEdge.{u} n) :
      augmentedSimplicialObjectIndex.{u} _⦋1⦌) ≫ V.decalageTransformation
    have hCart := CechShiftedSquares.isCartesianEdge_shiftedSquare_lastVertexEdge hV.1 n
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ En =
        SSet.const (augmentedSimplexVertex.{u} 0) ≫ V.decalageTransformation := by
      dsimp only [En]; rw [← Category.assoc]; congr 1
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ En =
        SSet.const (augmentedSimplexVertex.{u} n) ≫ V.decalageTransformation := by
      dsimp only [En]; rw [← Category.assoc]; congr 1
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    rw [← hδ1]
    exact isEquivalenceEdge_source_of_isCartesianEdge hCart (by rw [hδ0]; exact hV10)
  -- Step 3: Deduce that `V` sends every morphism between non-empty ordinals in `N(Δ₊)ᵒᵖ`
  -- to an equivalence, hence `V.forget` sends every edge of `N(Δ)ᵒᵖ` to an equivalence.
  let Fh := mapHomotopyCategory V
  let augEdge {a' b' : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a' ⟶ b') :
      Edge (X := augmentedSimplicialObjectIndex.{u}) (ComposableArrows.mk₀ a')
        (ComposableArrows.mk₀ b') :=
    Edge.mk (X := augmentedSimplicialObjectIndex.{u}) (ComposableArrows.mk₁ g)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have hMap_mk₁_iso {a' b' : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a' ⟶ b') :
      IsEquivalenceEdge (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g :
          augmentedSimplicialObjectIndex.{u} _⦋1⦌) ≫ V) ↔
        IsIso (Fh.map (HomotopyCategory.homMk (augEdge g))) := by
    unfold IsEquivalenceEdge
    rw [mapHomotopyCategory_map_homMk]
    refine ⟨isIso_homMk_of_edge_eq _ _ ?_, isIso_homMk_of_edge_eq _ _ ?_⟩ <;>
      rw [Edge.mk'_edge, Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] <;> rfl
  have hComp {a' b' c' : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g₁ : a' ⟶ b') (g₂ : b' ⟶ c') :
      HomotopyCategory.homMk (augEdge g₁) ≫ HomotopyCategory.homMk (augEdge g₂) =
      HomotopyCategory.homMk (augEdge (g₁ ≫ g₂)) := by
    let σ : Edge.CompStruct (augEdge g₁) (augEdge g₂) (augEdge (g₁ ≫ g₂)) :=
      { simplex := ComposableArrows.mk₂ g₁ g₂
        d₂ := nerve.δ₂_mk₂_eq g₁ g₂
        d₀ := nerve.δ₀_mk₂_eq g₁ g₂
        d₁ := nerve.δ₁_mk₂_eq g₁ g₂ }
    exact HomotopyCategory.homMk_comp_homMk σ
  have hIdEdge (a' : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
      HomotopyCategory.homMk (augEdge (𝟙 a')) =
        𝟙 (HomotopyCategory.mk (X := augmentedSimplicialObjectIndex.{u})
          (ComposableArrows.mk₀ a')) := by
    have hE : augEdge (𝟙 a') = Edge.id (X := augmentedSimplicialObjectIndex.{u})
        (ComposableArrows.mk₀ a') := by
      apply Edge.ext
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
      · fin_cases i <;> rfl
      · change i < 1 at hi
        obtain rfl : i = 0 := by omega
        change 𝟙 a' = eqToHom _ ≫ 𝟙 a' ≫ eqToHom _
        simp
    rw [hE, HomotopyCategory.homMk_id]
  have hV_const_iso : ∀ (n : ℕ) (k : Fin (n + 1)),
      IsIso (Fh.map (HomotopyCategory.homMk (augEdge
        ((AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k))).op :
          (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
            op (AsSmall.up.obj (WithInitial.of ⦋0⦌)))))) := by
    intro n
    induction n with
    | zero =>
      intro k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      have hid : (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).op =
          𝟙 (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :
            (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) := by
        apply Quiver.Hom.unop_inj; apply ULift.ext
        exact SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
      rw [hid, hIdEdge (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)))]
      exact ⟨⟨𝟙 _, by rw [Category.comp_id]; exact Fh.map_id _,
        by rw [Category.id_comp]; exact Fh.map_id _⟩⟩
    | succ n ih =>
      let ι : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.Hom.mk Fin.castSuccOrderEmb.toOrderHom
      let r : ⦋n + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ (Fin.last n)
      have hιr : ι ≫ r = 𝟙 ⦋n⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
        exact Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
      let ιOp : (op (AsSmall.up.obj (WithInitial.of ⦋n + 1⦌)) :
            (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
          op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) :=
        (AsSmall.up.map (WithInitial.incl.map ι)).op
      let rOp : (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
            (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
          op (AsSmall.up.obj (WithInitial.of ⦋n + 1⦌)) :=
        (AsSmall.up.map (WithInitial.incl.map r)).op
      have hιIso : IsIso (Fh.map (HomotopyCategory.homMk (augEdge ιOp))) :=
        (hMap_mk₁_iso ιOp).1 (hShiftIso n)
      have hrι : rOp ≫ ιOp = 𝟙 _ := by
        apply Quiver.Hom.unop_inj; apply ULift.ext; exact hιr
      have hrIso : IsIso (Fh.map (HomotopyCategory.homMk (augEdge rOp))) := by
        have hcomp : Fh.map (HomotopyCategory.homMk (augEdge rOp)) ≫
            Fh.map (HomotopyCategory.homMk (augEdge ιOp)) = 𝟙 _ := by
          rw [← Functor.map_comp, hComp, hrι, hIdEdge]
          exact Fh.map_id _
        have : IsIso (Fh.map (HomotopyCategory.homMk (augEdge rOp)) ≫
            Fh.map (HomotopyCategory.homMk (augEdge ιOp))) := by rw [hcomp]; infer_instance
        exact IsIso.of_isIso_comp_right _ (Fh.map (HomotopyCategory.homMk (augEdge ιOp)))
      intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hfac : (AsSmall.up.map (WithInitial.incl.map
              (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))).op =
            rOp ≫ (AsSmall.up.map (WithInitial.incl.map
              (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))).op := by
          apply Quiver.Hom.unop_inj; apply ULift.ext
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          exact (Fin.predAbove_of_castSucc_lt (Fin.last n) (Fin.last (n + 1))
            (by rw [Fin.lt_def]; simp)).symm
        have hcomp : Fh.map (HomotopyCategory.homMk (augEdge rOp)) ≫
            Fh.map (HomotopyCategory.homMk (augEdge
              ((AsSmall.up.map (WithInitial.incl.map
                (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))).op :
                (op (AsSmall.up.obj (WithInitial.of ⦋n + 1⦌)) :
                  (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶ _))) =
            Fh.map (HomotopyCategory.homMk (augEdge
              ((AsSmall.up.map (WithInitial.incl.map
                (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))).op :
                (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
                  (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶ _))) := by
          rw [← Functor.map_comp, hComp, hfac]
        have := ih (Fin.last n)
        have : IsIso (Fh.map (HomotopyCategory.homMk (augEdge rOp)) ≫
            Fh.map (HomotopyCategory.homMk (augEdge
              ((AsSmall.up.map (WithInitial.incl.map
                (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))).op :
                (op (AsSmall.up.obj (WithInitial.of ⦋n + 1⦌)) :
                  (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶ _)))) := by rw [hcomp]; infer_instance
        exact IsIso.of_isIso_comp_left
          (Fh.map (HomotopyCategory.homMk (augEdge rOp))) _
      · have hfac : (AsSmall.up.map (WithInitial.incl.map
              (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j.castSucc))).op =
            ιOp ≫ (AsSmall.up.map (WithInitial.incl.map
              (SimplexCategory.const ⦋0⦌ ⦋n⦌ j))).op := by
          apply Quiver.Hom.unop_inj; apply ULift.ext
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          rfl
        rw [hfac, ← hComp, Functor.map_comp]
        have := ih j
        infer_instance
  -- Hence every 1-simplex of `(simplexCategoryNerve.{u}).op` maps to an equivalence under `V.forget`.
  have hForgetIso : ∀ e : ((simplexCategoryNerve.{u}).op) _⦋1⦌,
      IsIso (HomotopyCategory.homMk (Edge.mk' (V.forget.app (op ⦋1⦌) e))) := by
    intro e
    let eN : (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) _⦋1⦌ :=
      (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋1⦌) e
    obtain ⟨X₀, X₁, g, hg⟩ := ComposableArrows.mk₁_surjective eN
    let m := (AsSmall.down.obj X₁.unop).len
    let n := (AsSmall.down.obj X₀.unop).len
    let φ : ⦋m⦌ ⟶ ⦋n⦌ := eqToHom (SimplexCategory.ext rfl) ≫ g.unop.down ≫
      eqToHom (SimplexCategory.ext rfl)
    let gAug : (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
          (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
        op (AsSmall.up.obj (WithInitial.of ⦋m⦌)) :=
      (AsSmall.up.map (WithInitial.incl.map φ)).op
    have hVedge : V.forget.app (op ⦋1⦌) e = V.app (op ⦋1⦌) (ComposableArrows.mk₁ gAug) := by
      have h1 : V.forget = (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
          nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op ≫ V := by
        rw [AugmentedSimplicialObjectIn.forget_eq, simplicialObjectAugmentationInclusion_eq,
          Category.assoc]
      rw [h1]
      change V.app (op ⦋1⦌) ((nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙
        AsSmall.up).op).app (op ⦋1⦌) eN) = V.app (op ⦋1⦌) (ComposableArrows.mk₁ gAug)
      congr 1
      rw [hg]
      cases X₀ with | op X₀ => cases X₀ with | up X₀ =>
      cases X₁ with | op X₁ => cases X₁ with | up X₁ =>
      cases X₀; cases X₁
      have hφ : φ = g.unop.down := by simp [φ]
      have hgAug : gAug = (AsSmall.up.map (WithInitial.incl.map g.unop.down)).op := by
        dsimp only [gAug]; rw [hφ]
      rw [hgAug]
      refine ComposableArrows.ext₁ rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    have hgIso : IsIso (Fh.map (HomotopyCategory.homMk (augEdge gAug))) := by
      let c0 : (op (AsSmall.up.obj (WithInitial.of ⦋m⦌)) :
            (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
          op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
        (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0))).op
      let c1 : (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
            (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
          op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
        (AsSmall.up.map (WithInitial.incl.map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ (φ.toOrderHom 0)))).op
      have hfac : gAug ≫ c0 = c1 := by
        apply Quiver.Hom.unop_inj; apply ULift.ext
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi; rfl
      have hcomp : Fh.map (HomotopyCategory.homMk (augEdge gAug)) ≫
          Fh.map (HomotopyCategory.homMk (augEdge c0)) =
          Fh.map (HomotopyCategory.homMk (augEdge c1)) := by
        rw [← Functor.map_comp, hComp, hfac]
      have := hV_const_iso m 0
      have := hV_const_iso n (φ.toOrderHom 0)
      have : IsIso (Fh.map (HomotopyCategory.homMk (augEdge gAug)) ≫
          Fh.map (HomotopyCategory.homMk (augEdge c0))) := by rw [hcomp]; infer_instance
      exact IsIso.of_isIso_comp_right _
        (Fh.map (HomotopyCategory.homMk (augEdge c0)))
    rw [mapHomotopyCategory_map_homMk] at hgIso
    exact isIso_homMk_of_edge_eq _ _ (by rw [Edge.mk'_edge, Edge.map_edge, hVedge]; rfl)
      hgIso
  -- Step 4: Apply HTT Corollary 4.4.4.10(2) (`isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible`)
  -- to the simplicial resolution `V`, concluding that its augmentation edge `f` is an equivalence!
  have hCone := (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hWC
    V.forget hForgetIso (augmentedSimplicialObjectConeEquiv C V)
    (augmentedSimplicialObjectConeEquiv_inl V)).1 hRes
  let eAug : (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u})) _⦋1⦌ :=
    simplicialObjectAugmentationIso.inv.app (op ⦋1⦌) augmentationEdge
  have hAugVal : (augmentedSimplicialObjectConeEquiv C V).app (op ⦋1⦌) eAug = f.edge := by
    rw [augmentedSimplicialObjectConeEquiv_apply]
    change V.app (op ⦋1⦌)
      ((simplicialObjectAugmentationIso.inv ≫ simplicialObjectAugmentationIso.hom).app
        (op ⦋1⦌) augmentationEdge) = f.edge
    rw [simplicialObjectAugmentationIso.inv_hom_id]
    exact hV.2
  exact isIso_homMk_of_edge_eq _ _ (by rw [Edge.mk'_edge, hAugVal]) (hCone eAug)

/-- A strict vertex fiber of a Kan fibration from a `(-2)`-truncated Kan complex to a
`0`-truncated Kan complex is `(-1)`-truncated. -/
theorem isHomotopyTruncated_vertexFiber_neg_one_of_neg_two_to_zero
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p]
    (hX : IsHomotopyTruncated (-2) X) (hY : IsHomotopyTruncated 0 Y) (y : Y _⦋0⦌) :
    IsHomotopyTruncated (-1) (pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
  let F := pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : F.KanComplex := kanComplex_vertexFiber p y
  have hF0 : IsHomotopyTruncated 0 F :=
    isHomotopyTruncated_pullback_of_fibration (IsPullback.of_hasPullback p (SSet.const y))
      (hX.mono (by omega)) (isHomotopyTruncated_stdSimplex_zero 0) hY
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by omega
    subst hm1
    -- Extend `a ≫ fst : ∂Δ[1] ⟶ X` to an edge `e : Δ[1] ⟶ X`.
    obtain ⟨e, he⟩ := hX.exists_simplex_extension 1 (by omega)
      (a ≫ pullback.fst p (SSet.const y))
    have hep : (boundary 1).ι ≫ e ≫ p = SSet.const y := by
      rw [← Category.assoc, he, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
    have hδp (i : Fin 2) : stdSimplex.δ i ≫ e ≫ p = SSet.const y := by
      have := congrArg (boundary.ι i ≫ ·) hep
      simpa only [← Category.assoc, boundary.ι_ι, SSet.comp_const] using this
    -- Build `g : ∂Δ[2] ⟶ Y` with faces `(const y, e ≫ p, const y)`.
    let fY : Fin 3 → ((Δ[1] : SSet.{u}) ⟶ Y) :=
      Fin.cases (SSet.const y) (Fin.cases (e ≫ p) (fun _ ↦ SSet.const y))
    have hcov2 : ∀ {n : ℕ} (x : (boundary 2 : SSet.{u}) _⦋n⦌),
        ∃ i : Fin 3, True ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := fun x ↦ by
      obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.val).1 x.prop
      exact ⟨i, trivial, hi⟩
    have hcompatY : ∀ (i j : Fin 3), True → True → ∀ (hij : i < j),
        stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ fY i =
          stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ fY j := by
      intro i j _ _ hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · change stdSimplex.δ (0 : Fin 2) ≫ SSet.const y = stdSimplex.δ (0 : Fin 2) ≫ e ≫ p
        rw [SSet.comp_const, hδp 0]
      · change stdSimplex.δ (1 : Fin 2) ≫ SSet.const y = stdSimplex.δ (0 : Fin 2) ≫ SSet.const y
        rw [SSet.comp_const, SSet.comp_const]
      · exact (Nat.not_lt_zero _ hij).elim
      · exact (lt_irrefl _ hij).elim
      · change stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = stdSimplex.δ (1 : Fin 2) ≫ SSet.const y
        rw [SSet.comp_const, hδp 1]
      · exact (Nat.not_lt_zero _ hij).elim
      · exact (by omega : ¬ (2 : ℕ) < 1) hij |>.elim
      · exact (lt_irrefl _ hij).elim
    let g : (boundary 2 : SSet.{u}) ⟶ Y := subcomplexDescFaces (boundary 2) (fun _ ↦ True)
      hcov2 fY hcompatY
    have hg_face (i : Fin 3) : boundary.ι i ≫ g = fY i :=
      subcomplexDescFaces_comp (boundary 2) (fun _ ↦ True) hcov2 fY hcompatY i trivial
        (boundary.ι i) (boundary.ι_ι i)
    -- Extend `g` to `H : Δ[2] ⟶ Y` using `hY : IsHomotopyTruncated 0 Y`.
    obtain ⟨H, hH⟩ := hY.exists_simplex_extension 2 (by omega) g
    have hHface (i : Fin 3) : stdSimplex.δ i ≫ H = fY i := by
      rw [← boundary.ι_ι i, Category.assoc, hH, hg_face i]
    -- Build the `Λ[2, 0]` horn in `X` with `01 = const (v₀)` and `02 = e`.
    let v₀ : (Δ[0] : SSet.{u}) ⟶ X := stdSimplex.δ (1 : Fin 2) ≫ e
    let c₀ : (Δ[1] : SSet.{u}) ⟶ X := stdSimplex.isTerminalObj₀.from Δ[1] ≫ v₀
    have hc₀_src : stdSimplex.δ (1 : Fin 2) ≫ c₀ = stdSimplex.δ (1 : Fin 2) ≫ e := by
      dsimp only [c₀, v₀]; rw [← Category.assoc]
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ _) (𝟙 _), Category.id_comp]
    let hHorn : (horn 2 0 : SSet.{u}) ⟶ X := horn₂₀.isPushout.desc c₀ e hc₀_src
    have hHorn01 : horn₂₀.ι₀₁ ≫ hHorn = c₀ := horn₂₀.isPushout.inl_desc c₀ e hc₀_src
    have hHorn02 : horn₂₀.ι₀₂ ≫ hHorn = e := horn₂₀.isPushout.inr_desc c₀ e hc₀_src
    have hHorn_sq : hHorn ≫ p = (horn 2 0).ι ≫ H := by
      apply horn₂₀.isPushout.hom_ext
      · rw [← Category.assoc, hHorn01, ← Category.assoc, show horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι =
          stdSimplex.δ 2 by simp, hHface 2]
        dsimp only [c₀, v₀, fY]
        rw [Category.assoc, Category.assoc, hδp 1, SSet.comp_const]
        rfl
      · rw [← Category.assoc, hHorn02, ← Category.assoc, show horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι =
          stdSimplex.δ 1 by simp, hHface 1]
        rfl
    have hLift : HasLiftingProperty (horn 2 0).ι p :=
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance) _
        (SSet.modelCategoryQuillen.horn_ι_mem_J 2 0)
    obtain ⟨W⟩ := (hLift.sq_hasLift ⟨hHorn_sq⟩).exists_lift
    let e' : (Δ[1] : SSet.{u}) ⟶ X := stdSimplex.δ (0 : Fin 3) ≫ W.l
    have he'p : e' ≫ p = stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const y := by
      dsimp only [e']
      rw [Category.assoc, W.fac_right, hHface 0, SSet.comp_const]
      rfl
    refine ⟨pullback.lift e' (stdSimplex.isTerminalObj₀.from Δ[1]) he'p, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply boundary.hom_ext
      intro i
      rw [boundary.ι_ι_assoc]
      have hW2 : stdSimplex.δ (2 : Fin 3) ≫ W.l = c₀ := by
        rw [show stdSimplex.δ (2 : Fin 3) = horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι by simp,
          Category.assoc, W.fac_left, hHorn01]
      have hW1 : stdSimplex.δ (1 : Fin 3) ≫ W.l = e := by
        rw [show stdSimplex.δ (1 : Fin 3) = horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι by simp,
          Category.assoc, W.fac_left, hHorn02]
      fin_cases i
      · have h00 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
            (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 1 := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j
          with_unfolding_all rfl
        change (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ W.l =
          boundary.ι (0 : Fin 2) ≫ a ≫ pullback.fst p (SSet.const y)
        rw [h00, Category.assoc, hW1, ← boundary.ι_ι 0, Category.assoc, he]
      · have h10 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
            (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 2 := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j
          with_unfolding_all rfl
        change (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ W.l =
          boundary.ι (1 : Fin 2) ≫ a ≫ pullback.fst p (SSet.const y)
        rw [h10, Category.assoc, hW2]
        dsimp only [c₀, v₀]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ _) (𝟙 _),
          Category.id_comp, ← boundary.ι_ι 1, Category.assoc, he]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact hF0.exists_simplex_extension m (by omega) a

/-- Any morphism from a `(-2)`-truncated object to a `0`-truncated object in a quasicategory
is a monomorphism. -/
theorem isMonomorphism_of_isTruncatedObject_neg_two_zero {D : SSet.{u}} [D.Quasicategory]
    {a b : D _⦋0⦌} (ha : IsTruncatedObject (-2) a) (hb : IsTruncatedObject 0 b) (f : Edge a b) :
    IsMonomorphism f := by
  intro x
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x a).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x a
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x b
  have hxa : IsHomotopyTruncated (-2) (LeanFormalizations.Quasicategories.rightMappingSpace x a) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x a).hom) (-2)).1 (ha x)
  have hxb : IsHomotopyTruncated 0 (LeanFormalizations.Quasicategories.rightMappingSpace x b) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x b).hom) 0).1 (hb x)
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty (edgePostcompose x f)
  have : R.obj.KanComplex := R.kanComplex_obj
  have hR : IsHomotopyTruncated (-2) R.obj :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence R.hasSimplicialHomotopyInverse (-2)).1
      hxa
  exact (isTruncatedKanMap_iff_exists (-1) (edgePostcompose x f)).2
    ⟨R, fun y ↦ isHomotopyTruncated_vertexFiber_neg_one_of_neg_two_to_zero R.p hR hxb y⟩

/-- **Auxiliary vanishing criterion for exact pointed pairs.** (This is not HTT
Proposition 6.5.1.16(5).)
In any quasicategory `D`, if `A --α--> B --β--> C` is an exact pointed pair over a
`(-2)`-truncated base `t`, with `A` and `C` both `(-2)`-truncated and `B` `0`-truncated,
then `B` is `(-2)`-truncated. -/
theorem IsExactPointedPair.isTruncatedObject_neg_two_of_ends {D : SSet.{u}} [D.Quasicategory]
    {t : D _⦋0⦌} {A B C : PointedVertex D t} {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β)
    (ht : IsTruncatedObject (-2) t) (hA : IsTruncatedObject (-2) A.obj)
    (hB : IsTruncatedObject 0 B.obj) (hC : IsTruncatedObject (-2) C.obj) :
    IsTruncatedObject (-2) B.obj := by
  obtain ⟨K, αBar, -, hEpi⟩ := h
  have hCptIso : IsIso (HomotopyCategory.homMk C.point) :=
    (isTruncatedMorphism_neg_two_iff_isIso C.point).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism hC C.point).1 ht)
  have hCptEqv : IsEquivalenceEdge
      (arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ K.square))) := by
    rw [K.right_eq]
    exact isEquivalenceEdge_yonedaEquiv_symm C.point hCptIso
  have hIncEqv : IsEquivalenceEdge (SSet.yonedaEquiv.symm K.inclusion.edge) := by
    rw [← K.left_eq]
    exact isEquivalenceEdge_source_of_isCartesianEdge K.isCartesian hCptEqv
  have hIncIso : IsIso (HomotopyCategory.homMk K.inclusion) :=
    isIso_homMk_of_edge_eq _ _ (by rw [Edge.mk'_edge, Equiv.apply_symm_apply]) hIncEqv
  have hK0 : IsTruncatedObject 0 K.obj :=
    (isTruncatedObject_iff_of_iso (asIso (HomotopyCategory.homMk K.inclusion)) 0).2 hB
  have hMono : IsMonomorphism αBar :=
    isMonomorphism_of_isTruncatedObject_neg_two_zero hA hK0 αBar
  have hαBarIso : IsIso (HomotopyCategory.homMk αBar) :=
    isIso_of_isMonomorphism_of_isEffectiveEpimorphism αBar hMono hEpi
  have hAtoB : HomotopyCategory.mk A.obj ≅ HomotopyCategory.mk B.obj :=
    asIso (HomotopyCategory.homMk αBar) ≪≫ asIso (HomotopyCategory.homMk K.inclusion)
  exact (isTruncatedObject_iff_of_iso hAtoB (-2)).1 hA

end PointedExactness

section SpacesEffectiveEpimorphism

open LeanFormalizations.Quasicategories.KanHomotopyCategory

private theorem mapπ₀_eq_of_homotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : mapπ₀ f = mapπ₀ g := by
  funext c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk, mapπ₀_mk]
  let e : (Δ[1] : SSet.{u}) ⟶ Y :=
    lift (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h
  have he1 : Y.δ 1 (SSet.yonedaEquiv e) = f.app (op ⦋0⦌) x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) (𝟙 Δ[1]) =
        SSet.const x ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.comp_const]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, H.h₀, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have he0 : Y.δ 0 (SSet.yonedaEquiv e) = g.app (op ⦋0⦌) x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) (𝟙 Δ[1]) =
        SSet.const x ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, SSet.comp_const]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc, H.h₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact π₀.sound (Edge.mk (SSet.yonedaEquiv e) he1 he0)

private theorem mapπ₀_id_apply {X : SSet.{u}} (c : π₀ X) : mapπ₀ (𝟙 X) c = c := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk]; rfl

private theorem mapπ₀_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (c : π₀ X) :
    mapπ₀ (f ≫ g) c = mapπ₀ g (mapπ₀ f c) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]; rfl

private theorem mapπ₀_bijective_of_homotopyInverse {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) : Function.Bijective (mapπ₀ f) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · have h1 := congrFun (mapπ₀_eq_of_homotopy H₁) a
    have h2 := congrFun (mapπ₀_eq_of_homotopy H₁) b
    rw [mapπ₀_comp_apply, mapπ₀_id_apply] at h1 h2
    rw [← h1, ← h2, hab]
  · refine ⟨mapπ₀ g y, ?_⟩
    have h2 := congrFun (mapπ₀_eq_of_homotopy H₂) y
    rwa [mapπ₀_comp_apply, mapπ₀_id_apply] at h2

private theorem δ0_comp_joinStd10_inv :
    stdSimplex.δ (0 : Fin 3) ≫
      (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i
  · have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] :=
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv
    have hL : stdSimplex.δ (1 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hE := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv f) 0) hL
    have hA (f : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) 0 = (SSet.yonedaEquiv f) 0 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
    rw [hA, hA] at hE
    exact hE.symm
  · have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] :=
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv
    have hL : stdSimplex.δ (0 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hE := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv f) 0) hL
    have hA (f : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) 0 = (SSet.yonedaEquiv f) 1 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
    rw [hA, hA] at hE
    exact hE.symm

private theorem δ1_comp_joinStd10_inv :
    stdSimplex.δ (1 : Fin 3) ≫
      (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i
  · have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] :=
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv
    have hL : stdSimplex.δ (1 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hE := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv f) 0) hL
    have hA (f : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) 0 = (SSet.yonedaEquiv f) 0 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
    rw [hA, hA] at hE
    exact hE.symm
  · have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] :=
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv
    have hL : stdSimplex.δ (0 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hE := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv f) 0) hL
    have hA (f : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) 0 = (SSet.yonedaEquiv f) 1 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
    rw [hA, hA] at hE
    exact hE.symm

set_option maxHeartbeats 600000 in
private theorem homMk_eq_iff_π₀_rightMappingSpace {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e₁ e₂ : Edge x y) :
    HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ ↔
      π₀.mk ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e₁) =
        π₀.mk ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e₂) := by
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  constructor
  · intro h
    have hId : HomotopyCategory.homMk (Edge.id x) ≫ HomotopyCategory.homMk e₂ =
        HomotopyCategory.homMk e₁ := by
      rw [HomotopyCategory.homMk_id, Category.id_comp, h]
    obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hId
    let m : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
      (simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm σ.simplex
    have hmL : simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ m = SSet.const x := by
      dsimp only [m]
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      have h2 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) = stdSimplex.δ (2 : Fin 3) := by
        rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
      rw [h2, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, Edge.id_edge,
        ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    have hmR : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ m = SSet.const y := by
      dsimp only [m]
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      have h0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        rw [CosimplicialObject.δ, CosimplicialObject.δ, ← stdSimplex.map_comp]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [h0, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀,
        e₂.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    let eMap : (Δ[1] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y :=
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[1] x y).symm ⟨m, hmL, hmR⟩
    have hEnd (i : Fin 2) (e : Edge x y)
        (hi : (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m =
          SSet.yonedaEquiv.symm e.edge) :
        (LeanFormalizations.Quasicategories.rightMappingSpace x y).δ i (SSet.yonedaEquiv eMap) =
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x y).injective
      apply Subtype.ext
      have hLHS : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x y
            (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ i ≫ eMap)))).val =
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m := by
        rw [Equiv.symm_apply_apply,
          LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality]
        dsimp only [eMap]; rw [Equiv.apply_symm_apply]; rfl
      have hRHS : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x y
            (SSet.yonedaEquiv.symm
              ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e))).val =
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge := by
        dsimp only [LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv,
          Equiv.symm_trans_apply, Equiv.trans_apply]
        rw [Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        rfl
      rw [hLHS, hRHS, ← Iso.inv_comp_eq]
      exact hi
    have h1 : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m =
        SSet.yonedaEquiv.symm e₁.edge := by
      dsimp only [m]
      have h : (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom = stdSimplex.δ (1 : Fin 3) := by
        rw [← Category.assoc, ← δ1_comp_joinStd10_inv, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      calc (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm σ.simplex
          = ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (simplicialJoinStdIso 1 0).hom) ≫ SSet.yonedaEquiv.symm σ.simplex := by
            simp only [Category.assoc]
        _ = stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex := by rw [h]
        _ = SSet.yonedaEquiv.symm e₁.edge := by rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁]
    have h0 : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m =
        SSet.yonedaEquiv.symm e₂.edge := by
      dsimp only [m]
      have h : (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom = stdSimplex.δ (0 : Fin 3) := by
        rw [← Category.assoc, ← δ0_comp_joinStd10_inv, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      calc (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm σ.simplex
          = ((simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (simplicialJoinStdIso 1 0).hom) ≫ SSet.yonedaEquiv.symm σ.simplex := by
            simp only [Category.assoc]
        _ = stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex := by rw [h]
        _ = SSet.yonedaEquiv.symm e₂.edge := by rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
    exact π₀.sound (Edge.mk (SSet.yonedaEquiv eMap) (hEnd 1 e₁ h1) (hEnd 0 e₂ h0))
  · intro h
    obtain ⟨pe⟩ := exists_edge_of_sameComponent h
    let data := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[1] x y
      (SSet.yonedaEquiv.symm pe.edge)
    let σ : (Δ[2] : SSet.{u}) ⟶ C := (simplicialJoinStdIso 1 0).inv ≫ data.val
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (Edge.id x).edge := by
      dsimp only [σ]
      have hL : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl, CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i <;> rfl
      rw [← Category.assoc, hL]
      exact data.property.1.trans (by
        rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const])
    have hFace (i : Fin 2) (e : Edge x y)
        (he : (LeanFormalizations.Quasicategories.rightMappingSpace x y).δ i pe.edge =
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e)
        (k : Fin 3)
        (hk : stdSimplex.δ k ≫ (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :
        stdSimplex.δ k ≫ σ = SSet.yonedaEquiv.symm e.edge := by
      dsimp only [σ, data]
      rw [← Category.assoc, hk, Category.assoc]
      have hNat : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[1] x y
            (SSet.yonedaEquiv.symm pe.edge)).val =
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x y
            (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm pe.edge)).val :=
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality
          x y (stdSimplex.δ i) (SSet.yonedaEquiv.symm pe.edge)).symm
      rw [hNat, stdSimplex.δ_comp_yonedaEquiv_symm, he]
      have hRHS : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x y
            (SSet.yonedaEquiv.symm
              ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e))).val =
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge := by
        dsimp only [LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv,
          Equiv.symm_trans_apply, Equiv.trans_apply]
        rw [Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        rfl
      rw [hRHS, Iso.inv_hom_id_assoc]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₁.edge :=
      hFace 1 e₁ pe.src_eq 1 δ1_comp_joinStd10_inv
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₂.edge :=
      hFace 0 e₂ pe.tgt_eq 0 δ0_comp_joinStd10_inv
    have hComp : Edge.CompStruct (Edge.id x) e₂ e₁ :=
      { simplex := SSet.yonedaEquiv σ
        d₂ := by
          change C.δ 2 (SSet.yonedaEquiv σ) = (Edge.id x).edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, h2, Equiv.apply_symm_apply]
        d₀ := by
          change C.δ 0 (SSet.yonedaEquiv σ) = e₂.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, h0, Equiv.apply_symm_apply]
        d₁ := by
          change C.δ 1 (SSet.yonedaEquiv σ) = e₁.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply] }
    have hEq := HomotopyCategory.homMk_comp_homMk hComp
    rw [HomotopyCategory.homMk_id, Category.id_comp] at hEq
    exact hEq.symm

/-- Homotopic morphisms in a quasicategory have the same truncation level. -/
theorem isTruncatedMorphism_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    {c d : C _⦋0⦌} {f g : Edge c d}
    (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  have : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
    isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  have hId : HomotopyCategory.homMk (Edge.id c) ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk f := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, h]
  obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hId
  let m : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm σ.simplex
  have hmR : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ m = SSet.const d := by
    dsimp only [m]
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    have h0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [CosimplicialObject.δ, CosimplicialObject.δ, ← stdSimplex.map_comp]
      congr 1; ext i : 3; fin_cases i; rfl
    rw [h0, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀,
      g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let eOvMap : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialOvercategoryHomEquiv (SSet.const d) Δ[1]).symm ⟨m, hmR⟩
  have hEnd (i : Fin 2) (e : Edge c d)
      (hi : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge) :
      (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).δ i
        (SSet.yonedaEquiv eOvMap) = overcategoryVertex e := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (simplicialOvercategoryVertexEquiv (SSet.const d)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      simplicialOvercategoryHomEquiv_naturality]
    dsimp only [eOvMap]
    rw [Equiv.apply_symm_apply]
    exact hi
  have h1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge := by
    dsimp only [m]
    have hEq : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← δ1_comp_joinStd10_inv, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, hEq, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁]
  have h0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm g.edge := by
    dsimp only [m]
    have hEq : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← δ0_comp_joinStd10_inv, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, hEq, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
  let eOv : Edge (overcategoryVertex f) (overcategoryVertex g) :=
    Edge.mk (SSet.yonedaEquiv eOvMap) (hEnd 1 f h1) (hEnd 0 g h0)
  have hProj : (eOv.map (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))).edge =
      (Edge.id c).edge := by
    rw [Edge.map_edge]
    change (simplicialOvercategoryProjection _).app (op ⦋1⦌) (SSet.yonedaEquiv eOvMap) = _
    rw [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv]
    dsimp only [eOvMap]
    rw [Equiv.apply_symm_apply]
    dsimp only [m]
    rw [← Category.assoc, simplicialJoinStdIso_inl]
    have h2 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) = stdSimplex.δ (2 : Fin 3) := by
      rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i <;> rfl
    rw [h2, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, Equiv.apply_symm_apply]
  have hProjIso : IsIso (HomotopyCategory.homMk
      (eOv.map (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)))) :=
    isIso_homMk_of_edge_eq (Edge.id c)
      (eOv.map (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)))
      hProj.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hIso : IsIso (HomotopyCategory.homMk eOv) :=
    isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _)
      eOv hProjIso
  exact isTruncatedObject_iff_of_iso (asIso (HomotopyCategory.homMk eOv)) k

/-- The terminal one-point vertex of `spaces.{u}`. -/
abbrev spacesPoint : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}

/-- A morphism `f : x ⟶ y` in `spaces.{u}` is **point-surjective** if every global point
`* ⟶ y` in `spaces.{u}.HomotopyCategory` lifts along `f` to a global point `* ⟶ x`. -/
def PointSurjective {x y : spaces.{u} _⦋0⦌} (f : Edge x y) : Prop :=
  ∀ t : HomotopyCategory.mk spacesPoint.{u} ⟶ HomotopyCategory.mk y,
    ∃ s : HomotopyCategory.mk spacesPoint.{u} ⟶ HomotopyCategory.mk x,
      s ≫ HomotopyCategory.homMk f = t

/-- Every edge between `spaces.ofKan X` and `spaces.ofKan Y` in `spaces.{u}` is homotopic
to `spacesEdge g` for some Kan map `g : X.obj ⟶ Y.obj`. -/
theorem exists_spacesEdge_homMk_eq {X Y : KanCat.{u}}
    (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) :
    ∃ g : X.obj ⟶ Y.obj,
      HomotopyCategory.homMk e =
        @HomotopyCategory.homMk _ _ _ (spacesEdge (X := X.obj) (Y := Y.obj) g) := by
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  let : ((ihom X.obj).obj Y.obj).KanComplex := KanCat.kanComplex_sHom X Y
  let : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj)).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  let : (rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (spaces.ofKan X) (spaces.ofKan Y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let φ : (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj) ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y) :=
    spacesInternalHomToRightMapping X Y ≫ (rightMappingSpaceIso (spaces.ofKan X) (spaces.ofKan Y)).hom
  have hφ : HasSimplicialHomotopyInverse φ :=
    hasSimplicialHomotopyInverse_comp_of_kan (spacesInternalHomToRightMapping_homotopyInverse X Y)
      (hasSimplicialHomotopyInverse_of_isIso _)
  have hSurj : Function.Surjective (mapπ₀ φ) := (mapπ₀_bijective_of_homotopyInverse hφ).2
  let v : (LeanFormalizations.Quasicategories.rightMappingSpace
      (spaces.ofKan X) (spaces.ofKan Y)) _⦋0⦌ :=
    (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm e
  obtain ⟨c, hc⟩ := hSurj (π₀.mk v)
  obtain ⟨⟨t⟩, rfl⟩ := π₀.mk_surjective c
  let g : X.obj ⟶ Y.obj :=
    lift (𝟙 X.obj) (stdSimplex.isTerminalObj₀.from X.obj) ≫
      uncurry (SSet.yonedaEquiv.symm t : (Δ[0] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj)
  have ht : SSet.yonedaEquiv (curry (fst X.obj (Δ[0] : SSet.{u}) ≫ g) :
      (Δ[0] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj) = t := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_curry]
    dsimp only [g]
    rw [← Category.assoc]
    have h1 : fst X.obj (Δ[0] : SSet.{u}) ≫ lift (𝟙 X.obj) (stdSimplex.isTerminalObj₀.from X.obj) =
        𝟙 (X.obj ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, Category.id_comp]
  have hvEq : π₀.mk (φ.app (op ⦋0⦌) (ULift.up t)) = π₀.mk v := by
    simpa only [mapπ₀_mk] using hc
  have hEdgeEq : spacesEdge (X := X.obj) (Y := Y.obj) g =
      LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ (φ.app (op ⦋0⦌) (ULift.up t)) := by
    unfold spacesEdge
    rw [ht]
  refine ⟨g, ?_⟩
  rw [homMk_eq_iff_π₀_rightMappingSpace, hEdgeEq, Equiv.symm_apply_apply]
  exact hvEq.symm

set_option maxHeartbeats 1000000 in
/-- Composition of `spacesEdge` maps in `spaces.{u}.HomotopyCategory`. -/
private theorem homMk_spacesEdge_comp {A X Y : SSet.{u}}
    [A.KanComplex] [X.KanComplex] [Y.KanComplex] (u : A ⟶ X) (g : X ⟶ Y) :
    HomotopyCategory.homMk (spacesEdge u) ≫ HomotopyCategory.homMk (spacesEdge g) =
      HomotopyCategory.homMk (spacesEdge (u ≫ g)) := by
  obtain ⟨T⟩ := spacesEdge_enrichedTriangle (KanCat.of A) (KanCat.of X) (KanCat.of Y) g
  let u0 : ((ihom A).obj X) _⦋0⦌ :=
    SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ u) : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj X)
  let B := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom A).obj X)
  let bPt : (Δ[0] : SSet.{u + 1}) ⟶ B := SSet.const (ULift.up u0)
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u} :=
    lift (stdSimplex.isTerminalObj₀.from Δ[2] ≫ bPt) (𝟙 Δ[2]) ≫ T.triangle
  have hLift (k : Fin 3) :
      stdSimplex.δ k ≫ lift (stdSimplex.isTerminalObj₀.from Δ[2] ≫ bPt) (𝟙 Δ[2]) =
        lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ bPt) (𝟙 Δ[1]) ≫ (B ◁ stdSimplex.δ k) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, lift_fst, Category.assoc, whiskerLeft_fst]
      rw [← Category.assoc (stdSimplex.δ k),
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ k ≫ stdSimplex.isTerminalObj₀.from Δ[2])
          (stdSimplex.isTerminalObj₀.from Δ[1])]
    · simp only [comp_lift, lift_snd, Category.comp_id, lift_whiskerLeft, Category.id_comp]
  have hPrism {x y : spaces.{u} _⦋0⦌} (v : (LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌)
      (F : B ⟶ cylinderMappingFiber x y)
      (hF : bPt ≫ F = SSet.const v ≫ rightMappingSpaceToCylinderFiber x y) :
      lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ bPt) (𝟙 Δ[1]) ≫ cylinderFamilyPrism F =
        SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y v).edge := by
    have hL : lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ bPt) (𝟙 Δ[1]) =
        lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ (bPt ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hL, Category.assoc, ← cylinderFamilyPrism_precomp, hF,
      cylinderFamilyPrism_const_rightMapping, ← Category.assoc, lift_snd, Category.id_comp]
  have hF01 : bPt ≫ pointedRightCylinder (KanCat.of A) (KanCat.of X) =
      SSet.const ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm
        (spacesEdge u)) ≫ rightMappingSpaceToCylinderFiber _ _ := by
    simp only [bPt, pointedRightCylinder, rightMappingSpaceCylinderInclusion, ← Category.assoc]
    rw [SSet.const_comp, SSet.const_comp]
    congr 1
    unfold spacesEdge
    rw [Equiv.symm_apply_apply]
    rfl
  have hF12 : bPt ≫ (stdSimplex.isTerminalObj₀.from B ≫
        SSet.const (ULift.up (SSet.yonedaEquiv
          (curry (fst X (Δ[0] : SSet.{u}) ≫ g) : (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y))) ≫
        pointedRightCylinder (KanCat.of X) (KanCat.of Y)) =
      SSet.const ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm
        (spacesEdge g)) ≫ rightMappingSpaceToCylinderFiber _ _ := by
    simp only [bPt, pointedRightCylinder, rightMappingSpaceCylinderInclusion, ← Category.assoc]
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _ ≫ _) (𝟙 Δ[0]), Category.id_comp,
      SSet.const_comp, SSet.const_comp]
    congr 1
    unfold spacesEdge
    rw [Equiv.symm_apply_apply]
    rfl
  have huMap : ((ihom A).map g).app (op ⦋0⦌) u0 =
      SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ (u ≫ g)) :
        (Δ[0] : SSet.{u}) ⟶ (ihom A).obj Y) := by
    dsimp only [u0]
    rw [← SSet.yonedaEquiv_comp]
    congr 1
  have hF02 : bPt ≫ ((SSet.uliftFunctor.{u + 1, u}).map ((ihom A).map g) ≫
        pointedRightCylinder (KanCat.of A) (KanCat.of Y)) =
      SSet.const ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm
        (spacesEdge (u ≫ g))) ≫ rightMappingSpaceToCylinderFiber _ _ := by
    simp only [bPt, pointedRightCylinder, rightMappingSpaceCylinderInclusion, ← Category.assoc]
    rw [SSet.const_comp]
    have huLift : ((SSet.uliftFunctor.{u + 1, u}).map ((ihom A).map g)).app (op ⦋0⦌) (ULift.up u0) =
        ULift.up (SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ (u ≫ g)) :
          (Δ[0] : SSet.{u}) ⟶ (ihom A).obj Y)) :=
      congrArg ULift.up huMap
    rw [huLift, SSet.const_comp, SSet.const_comp]
    congr 1
    unfold spacesEdge
    rw [Equiv.symm_apply_apply]
    rfl
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (spacesEdge u).edge := by
    dsimp only [σ]
    rw [← Category.assoc, hLift 2, Category.assoc, T.edge₀₁]
    simpa only [Equiv.apply_symm_apply] using hPrism _ _ hF01
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (spacesEdge g).edge := by
    dsimp only [σ]
    rw [← Category.assoc, hLift 0, Category.assoc, T.edge₁₂]
    simpa only [Equiv.apply_symm_apply] using hPrism _ _ hF12
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (spacesEdge (u ≫ g)).edge := by
    dsimp only [σ]
    rw [← Category.assoc, hLift 1, Category.assoc, T.edge₀₂]
    simpa only [Equiv.apply_symm_apply] using hPrism _ _ hF02
  have hComp : Edge.CompStruct (spacesEdge u) (spacesEdge g) (spacesEdge (u ≫ g)) :=
    { simplex := SSet.yonedaEquiv σ
      d₂ := by
        change spaces.{u}.δ 2 (SSet.yonedaEquiv σ) = (spacesEdge u).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hd2, Equiv.apply_symm_apply]
      d₀ := by
        change spaces.{u}.δ 0 (SSet.yonedaEquiv σ) = (spacesEdge g).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hd0, Equiv.apply_symm_apply]
      d₁ := by
        change spaces.{u}.δ 1 (SSet.yonedaEquiv σ) = (spacesEdge (u ≫ g)).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hd1, Equiv.apply_symm_apply] }
  exact HomotopyCategory.homMk_comp_homMk hComp

set_option maxHeartbeats 600000 in
/-- For a map `g : X ⟶ Y` between Kan complexes, `spacesEdge g` is point-surjective
if and only if `mapπ₀ g` is surjective. -/
theorem pointSurjective_spacesEdge_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (g : X ⟶ Y) :
    PointSurjective (spacesEdge g) ↔ Function.Surjective (mapπ₀ g) := by
  let pt : KanCat.{u} := onePointSpace.{u}
  have : pt.obj.KanComplex := pt.property
  have hPtTerm : IsTerminal pt.obj := Functor.isTerminalConst _ Types.isTerminalPUnit
  let isoPt (Z : SSet.{u}) : Z ≅ (ihom pt.obj).obj Z :=
    { hom := curry (snd pt.obj Z)
      inv := lift (hPtTerm.from _) (𝟙 _) ≫ (ihom.ev pt.obj).app Z
      hom_inv_id := by
        change curry (snd pt.obj Z) ≫ lift (hPtTerm.from _) (𝟙 _) ≫ (ihom.ev pt.obj).app Z = 𝟙 Z
        have hl2 : curry (snd pt.obj Z) ≫ lift (hPtTerm.from ((ihom pt.obj).obj Z)) (𝟙 _) =
            lift (hPtTerm.from Z) (𝟙 Z) ≫ (pt.obj ◁ curry (snd pt.obj Z)) := by
          apply CartesianMonoidalCategory.hom_ext
          · exact hPtTerm.hom_ext _ _
          · simp
        rw [← Category.assoc, hl2, Category.assoc]
        have hu : (pt.obj ◁ curry (snd pt.obj Z)) ≫ (ihom.ev pt.obj).app Z = snd pt.obj Z := by
          simp
        rw [hu]
        exact lift_snd _ _
      inv_hom_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
        have h1 : (pt.obj ◁ (lift (hPtTerm.from ((ihom pt.obj).obj Z)) (𝟙 _) ≫
              (ihom.ev pt.obj).app Z)) ≫ snd pt.obj Z =
            snd pt.obj ((ihom pt.obj).obj Z) ≫ lift (hPtTerm.from _) (𝟙 _) ≫
              (ihom.ev pt.obj).app Z := by
          rw [whiskerLeft_snd]
        rw [h1]
        have h2 : snd pt.obj ((ihom pt.obj).obj Z) ≫
            lift (hPtTerm.from ((ihom pt.obj).obj Z)) (𝟙 _) = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext
          · exact hPtTerm.hom_ext _ _
          · simp
        rw [← Category.assoc, h2, Category.id_comp] }
  have hPtEdge {Z : SSet.{u}} [Z.KanComplex] (u v : pt.obj ⟶ Z) :
      HomotopyCategory.homMk (spacesEdge u) = HomotopyCategory.homMk (spacesEdge v) ↔
        π₀.mk (u.app (op ⦋0⦌) PUnit.unit) = π₀.mk (v.app (op ⦋0⦌) PUnit.unit) := by
    let : ((ihom pt.obj).obj Z).KanComplex := KanCat.kanComplex_sHom pt (KanCat.of Z)
    let : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom pt.obj).obj Z)).KanComplex :=
      (kanComplex_ulift_iff _).2 inferInstance
    let : (rightMappingSpace (spaces.ofKan pt) (spaces.ofKan (KanCat.of Z))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (spaces.ofKan pt) (spaces.ofKan (KanCat.of Z))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let φ := spacesInternalHomToRightMapping pt (KanCat.of Z) ≫
      (rightMappingSpaceIso (spaces.ofKan pt) (spaces.ofKan (KanCat.of Z))).hom
    have hφ : HasSimplicialHomotopyInverse φ :=
      hasSimplicialHomotopyInverse_comp_of_kan
        (spacesInternalHomToRightMapping_homotopyInverse pt (KanCat.of Z))
        (hasSimplicialHomotopyInverse_of_isIso _)
    have hφBij : Function.Bijective (mapπ₀ φ) := mapπ₀_bijective_of_homotopyInverse hφ
    have hEv (w : pt.obj ⟶ Z) :
        (isoPt Z).inv.app (op ⦋0⦌)
          (SSet.yonedaEquiv (curry (fst pt.obj (Δ[0] : SSet.{u}) ≫ w) :
            (Δ[0] : SSet.{u}) ⟶ (ihom pt.obj).obj Z)) =
        w.app (op ⦋0⦌) PUnit.unit := by
      have h1 : curry (fst pt.obj (Δ[0] : SSet.{u}) ≫ w) ≫ (isoPt Z).inv =
          hPtTerm.from (Δ[0] : SSet.{u}) ≫ w := by
        dsimp only [isoPt]
        have hl : curry (fst pt.obj (Δ[0] : SSet.{u}) ≫ w) ≫ lift (hPtTerm.from _) (𝟙 _) =
            lift (hPtTerm.from Δ[0]) (𝟙 Δ[0]) ≫
              (pt.obj ◁ curry (fst pt.obj (Δ[0] : SSet.{u}) ≫ w)) := by
          apply CartesianMonoidalCategory.hom_ext
          · exact hPtTerm.hom_ext _ _
          · simp
        rw [← Category.assoc, hl, Category.assoc]
        have hu : (pt.obj ◁ curry (fst pt.obj (Δ[0] : SSet.{u}) ≫ w)) ≫ (ihom.ev pt.obj).app Z =
            fst pt.obj (Δ[0] : SSet.{u}) ≫ w := by
          simp
        rw [hu, ← Category.assoc, lift_fst]
      have h2 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Z ↦ SSet.yonedaEquiv f) h1
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h2
      exact h2
    have hComp (w : pt.obj ⟶ Z) :
        π₀.mk (w.app (op ⦋0⦌) PUnit.unit) =
          mapπ₀ (isoPt Z).inv
            (π₀.mk (SSet.yonedaEquiv (curry (fst pt.obj (Δ[0] : SSet.{u}) ≫ w) :
              (Δ[0] : SSet.{u}) ⟶ (ihom pt.obj).obj Z))) := by
      rw [mapπ₀_mk, hEv w]
    have hUlift (a b : ((ihom pt.obj).obj Z) _⦋0⦌) :
        π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom pt.obj).obj Z)) (ULift.up a) =
          π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom pt.obj).obj Z)) (ULift.up b) ↔
          π₀.mk a = π₀.mk b := by
      constructor
      · intro h
        obtain ⟨e⟩ := exists_edge_of_sameComponent h
        exact π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq)
          (congrArg ULift.down e.tgt_eq))
      · intro h
        obtain ⟨e⟩ := exists_edge_of_sameComponent h
        exact π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq)
          (congrArg ULift.up e.tgt_eq))
    rw [homMk_eq_iff_π₀_rightMappingSpace (spacesEdge u) (spacesEdge v)]
    have hApp (w : pt.obj ⟶ Z) :
        π₀.mk ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm
          (spacesEdge w)) =
        mapπ₀ φ (π₀.mk (ULift.up (SSet.yonedaEquiv (curry (fst pt.obj (Δ[0] : SSet.{u}) ≫ w) :
          (Δ[0] : SSet.{u}) ⟶ (ihom pt.obj).obj Z)))) := by
      unfold spacesEdge
      rw [Equiv.symm_apply_apply, mapπ₀_mk]
    rw [hApp u, hApp v, hφBij.1.eq_iff, hUlift, hComp u, hComp v]
    have hIsoBij : Function.Bijective (mapπ₀ (isoPt Z).inv) := by
      refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨mapπ₀ (isoPt Z).hom y, ?_⟩⟩
      · have h := congrArg (mapπ₀ (isoPt Z).hom) hab
        rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, (isoPt Z).inv_hom_id,
          mapπ₀_id_apply, mapπ₀_id_apply] at h
        exact h
      · rw [← mapπ₀_comp_apply, (isoPt Z).hom_inv_id, mapπ₀_id_apply]
    exact hIsoBij.1.eq_iff.symm
  have hConst0 {Z : SSet.{u}} (z : Z _⦋0⦌) :
      ((SSet.const z : pt.obj ⟶ Z).app (op ⦋0⦌)) PUnit.unit = z := by
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext i; fin_cases i; rfl
    change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [h0, op_id, Z.map_id]
    rfl
  constructor
  · intro hSurj c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    let vy : pt.obj ⟶ Y := SSet.const y
    obtain ⟨s, hs⟩ := hSurj (HomotopyCategory.homMk (spacesEdge vy))
    obtain ⟨eS, heS⟩ := exists_edge_of_homotopyCategory_hom s
    obtain ⟨ux, hux⟩ := exists_spacesEdge_homMk_eq eS
    refine ⟨π₀.mk (ux.app (op ⦋0⦌) PUnit.unit), ?_⟩
    have hEq : HomotopyCategory.homMk (spacesEdge (ux ≫ g)) =
        HomotopyCategory.homMk (spacesEdge vy) := by
      rw [← homMk_spacesEdge_comp ux g, ← hux, heS, hs]
    have hOut := (hPtEdge (ux ≫ g) vy).1 hEq
    rw [mapπ₀_mk]
    simpa only [vy, hConst0 y, NatTrans.comp_app, types_comp_apply] using hOut
  · intro hSurj t
    obtain ⟨eT, heT⟩ := exists_edge_of_homotopyCategory_hom t
    obtain ⟨uy, huy⟩ := exists_spacesEdge_homMk_eq eT
    obtain ⟨c, hc⟩ := hSurj (π₀.mk (uy.app (op ⦋0⦌) PUnit.unit))
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    let vx : pt.obj ⟶ X := SSet.const x
    refine ⟨HomotopyCategory.homMk (spacesEdge vx), ?_⟩
    rw [homMk_spacesEdge_comp vx g, ← heT, huy]
    rw [mapπ₀_mk] at hc
    exact (hPtEdge (vx ≫ g) uy).2
      (by simpa only [vx, hConst0 x, NatTrans.comp_app, types_comp_apply] using hc)

/-- In `spaces.{u}`, any point-surjective monomorphism is an equivalence. -/
theorem isIso_spaces_of_isMonomorphism_of_pointSurjective
    {x y : spaces.{u} _⦋0⦌} (f : Edge x y)
    (hMono : IsMonomorphism f) (hSurj : PointSurjective f) :
    IsIso (HomotopyCategory.homMk f) := by
  have hMain : ∀ (X Y : KanCat.{u}) (f' : Edge (spaces.ofKan X) (spaces.ofKan Y)),
      IsMonomorphism f' → PointSurjective f' → IsIso (HomotopyCategory.homMk f') := by
    intro X Y f' hM hS
    obtain ⟨g, hg⟩ := exists_spacesEdge_homMk_eq f'
    have : X.obj.KanComplex := X.property
    have : Y.obj.KanComplex := Y.property
    have hMono' : IsMonomorphism (spacesEdge (X := X.obj) (Y := Y.obj) g) :=
      (isTruncatedMorphism_iff_of_homMk_eq (-1) hg).1 hM
    have hSurj' : PointSurjective (spacesEdge (X := X.obj) (Y := Y.obj) g) := by
      intro t; obtain ⟨s, hs⟩ := hS t; exact ⟨s, by rw [← hg, hs]⟩
    have hgMono : IsTruncatedKanMap (-1) g := (isTruncatedMorphism_spacesEdge_iff (-1) g).1 hMono'
    have hgSurj : Function.Surjective (mapπ₀ g) := (pointSurjective_spacesEdge_iff g).1 hSurj'
    have hg2 : IsTruncatedKanMap (-2) g :=
      isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀ hgMono hgSurj
    have hIsoG : IsIso (HomotopyCategory.homMk (spacesEdge (X := X.obj) (Y := Y.obj) g)) :=
      (isTruncatedMorphism_neg_two_iff_isIso _).1 ((isTruncatedMorphism_spacesEdge_iff (-2) g).2 hg2)
    exact hg.symm ▸ hIsoG
  have hx : spaces.ofKan (spaces.vertexEquiv x) = x := spaces.ofKan_vertexEquiv x
  have hy : spaces.ofKan (spaces.vertexEquiv y) = y := spaces.ofKan_vertexEquiv y
  generalize spaces.vertexEquiv x = X at hx
  generalize spaces.vertexEquiv y = Y at hy
  subst hx hy
  exact hMain X Y f hMono hSurj

/-- The nerve `(simplexCategoryNerve.{u + 1}).op` is degreewise `u`-small. -/
private instance small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := by
  intro d
  change Small.{u} ((nerve (AsSmall.{u + 1} SimplexCategory)).obj (op (unop d)))
  have e : (nerve (AsSmall.{u + 1} SimplexCategory)).obj (op (unop d)) ≃
      (nerve SimplexCategory).obj (op (unop d)) :=
    { toFun := fun f ↦
        { obj := fun i ↦ AsSmall.down.obj (f.obj i)
          map := fun h ↦ AsSmall.down.map (f.map h)
          map_id := fun i ↦ by rw [f.map_id]; rfl
          map_comp := fun h₁ h₂ ↦ by rw [f.map_comp]; rfl }
      invFun := fun f ↦
        { obj := fun i ↦ AsSmall.up.obj (f.obj i)
          map := fun h ↦ AsSmall.up.map (f.map h)
          map_id := fun i ↦ by rw [f.map_id]; rfl
          map_comp := fun h₁ h₂ ↦ by rw [f.map_comp]; rfl }
      left_inv := fun f ↦ by cases f; rfl
      right_inv := fun f ↦ by cases f; rfl }
  exact small_of_injective e.injective

/-- In `spaces.{u}`, every point-surjective morphism is an effective epimorphism. This is
the point-surjectivity form of HTT Corollary 7.2.1.15
(`isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀`); it needs no further hypotheses. -/
theorem isEffectiveEpimorphism_spaces_of_pointSurjective
    {x y : spaces.{u} _⦋0⦌} (f : Edge x y) (hSurj : PointSurjective f) :
    IsEffectiveEpimorphism f := by
  have hMain : ∀ (X Y : KanCat.{u}) (f' : Edge (spaces.ofKan X) (spaces.ofKan Y)),
      PointSurjective f' → IsEffectiveEpimorphism f' := by
    intro X Y f' hS
    obtain ⟨g, hg⟩ := exists_spacesEdge_homMk_eq f'
    have : X.obj.KanComplex := X.property
    have : Y.obj.KanComplex := Y.property
    have hSurj' : PointSurjective (spacesEdge (X := X.obj) (Y := Y.obj) g) := by
      intro t; obtain ⟨s, hs⟩ := hS t; exact ⟨s, by rw [← hg, hs]⟩
    exact (isEffectiveEpimorphism_iff_of_homMk_eq hg).2
      ((isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ g).2
        ((pointSurjective_spacesEdge_iff g).1 hSurj'))
  have hx : spaces.ofKan (spaces.vertexEquiv x) = x := spaces.ofKan_vertexEquiv x
  have hy : spaces.ofKan (spaces.vertexEquiv y) = y := spaces.ofKan_vertexEquiv y
  generalize spaces.vertexEquiv x = X at hx
  generalize spaces.vertexEquiv y = Y at hy
  subst hx hy
  exact hMain X Y f hSurj

end SpacesEffectiveEpimorphism

section StrictAndNativeSpacesLongExactSequence

open KanSliceBaseChange SplitUniverseQuillen
open LeanFormalizations.Quasicategories.KanHomotopyCategory

local instance kanQuillenModelCategory_spacesExactness : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- A Kan fibration is a left fibration. -/
theorem leftFibrations_of_fibration {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    leftFibrations p :=
  (kanFibrations_eq_left_inf_right.le _ ((fibration_iff p).1 inferInstance)).1

/-- **Unconditional strict Kan-slice long exact sequence package (HTT Remark 6.5.1.5 in `spaces`).**
For any pair of Kan fibrations `p : X ⟶ Y` and `q : Y ⟶ Z` with `Y, Z` Kan complexes, at every
basepoint `a : Δ[0] ⟶ X`:
1. Exactness at `p^* π_{i+1}(q)` (`n = i + 1 ≥ 1`): `im(π_{i+1}(p ≫ q) → p^* π_{i+1}(q)) = ker(δ_{i+1})`.
2. Exactness at `π_n(p ≫ q)` (`n ≥ 0`): `im(π_n(p) → π_n(p ≫ q)) = ker(π_n(p ≫ q) → p^* π_n(q))`.
3. Exactness at `π_i(p)` (`i ≥ 0`): `im(δ_{i+1}) = ker(π_i(p) → π_i(p ≫ q))`.
4. Degree-0 loop-action orbit exactness: two components in `π₀(F_p)` have the same image in
   `π₀(F_{p ≫ q})` iff they lie in the same orbit of `degreeOneFiberComponentAction`.

Exactness here is exactness of pointed sets (kernel equals image); no group structure on the
terms is claimed. The terms are the strict Kan models (components of fibers of relative
cotensors); they are not identified here with the sphere homotopy groups of HTT 6.5.1.1. -/
theorem strictKan_longExactSequence {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Y.KanComplex] [Z.KanComplex] [Fibration p] [Fibration q] (a : (Δ[0] : SSet.{u}) ⟶ X) :
    (∀ (i : ℕ) (γ : π₀ (kanFiber (strictPulledBackEquatorOver p q (i + 1)) a)),
      strictFiberBoundaryComponents p q i a γ =
        π₀.mk (kanFiberBasepoint (strictEquatorPoint p i) a) ↔
      ∃ β : π₀ (kanFiber (strictEquatorOver (p ≫ q) (i + 1)) a),
        mapπ₀ (kanFiberMap (strictPostcomposeMap p q (i + 1)) a) β = γ) ∧
    (∀ (n : ℕ) (β : π₀ (kanFiber (strictEquatorOver (p ≫ q) n) a)),
      mapπ₀ (kanFiberMap (strictPostcomposeMap p q n) a) β =
        π₀.mk (kanFiberBasepoint (strictPulledBackEquatorPoint p q n) a) ↔
      ∃ α : π₀ (kanFiber (strictEquatorOver p n) a),
        mapπ₀ (kanFiberMap (strictInclusionMap p q n) a) α = β) ∧
    (∀ (i : ℕ) (α : π₀ (kanFiber (strictEquatorOver p i) a)),
      mapπ₀ (kanFiberMap (strictInclusionMap p q i) a) α =
        π₀.mk (kanFiberBasepoint (strictEquatorPoint (p ≫ q) i) a) ↔
      ∃ γ : π₀ (kanFiber (strictPulledBackEquatorOver p q (i + 1)) a),
        strictFiberBoundaryComponents p q i a γ = α) ∧
    (∀ (c₁ c₂ : π₀ (pullback p (SSet.yonedaEquiv.symm
        ((qFiberProjection q (SSet.yonedaEquiv (a ≫ p ≫ q))).app (op ⦋0⦌)
          (strictSecondFiberPoint p q a))))),
      mapπ₀ (strictFiberInclusionAt p q a) c₁ = mapπ₀ (strictFiberInclusionAt p q a) c₂ ↔
      ∃ ℓ : Aut (HomotopyCategory.mk (strictSecondFiberPoint p q a)),
        (degreeOneFiberComponentAction p (leftFibrations_of_fibration p) q
          (SSet.yonedaEquiv (a ≫ p ≫ q))
          (strictSecondFiberPoint p q a)).smul ℓ c₁ = c₂) := by
  have : X.KanComplex := isFibrant_of_fibration p
  exact ⟨fun i γ ↦ (strictFiber_exact_at_pulledBackSphere p q i a γ).symm,
   fun n β ↦ (strictFiber_exact_at_composite p q n a β).symm,
   fun i α ↦ (strictFiber_exact_at_fiber p q i a α).symm,
   fun c₁ c₂ ↦ strictFiber_degreeZero_sameImage_iff_orbit p q a
     (leftFibrations_of_fibration p) c₁ c₂⟩

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option maxHeartbeats 1200000 in
/-- **Conditional native boundary comparison in `spaces.{u}` (HTT Remark 6.5.1.5).**
Under the joint cone finality and lower marked restriction hypotheses of
`OriginalHemisphereBoundaryAssembly.exists_originalHemisphereIdentityComparison_of_jointFinal`,
any `0`-truncation reflection `δ : a' → b'` of the strict hemisphere restriction
`(representedEdge M.restriction).map (triangleBoundaryProjection σ)` fits into a homotopy-category
isomorphism square with the native boundary morphism `B.boundary` of `OriginalTriangleBoundary`. -/
private theorem exists_originalTriangleBoundary_iso_square_of_jointFinal
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Y.KanComplex] [Z.KanComplex] [Fibration p] [Fibration q] (i : ℕ)
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass (strictChartVertex J' (strictHemisphereSource p q i))) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice σ) i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv
      (jointEnd (triangleEdgeInSlice σ) i (strictChartVertex J' (strictHemisphereSource p q i)) s)))
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk (strictChartVertex J' (strictEvaluatedEquator p i)) ≅
      HomotopyCategory.mk (overcategoryVertex υ.evaluation))
    (hLower : ∀ (T : pointRepresentable (strictChartVertex J' (strictHemisphereTarget p q i)) ⟶
        fatHemisphereTargetInSlice (triangleEdgeInSlice σ) i)
      (tAbs : fatHemisphereTargetInSlice (triangleEdgeInSlice σ) i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      categoricalEquivalences tAbs.left →
      nativeJoinedLeg (triangleEdgeInSlice σ) i ≫ tAbs =
        evaluatedSphereToRepresentable (triangleEdgeInSlice σ) i υ →
      projectedPointClass (triangleBoundaryProjection σ)
        ((s ≫ fatHemisphereRestrictionInSlice (triangleEdgeInSlice σ) i) ≫ tAbs) =
      projectedPointClass (triangleBoundaryProjection σ)
        ((chartIdentity (strictChartVertex J' (strictHemisphereSource p q i)) ≫
          M.restriction ≫ T) ≫ tAbs))
    {a' b' : (pointSlice spaces.{u} x) _⦋0⦌}
    (η : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (strictChartVertex J' (strictHemisphereSource p q i))) a')
    (θ : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (strictChartVertex J' (strictHemisphereTarget p q i))) b')
    (δ : Edge a' b')
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
      (SSet.yonedaEquiv.symm η.edge))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
      (SSet.yonedaEquiv.symm θ.edge))
    (hδ : HomotopyCategory.homMk η ≫ HomotopyCategory.homMk δ =
      HomotopyCategory.homMk ((representedEdge M.restriction).map (triangleBoundaryProjection σ)) ≫
        HomotopyCategory.homMk θ) :
    ∃ (s' : Edge _ a') (t' : Edge _ b'),
      IsIso (HomotopyCategory.homMk s') ∧ IsIso (HomotopyCategory.homMk t') ∧
      HomotopyCategory.homMk B.boundary ≫ HomotopyCategory.homMk t' =
        HomotopyCategory.homMk s' ≫ HomotopyCategory.homMk δ := by
  obtain ⟨_, _, _, _, _, T, tAbs, _, _, _, _, _, _, _, _, hAbs, htAbs, _, _, _, hImp⟩ :=
    exists_originalHemisphereIdentityComparison_of_jointFinal σ p q i J' M s hs υ B CX CY hJ'
      sphere equator
  obtain ⟨_, _, _, W, _, _, _, _, _⟩ := hImp (hLower T tAbs hAbs htAbs)
  have hsq : HomotopyCategory.homMk (triangleBoundaryEdge σ i τ P υ) ≫
      HomotopyCategory.homMk ((representedEdge W.target).map (triangleBoundaryProjection σ)) =
      HomotopyCategory.homMk ((representedEdge W.source).map (triangleBoundaryProjection σ)) ≫
      HomotopyCategory.homMk ((representedEdge M.restriction).map (triangleBoundaryProjection σ)) := by
    have hP : projectedRepresentedClass (triangleBoundaryProjection σ)
        (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ ≫ W.target) =
      projectedRepresentedClass (triangleBoundaryProjection σ) (W.source ≫ M.restriction) :=
      W.interval.projectedPointClass_eq (triangleBoundaryProjection σ)
    rw [projectedRepresentedClass_comp, projectedRepresentedClass_comp] at hP
    exact hP
  have hsIso : IsIso (HomotopyCategory.homMk
      ((representedEdge W.source).map (triangleBoundaryProjection σ))) := by
    let : IsIso (HomotopyCategory.homMk (representedEdge W.source)) :=
      representedEdge_isIso W.source W.source_equivalence
    rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  have htIso : IsIso (HomotopyCategory.homMk
      ((representedEdge W.target).map (triangleBoundaryProjection σ))) := by
    let : IsIso (HomotopyCategory.homMk (representedEdge W.target)) :=
      representedEdge_isIso W.target W.target_equivalence
    rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  obtain ⟨s', t', hs', ht', _, _, hB⟩ := B.exists_reflectedComparison η θ
    ((representedEdge M.restriction).map (triangleBoundaryProjection σ)) δ hη hθ hδ
    ((representedEdge W.source).map (triangleBoundaryProjection σ))
    ((representedEdge W.target).map (triangleBoundaryProjection σ)) hsIso htIso hsq
  exact ⟨s', t', hs', ht', hB⟩

end StrictAndNativeSpacesLongExactSequence

end

end HigherToposTheory.RelativeHomotopyBoundary
