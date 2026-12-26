module

public import HigherToposTheory.Chapter6.ArrowShapeLimits
public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
public import HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
public import HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage
public import HigherToposTheory.Chapter6.LimitsInSlices
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
import all HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Construction of the relative homotopy sequence in an ∞-topos (HTT Remark 6.5.1.5)

Using the arrow-shape limit diagrams of `ArrowShapeLimits`, this module constructs, for every
morphism `f : Edge x y` in a quasicategory `C` admitting finite limits and `0`-truncations in
`pointSlice C x` (in particular every ∞-topos), the sequence of pointed `0`-truncated objects

```
··· ⟶ f^* π_{n+1}(y) --δ_{n+1}--> π_n(f) --i_n--> π_n(x) --j_n--> f^* π_n(y) --δ_n--> ···
```

in `pointSlice C x`, together with:

1. **Identifications with HTT 6.5.1.1 / 6.5.1.3 / 6.5.1.4**:
   - `domObj n` satisfies `IsSphereHomotopyGroup n (boundaryLastVertex n)`.
   - `relObj n` satisfies `IsRelativeSphereHomotopyGroup f n (boundaryLastVertex n)`.
   - `pullObj n` is pointedly isomorphic to `P.functor` applied to `IsSphereHomotopyGroup n` of `y`,
     for any `P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)`.
2. **All three composite-vanishing equations** (`i_n ≫ j_n = 0`, `δ_{n+1} ≫ i_n = 0`,
   `j_{n+1} ≫ δ_{n+1} = 0`) in `ho(pointSlice C x)`.
3. **Uniqueness up to pointed isomorphism** (`RelativeHomotopySeq.exists_iso`), so exactness of
   any pair in the sequence is independent of the choice of cones and truncations.
4. **Functoriality** (`RelativeHomotopySeq.map`) under any functor `F : C ⟶ D` preserving finite
   limits and `0`-truncations in slices over `x`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  boundaryLastVertex simplicialJoinAssociator simplicialJoinNondegenerateEmbedding
  leftAnodyneExtensions leftAnodyneExtensions_simplicialJoinInl_point)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.RelativeHomotopyBoundary (PointedVertex PointedMorphism IsExactPointedPair
  Equator Sphere Lower Upper equatorLower equatorUpper lowerSphere upperSphere
  isPushout_hemispheres lowerPoint)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Finiteness of arrow shapes and basepoint projections -/

section Finiteness

/-- Every `simplicialJoin A B` of finite simplicial sets is finite. -/
theorem finite_simplicialJoin (A B : SSet.{u}) [A.Finite] [B.Finite] :
    (simplicialJoin A B).Finite where
  finite := Finite.of_injective _ (simplicialJoinNondegenerateEmbedding A B).injective

theorem finite_lower (n : ℕ) : (Lower.{u} n).Finite :=
  finite_simplicialJoin (Δ[0] : SSet.{u}) (Equator.{u} n)

theorem finite_upper (n : ℕ) : (Upper.{u} n).Finite :=
  inferInstanceAs (Δ[n + 1] : SSet.{u}).Finite

theorem finite_domShape (n : ℕ) : (domShape.{u} n).Finite := inferInstance
theorem finite_pullShape (n : ℕ) : (pullShape.{u} n).Finite := inferInstance
theorem finite_hemiSrcShape (n : ℕ) : (hemiSrcShape.{u} n).Finite := by
  let : (Lower.{u} n).Finite := finite_lower n
  exact inferInstance
theorem finite_hemiTgtShape (n : ℕ) : (hemiTgtShape.{u} n).Finite := inferInstance
theorem finite_fibArrowShape (n : ℕ) : (fibArrowShape.{u} n).Finite := inferInstance
theorem finite_fibJoinShape (n : ℕ) : (fibJoinShape.{u} n).Finite :=
  finite_simplicialJoin (Equator.{u} n) (Δ[0] : SSet.{u})

theorem domBase_proj (n : ℕ) :
    (arrowShapeProj (𝟙 (Equator.{u} n))).app (op ⦋0⦌) (domBase n) = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem pullBase_proj (n : ℕ) :
    (arrowShapeProj (SSet.const (boundaryLastVertex.{u} n) : (Δ[0] : SSet.{u}) ⟶ Equator n)).app
      (op ⦋0⦌) (pullBase n) = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem hemiSrcBase_proj (n : ℕ) :
    (arrowShapeProj (lowerSphere.{u} n)).app (op ⦋0⦌) (hemiSrcBase n) =
      stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem hemiTgtBase_proj (n : ℕ) :
    (arrowShapeProj (equatorUpper.{u} n)).app (op ⦋0⦌) (hemiTgtBase n) =
      stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem fibArrowBase_proj (n : ℕ) :
    (arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator.{u} n))).app (op ⦋0⦌)
      (fibArrowBase n) = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem fibJoinBase_proj (n : ℕ) :
    (fibJoinProj.{u} n).app (op ⦋0⦌) (fibJoinBase n) = stdSimplex.obj₀Equiv.symm 0 :=
  fibJoinProj_base n

end Finiteness

/-! ### Functoriality of pointed `0`-truncations -/

section TruncationFunctoriality

variable {D E : SSet.{u}}

/-- A chosen `0`-truncation edge witnessing `IsPointedZeroTruncation σ b`. -/
structure PointedZeroTruncData {D : SSet.{u}} {o s : D _⦋0⦌} (σ : Edge o s) where
  vertex : PointedVertex D o
  truncEdge : Edge s vertex.obj
  isLoc : IsLocalizationMorphism (truncatedObjectProperty 0 D)
    (SSet.yonedaEquiv.symm truncEdge.edge)
  comm : homMk σ ≫ homMk truncEdge = homMk vertex.point

theorem PointedZeroTruncData.isPointedZeroTruncation {o s : D _⦋0⦌} {σ : Edge o s}
    (T : PointedZeroTruncData σ) : IsPointedZeroTruncation σ T.vertex.point :=
  ⟨T.truncEdge, T.isLoc, T.comm⟩

theorem PointedZeroTruncData.isTruncatedObject [D.Quasicategory] {o s : D _⦋0⦌} {σ : Edge o s}
    (T : PointedZeroTruncData σ) : IsTruncatedObject 0 T.vertex.obj :=
  ((isLocalizationMorphism_zero_iff_bijective T.truncEdge).1 T.isLoc).1

/-- Universal property of `0`-truncation: any basepoint-preserving morphism in `ho(D)` between
pointed objects induces a unique morphism between their `0`-truncations. -/
theorem existsUnique_truncHom [D.Quasicategory] {o s₁ s₂ : D _⦋0⦌}
    {σ₁ : Edge o s₁} {σ₂ : Edge o s₂}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂)
    (φ : HomotopyCategory.mk s₁ ⟶ HomotopyCategory.mk s₂) :
    ∃! ψ : HomotopyCategory.mk T₁.vertex.obj ⟶ HomotopyCategory.mk T₂.vertex.obj,
      homMk T₁.truncEdge ≫ ψ = φ ≫ homMk T₂.truncEdge := by
  have hBij := ((isLocalizationMorphism_zero_iff_bijective T₁.truncEdge).1 T₁.isLoc).2
    T₂.vertex.obj T₂.isTruncatedObject
  obtain ⟨ψ, hψ⟩ := hBij.2 (φ ≫ homMk T₂.truncEdge)
  exact ⟨ψ, hψ, fun ψ' hψ' ↦ hBij.1 (hψ'.trans hψ.symm)⟩

/-- The induced pointed morphism on `0`-truncations, represented as a `PointedMorphism`. -/
def truncPointedMorphism [D.Quasicategory] {o s₁ s₂ : D _⦋0⦌}
    {σ₁ : Edge o s₁} {σ₂ : Edge o s₂}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂)
    (φ : HomotopyCategory.mk s₁ ⟶ HomotopyCategory.mk s₂)
    (hφ : homMk σ₁ ≫ φ = homMk σ₂) :
    PointedMorphism T₁.vertex T₂.vertex :=
  let hU := existsUnique_truncHom T₁ T₂ φ
  let e := exists_edge_of_homotopyCategory_hom hU.choose
  { edge := e.choose
    pointed := by
      have hEq : homMk e.choose = hU.choose := e.choose_spec
      rw [hEq, ← T₁.comm, Category.assoc, hU.choose_spec.1, ← Category.assoc, hφ, T₂.comm] }

theorem truncPointedMorphism_comm [D.Quasicategory] {o s₁ s₂ : D _⦋0⦌}
    {σ₁ : Edge o s₁} {σ₂ : Edge o s₂}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂)
    (φ : HomotopyCategory.mk s₁ ⟶ HomotopyCategory.mk s₂)
    (hφ : homMk σ₁ ≫ φ = homMk σ₂) :
    homMk T₁.truncEdge ≫ homMk (truncPointedMorphism T₁ T₂ φ hφ).edge =
      φ ≫ homMk T₂.truncEdge := by
  dsimp only [truncPointedMorphism]
  rw [(exists_edge_of_homotopyCategory_hom _).choose_spec]
  exact (existsUnique_truncHom T₁ T₂ φ).choose_spec.1

theorem truncPointedMorphism_unique [D.Quasicategory] {o s₁ s₂ : D _⦋0⦌}
    {σ₁ : Edge o s₁} {σ₂ : Edge o s₂}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂)
    (φ : HomotopyCategory.mk s₁ ⟶ HomotopyCategory.mk s₂)
    (hφ : homMk σ₁ ≫ φ = homMk σ₂)
    (ψ : HomotopyCategory.mk T₁.vertex.obj ⟶ HomotopyCategory.mk T₂.vertex.obj)
    (hψ : homMk T₁.truncEdge ≫ ψ = φ ≫ homMk T₂.truncEdge) :
    ψ = homMk (truncPointedMorphism T₁ T₂ φ hφ).edge := by
  have h1 := (existsUnique_truncHom T₁ T₂ φ).choose_spec.2 ψ hψ
  have h2 := (existsUnique_truncHom T₁ T₂ φ).choose_spec.2
    (homMk (truncPointedMorphism T₁ T₂ φ hφ).edge) (truncPointedMorphism_comm T₁ T₂ φ hφ)
  exact h1.trans h2.symm

theorem truncPointedMorphism_comp [D.Quasicategory] {o s₁ s₂ s₃ : D _⦋0⦌}
    {σ₁ : Edge o s₁} {σ₂ : Edge o s₂} {σ₃ : Edge o s₃}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂) (T₃ : PointedZeroTruncData σ₃)
    (φ₁ : HomotopyCategory.mk s₁ ⟶ HomotopyCategory.mk s₂) (hφ₁ : homMk σ₁ ≫ φ₁ = homMk σ₂)
    (φ₂ : HomotopyCategory.mk s₂ ⟶ HomotopyCategory.mk s₃) (hφ₂ : homMk σ₂ ≫ φ₂ = homMk σ₃) :
    homMk (truncPointedMorphism T₁ T₂ φ₁ hφ₁).edge ≫
        homMk (truncPointedMorphism T₂ T₃ φ₂ hφ₂).edge =
      homMk (truncPointedMorphism T₁ T₃ (φ₁ ≫ φ₂) (by rw [← Category.assoc, hφ₁, hφ₂])).edge := by
  apply truncPointedMorphism_unique
  rw [← Category.assoc, truncPointedMorphism_comm, Category.assoc, truncPointedMorphism_comm,
    ← Category.assoc]

theorem truncPointedMorphism_id [D.Quasicategory] {o s : D _⦋0⦌} {σ : Edge o s}
    (T : PointedZeroTruncData σ) :
    homMk (truncPointedMorphism T T (𝟙 _) (Category.comp_id _)).edge = 𝟙 _ := by
  symm
  apply truncPointedMorphism_unique
  rw [Category.comp_id, Category.id_comp]

theorem truncPointedMorphism_isIso [D.Quasicategory] {o s₁ s₂ : D _⦋0⦌}
    {σ₁ : Edge o s₁} {σ₂ : Edge o s₂}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂)
    (e : HomotopyCategory.mk s₁ ≅ HomotopyCategory.mk s₂)
    (he : homMk σ₁ ≫ e.hom = homMk σ₂) :
    IsIso (homMk (truncPointedMorphism T₁ T₂ e.hom he).edge) := by
  have heInv : homMk σ₂ ≫ e.inv = homMk σ₁ := by
    rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  refine ⟨homMk (truncPointedMorphism T₂ T₁ e.inv heInv).edge, ?_, ?_⟩
  · rw [truncPointedMorphism_comp]
    have hEq : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
    have h0 := truncPointedMorphism_id T₁
    rw [← h0]
    exact truncPointedMorphism_unique T₁ T₁ (𝟙 _) (Category.comp_id _) _
      (by rw [truncPointedMorphism_comm, hEq])
  · rw [truncPointedMorphism_comp]
    have hEq : e.inv ≫ e.hom = 𝟙 _ := e.inv_hom_id
    have h0 := truncPointedMorphism_id T₂
    rw [← h0]
    exact truncPointedMorphism_unique T₂ T₂ (𝟙 _) (Category.comp_id _) _
      (by rw [truncPointedMorphism_comm, hEq])

/-- If `φ` factors through a terminal basepoint `o`, then `truncPointedMorphism` also factors
through `o`. -/
theorem truncPointedMorphism_eq_terminal [D.Quasicategory] {o s₁ s₂ : D _⦋0⦌}
    (ho : IsFinal D o) {σ₁ : Edge o s₁} {σ₂ : Edge o s₂}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂)
    (φ : HomotopyCategory.mk s₁ ⟶ HomotopyCategory.mk s₂)
    (hφ : homMk σ₁ ≫ φ = homMk σ₂)
    (hNull : φ = ((SimplicialMap.isHFinal_iff_isFinal _).2 ho).isTerminal_homotopyCategory.some.from _ ≫
      homMk σ₂) :
    homMk (truncPointedMorphism T₁ T₂ φ hφ).edge =
      ((SimplicialMap.isHFinal_iff_isFinal _).2 ho).isTerminal_homotopyCategory.some.from _ ≫
        homMk T₂.vertex.point := by
  let tO := ((SimplicialMap.isHFinal_iff_isFinal _).2 ho).isTerminal_homotopyCategory.some
  symm
  apply truncPointedMorphism_unique
  rw [← Category.assoc, tO.hom_ext (homMk T₁.truncEdge ≫ tO.from _) (tO.from _), hNull,
    Category.assoc, T₂.comm]

/-- Push a `PointedZeroTruncData` forward along a simplicial map `G : D ⟶ E` that preserves
`0`-localization morphisms. -/
def PointedZeroTruncData.map {o s : D _⦋0⦌} {σ : Edge o s}
    (T : PointedZeroTruncData σ) (G : D ⟶ E)
    (hLoc : IsLocalizationMorphism (truncatedObjectProperty 0 E)
      (SSet.yonedaEquiv.symm (T.truncEdge.map G).edge)) :
    PointedZeroTruncData (σ.map G) where
  vertex := T.vertex.map G
  truncEdge := T.truncEdge.map G
  isLoc := hLoc
  comm := by
    have h := congrArg (mapHomotopyCategory G).map T.comm
    rwa [Functor.map_comp] at h

theorem truncPointedMorphism_map [D.Quasicategory] [E.Quasicategory]
    (G : D ⟶ E) {o s₁ s₂ : D _⦋0⦌}
    {σ₁ : Edge o s₁} {σ₂ : Edge o s₂}
    (T₁ : PointedZeroTruncData σ₁) (T₂ : PointedZeroTruncData σ₂)
    (hLoc₁ : IsLocalizationMorphism (truncatedObjectProperty 0 E)
      (SSet.yonedaEquiv.symm (T₁.truncEdge.map G).edge))
    (hLoc₂ : IsLocalizationMorphism (truncatedObjectProperty 0 E)
      (SSet.yonedaEquiv.symm (T₂.truncEdge.map G).edge))
    (φ : HomotopyCategory.mk s₁ ⟶ HomotopyCategory.mk s₂)
    (hφ : homMk σ₁ ≫ φ = homMk σ₂) :
    homMk ((truncPointedMorphism T₁ T₂ φ hφ).map G).edge =
      homMk (truncPointedMorphism (T₁.map G hLoc₁) (T₂.map G hLoc₂)
        ((mapHomotopyCategory G).map φ) (by
          have h := congrArg (mapHomotopyCategory G).map hφ
          rwa [Functor.map_comp] at h)).edge := by
  refine truncPointedMorphism_unique (T₁.map G hLoc₁) (T₂.map G hLoc₂)
    ((mapHomotopyCategory G).map φ) _ (homMk ((truncPointedMorphism T₁ T₂ φ hφ).map G).edge) ?_
  have h := congrArg (mapHomotopyCategory G).map (truncPointedMorphism_comm T₁ T₂ φ hφ)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- Transport a `PointedZeroTruncData` along equalities of basepoint and source vertices in `D`. -/
def PointedZeroTruncData.ofEq [D.Quasicategory] {o o' s s' : D _⦋0⦌}
    {σ : Edge o s} {σ' : Edge o' s'} (T : PointedZeroTruncData σ)
    (ho : o = o') (hs : s = s')
    (hσ : eqToHom (congrArg HomotopyCategory.mk ho.symm) ≫ homMk σ ≫
        eqToHom (congrArg HomotopyCategory.mk hs) = homMk σ') :
    PointedZeroTruncData σ' where
  vertex := { obj := T.vertex.obj, point := T.vertex.point.ofEq ho rfl }
  truncEdge := T.truncEdge.ofEq hs rfl
  isLoc := by
    have hEq : (T.truncEdge.ofEq hs rfl).edge = T.truncEdge.edge := rfl
    simpa only [hEq] using T.isLoc
  comm := by
    subst ho hs
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hσ
    rw [← hσ]
    exact T.comm

end TruncationFunctoriality

/-! ### Arrow-cone bundles and pre-truncation homotopy maps -/

section ArrowConeBundles

/-- A limit cone over `edgeDiagram f π` together with its proof of base agreement and limit. -/
structure EdgeLimitCone {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) where
  cone : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C
  base_eq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ cone = edgeDiagram f π
  isLimit : IsLimitDiagram cone

/-- The evaluated vertex in `pointSlice C x` at a vertex `v₀` over `0 ∈ Δ[1]`. -/
def EdgeLimitCone.eval {C : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y}
    {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (v₀ : K _⦋0⦌)
    (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  edgeConeEval f Q.cone Q.base_eq v₀ hv₀

/-- The canonical basepoint morphism `id_x ⟶ Q.eval v₀` in `ho(pointSlice C x)`. -/
def EdgeLimitCone.basePointHom {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (v₀ : K _⦋0⦌)
    (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶
      HomotopyCategory.mk (Q.eval v₀ hv₀) :=
  edgeConeBasePoint f Q.cone Q.base_eq Q.isLimit v₀ hv₀

/-- Chosen representing edge of `Q.basePointHom` in `pointSlice C x`. -/
def EdgeLimitCone.basePointEdge {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (v₀ : K _⦋0⦌)
    (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    Edge (overcategoryVertex (Edge.id x)) (Q.eval v₀ hv₀) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (exists_edge_of_homotopyCategory_hom (Q.basePointHom v₀ hv₀)).choose

theorem EdgeLimitCone.homMk_basePointEdge {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    {f : Edge x y} {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (v₀ : K _⦋0⦌)
    (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk (Q.basePointEdge v₀ hv₀) = Q.basePointHom v₀ hv₀ :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (exists_edge_of_homotopyCategory_hom (Q.basePointHom v₀ hv₀)).choose_spec

/-- Postcompose an `EdgeLimitCone` with a functor `F : C ⟶ D` that preserves its limit. -/
def EdgeLimitCone.map {C D : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y}
    {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (F : C ⟶ D) (hLim : IsLimitDiagram (Q.cone ≫ F)) :
    EdgeLimitCone (f.map F) π where
  cone := Q.cone ≫ F
  base_eq := by rw [← Category.assoc, Q.base_eq, edgeDiagram_postcomp]
  isLimit := hLim

theorem EdgeLimitCone.eval_map {C D : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y}
    {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (F : C ⟶ D) (hLim : IsLimitDiagram (Q.cone ≫ F))
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    (pointSliceMap F x).app (op ⦋0⦌) (Q.eval v₀ hv₀) = (Q.map F hLim).eval v₀ hv₀ :=
  edgeConeEval_comp F f Q.cone Q.base_eq v₀ hv₀

/-- The contravariant restriction map `Q.eval v₀ ⟶ Q'.eval v'` along `φ : K' ⟶ K`. -/
def EdgeLimitCone.res {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    {K' K : SSet.{u}} {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f π')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (Q.eval v₀ hv₀) ⟶ HomotopyCategory.mk (Q'.eval v' hv') :=
  edgeConeResMap f Q.cone Q.base_eq Q'.cone Q'.base_eq Q'.isLimit φ hφ v₀ hv₀ v' hv' hφv

/-- A bundle of limit cones for all six hemisphere arrow shapes of `f : Edge x y` in every degree. -/
structure ArrowConeBundle {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) where
  dom (n : ℕ) : EdgeLimitCone f (arrowShapeProj (𝟙 (Equator.{u} n)))
  pull (n : ℕ) : EdgeLimitCone f (arrowShapeProj (SSet.const (boundaryLastVertex.{u} n) :
    (Δ[0] : SSet.{u}) ⟶ Equator n))
  hemiSrc (n : ℕ) : EdgeLimitCone f (arrowShapeProj (lowerSphere.{u} n))
  hemiTgt (n : ℕ) : EdgeLimitCone f (arrowShapeProj (equatorUpper.{u} n))
  fibArrow (n : ℕ) : EdgeLimitCone f (arrowShapeProj
    (stdSimplex.isTerminalObj₀.from (Equator.{u} n)))
  fibJoin (n : ℕ) : EdgeLimitCone f (fibJoinProj.{u} n)

/-- Existence of an `ArrowConeBundle f` in any quasicategory admitting finite limits. -/
theorem ArrowConeBundle.nonempty_of_finiteLimits {C : SSet.{u}} [C.Quasicategory]
    (hLim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p ∧ IsLimitDiagram q)
    {x y : C _⦋0⦌} (f : Edge x y) : Nonempty (ArrowConeBundle f) := by
  have mkCone : ∀ {K : SSet.{u}} [K.Finite] (π : K ⟶ (Δ[1] : SSet.{u})),
      Nonempty (EdgeLimitCone f π) := fun {K} _ π ↦ by
    obtain ⟨q, hq, hl⟩ := hLim K (edgeDiagram f π)
    exact ⟨⟨q, hq, hl⟩⟩
  refine ⟨⟨fun n ↦ let _ := finite_domShape.{u} n; (mkCone _).some,
    fun n ↦ let _ := finite_pullShape.{u} n; (mkCone _).some,
    fun n ↦ let _ := finite_hemiSrcShape.{u} n; (mkCone _).some,
    fun n ↦ let _ := finite_hemiTgtShape.{u} n; (mkCone _).some,
    fun n ↦ let _ := finite_fibArrowShape.{u} n; (mkCone _).some,
    fun n ↦ let _ := finite_fibJoinShape.{u} n; (mkCone _).some⟩⟩

/-- Postcompose an `ArrowConeBundle f` with any functor `F : C ⟶ D` preserving finite limits. -/
def ArrowConeBundle.map {C D : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y}
    (B : ArrowConeBundle f) (F : C ⟶ D)
    (hF : ∀ {K : SSet.{u}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F)) :
    ArrowConeBundle (f.map F) where
  dom n := let _ := finite_domShape.{u} n; (B.dom n).map F (hF _ (B.dom n).isLimit)
  pull n := let _ := finite_pullShape.{u} n; (B.pull n).map F (hF _ (B.pull n).isLimit)
  hemiSrc n := let _ := finite_hemiSrcShape.{u} n; (B.hemiSrc n).map F (hF _ (B.hemiSrc n).isLimit)
  hemiTgt n := let _ := finite_hemiTgtShape.{u} n; (B.hemiTgt n).map F (hF _ (B.hemiTgt n).isLimit)
  fibArrow n := let _ := finite_fibArrowShape.{u} n; (B.fibArrow n).map F (hF _ (B.fibArrow n).isLimit)
  fibJoin n := let _ := finite_fibJoinShape.{u} n; (B.fibJoin n).map F (hF _ (B.fibJoin n).isLimit)

namespace ArrowConeBundle

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
  (B : ArrowConeBundle f)

/-- Helper: any `EdgeLimitCone.res` along a shape map inducing a categorical equivalence of
overcategories is an isomorphism in `ho(pointSlice C x)`. -/
theorem isIso_res_of_categoricalEquivalences
    {K' K : SSet.{u}} {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f π')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (hCat : categoricalEquivalences (simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)))
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsIso (Q.res Q' φ hφ v₀ hv₀ v' hv' hφv) :=
  isIso_edgeConeResMap_of_categoricalEquivalence f Q.cone Q.base_eq Q.isLimit
    Q'.cone Q'.base_eq Q'.isLimit φ hφ hCat v₀ hv₀ v' hv' hφv

/-- Vertex in `pointSlice C x` modeling `x^{Sⁿ}` (`domShape n`). -/
abbrev domVertex (n : ℕ) := (B.dom n).eval (domBase n) (domBase_proj n)
/-- Vertex in `pointSlice C x` modeling `x ×_y y^{Sⁿ}` (`pullShape n`). -/
abbrev pullVertex (n : ℕ) := (B.pull n).eval (pullBase n) (pullBase_proj n)
/-- Vertex in `pointSlice C x` modeling `x^{D⁻} ×_{y^{D⁻}} y^{S^{n+1}}` (`hemiSrcShape n`). -/
abbrev hemiSrcVertex (n : ℕ) := (B.hemiSrc n).eval (hemiSrcBase n) (hemiSrcBase_proj n)
/-- Vertex in `pointSlice C x` modeling `x^{Sⁿ} ×_{y^{Sⁿ}} y^{D⁺}` (`hemiTgtShape n`). -/
abbrev hemiTgtVertex (n : ℕ) := (B.hemiTgt n).eval (hemiTgtBase n) (hemiTgtBase_proj n)
/-- Vertex in `pointSlice C x` modeling `x^{Sⁿ} ×_{y^{Sⁿ}} y` (`fibArrowShape n`). -/
abbrev fibArrowVertex (n : ℕ) := (B.fibArrow n).eval (fibArrowBase n) (fibArrowBase_proj n)
/-- Vertex in `pointSlice C x` modeling `f^{Sⁿ}` (`fibJoinShape n`). -/
abbrev fibJoinVertex (n : ℕ) := (B.fibJoin n).eval (fibJoinBase n) (fibJoinBase_proj n)

/-- Comparison iso `fibJoinVertex n ≅ fibArrowVertex n` in `ho(pointSlice C x)`. -/
def fibJoinToArrowIso (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (B.fibJoinVertex n) ≅ HomotopyCategory.mk (B.fibArrowVertex n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : IsIso ((B.fibJoin n).res (B.fibArrow n) (fibArrowToJoin n) (fibArrowToJoin_proj n)
      (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n) (fibArrowBase_proj n)
      (fibArrowToJoin_base n)) :=
    isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_fibArrowToJoin f n) _ _ _ _ _
  asIso ((B.fibJoin n).res (B.fibArrow n) (fibArrowToJoin n) (fibArrowToJoin_proj n)
    (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n) (fibArrowBase_proj n)
    (fibArrowToJoin_base n))

/-- Comparison iso `fibArrowVertex n ≅ hemiTgtVertex n` in `ho(pointSlice C x)`. -/
def fibArrowToHemiTgtIso (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (B.fibArrowVertex n) ≅ HomotopyCategory.mk (B.hemiTgtVertex n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : IsIso ((B.fibArrow n).res (B.hemiTgt n) (hemiTgtToFibArrow n)
      (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _)
      (fibArrowBase n) (fibArrowBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
      (hemiTgtToFibArrow_base n)) :=
    isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_hemiTgtToFibArrow f n) _ _ _ _ _
  asIso ((B.fibArrow n).res (B.hemiTgt n) (hemiTgtToFibArrow n)
    (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _)
    (fibArrowBase n) (fibArrowBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
    (hemiTgtToFibArrow_base n))

/-- Comparison iso `hemiSrcVertex n ≅ pullVertex (n + 1)` in `ho(pointSlice C x)`. -/
def hemiSrcToPullIso (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (B.hemiSrcVertex n) ≅ HomotopyCategory.mk (B.pullVertex (n + 1)) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : IsIso ((B.hemiSrc n).res (B.pull (n + 1)) (pullToHemiSrc n)
      (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
      (hemiSrcBase n) (hemiSrcBase_proj n) (pullBase (n + 1)) (pullBase_proj (n + 1))
      (pullToHemiSrc_base n)) :=
    isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_pullToHemiSrc f n) _ _ _ _ _
  asIso ((B.hemiSrc n).res (B.pull (n + 1)) (pullToHemiSrc n)
    (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (hemiSrcBase n) (hemiSrcBase_proj n) (pullBase (n + 1)) (pullBase_proj (n + 1))
    (pullToHemiSrc_base n))

/-- Pre-truncation map `i_n : f^{Sⁿ} ⟶ x^{Sⁿ}` in `ho(pointSlice C x)`. -/
def rawI (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (B.fibJoinVertex n) ⟶ HomotopyCategory.mk (B.domVertex n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (B.fibJoinToArrowIso n).hom ≫ (B.fibArrowToHemiTgtIso n).hom ≫
    (B.hemiTgt n).res (B.dom n) (domToHemiTgt n)
      (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n)
      (domToHemiTgt_base n)

/-- Pre-truncation map `j_n : x^{Sⁿ} ⟶ x ×_y y^{Sⁿ}` in `ho(pointSlice C x)`. -/
def rawJ (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (B.domVertex n) ⟶ HomotopyCategory.mk (B.pullVertex n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (B.dom n).res (B.pull n) (pullToDom n)
    (by unfold pullToDom; exact arrowShapeMap_proj _ _ _)
    (domBase n) (domBase_proj n) (pullBase n) (pullBase_proj n)
    (pullToDom_base n)

/-- Pre-truncation hemisphere boundary map `δ_{n+1} : x ×_y y^{S^{n+1}} ⟶ f^{Sⁿ}` in
`ho(pointSlice C x)`. -/
def rawδ (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (B.pullVertex (n + 1)) ⟶ HomotopyCategory.mk (B.fibJoinVertex n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (B.hemiSrcToPullIso n).inv ≫
    (B.hemiSrc n).res (B.hemiTgt n) (hemiTgtToHemiSrc n)
      (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
      (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
      (hemiTgtToHemiSrc_base n) ≫
    (B.fibArrowToHemiTgtIso n).inv ≫ (B.fibJoinToArrowIso n).inv

theorem basePoint_comp_rawI (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) ≫ B.rawI n =
      (B.dom n).basePointHom (domBase n) (domBase_proj n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  dsimp only [rawI, fibJoinToArrowIso, fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res,
    EdgeLimitCone.basePointHom]
  rw [← Category.assoc, ← Category.assoc,
    edgeConeBasePoint_comp_resMap, edgeConeBasePoint_comp_resMap, edgeConeBasePoint_comp_resMap]

theorem basePoint_comp_rawJ (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (B.dom n).basePointHom (domBase n) (domBase_proj n) ≫ B.rawJ n =
      (B.pull n).basePointHom (pullBase n) (pullBase_proj n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  dsimp only [rawJ, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
  exact edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _

theorem basePoint_comp_rawδ (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (B.pull (n + 1)).basePointHom (pullBase (n + 1)) (pullBase_proj (n + 1)) ≫ B.rawδ n =
      (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hSrc : (B.pull (n + 1)).basePointHom (pullBase (n + 1)) (pullBase_proj (n + 1)) ≫
      (B.hemiSrcToPullIso n).inv =
      (B.hemiSrc n).basePointHom (hemiSrcBase n) (hemiSrcBase_proj n) := by
    rw [Iso.comp_inv_eq]
    dsimp only [hemiSrcToPullIso, asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
    exact (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  have hMid : (B.hemiSrc n).basePointHom (hemiSrcBase n) (hemiSrcBase_proj n) ≫
      (B.hemiSrc n).res (B.hemiTgt n) (hemiTgtToHemiSrc n)
        (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
        (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
        (hemiTgtToHemiSrc_base n) =
      (B.hemiTgt n).basePointHom (hemiTgtBase n) (hemiTgtBase_proj n) := by
    dsimp only [EdgeLimitCone.res, EdgeLimitCone.basePointHom]
    exact edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _
  have hTgt : (B.hemiTgt n).basePointHom (hemiTgtBase n) (hemiTgtBase_proj n) ≫
      (B.fibArrowToHemiTgtIso n).inv =
      (B.fibArrow n).basePointHom (fibArrowBase n) (fibArrowBase_proj n) := by
    rw [Iso.comp_inv_eq]
    dsimp only [fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
    exact (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  have hArr : (B.fibArrow n).basePointHom (fibArrowBase n) (fibArrowBase_proj n) ≫
      (B.fibJoinToArrowIso n).inv =
      (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
    rw [Iso.comp_inv_eq]
    dsimp only [fibJoinToArrowIso, asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
    exact (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  dsimp only [rawδ]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hSrc, hMid, hTgt, hArr]

/-! #### Pre-truncation vanishing of all three composites -/

theorem rawI_comp_rawJ_eq_terminal
    (hTerm : Nonempty (EdgeLimitCone f (arrowShapeProj (𝟙 (Δ[0] : SSet.{u}))))) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    B.rawI n ≫ B.rawJ n =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
        (B.pull n).basePointHom (pullBase n) (pullBase_proj n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨Q₀⟩ := hTerm
  let v₀ := (arrowShapeZero (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hv₀ : (arrowShapeProj (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌) v₀ =
      stdSimplex.obj₀Equiv.symm 0 := arrowShapeProj_zero_app _ _
  let φ₁ : pullShape.{u} n ⟶ arrowShape (𝟙 (Δ[0] : SSet.{u})) :=
    arrowShapeMap (i' := SSet.const (boundaryLastVertex n)) (i := 𝟙 (Δ[0] : SSet.{u}))
      (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Equator n))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let φ₂ : arrowShape (𝟙 (Δ[0] : SSet.{u})) ⟶ fibArrowShape.{u} n :=
    arrowShapeMap (i' := 𝟙 (Δ[0] : SSet.{u})) (i := stdSimplex.isTerminalObj₀.from (Equator n))
      (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n) (𝟙 (Δ[0] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hφ₁v : φ₁.app (op ⦋0⦌) (pullBase n) = v₀ := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (arrowShapeZero_map (i' := SSet.const (boundaryLastVertex.{u} n))
        (i := 𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Equator.{u} n))
        (stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    exact h
  have hφ₂v : φ₂.app (op ⦋0⦌) v₀ = fibArrowBase n := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Δ[0] : SSet.{u}))
        (i := stdSimplex.isTerminalObj₀.from (Equator.{u} n))
        (SSet.const (boundaryLastVertex.{u} n) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} n)
        (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact h.trans (congrArg ((arrowShapeZero _).app (op ⦋0⦌)) (const_app_zero _ _))
  have hFac : B.rawI n ≫ B.rawJ n =
      ((B.fibJoinToArrowIso n).hom ≫
        (B.fibArrow n).res Q₀ φ₂ (arrowShapeMap_proj _ _ _)
          (fibArrowBase n) (fibArrowBase_proj n) v₀ hv₀ hφ₂v) ≫
      Q₀.res (B.pull n) φ₁ (arrowShapeMap_proj _ _ _)
        v₀ hv₀ (pullBase n) (pullBase_proj n) hφ₁v := by
    dsimp only [rawI, rawJ, fibJoinToArrowIso, fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res]
    rw [Category.assoc, Category.assoc, Category.assoc]
    congr 1
    rw [edgeConeResMap_comp, edgeConeResMap_comp, edgeConeResMap_comp]
    exact edgeConeResMap_congr f _ _ _ _ _ (pullToDom_comp_domToHemiTgt_comp_fibArrow n)
      _ _ _ _ _ _ _ _
  rw [hFac]
  have hFin : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (Q₀.eval v₀ hv₀) :=
    isFinal_edgeConeEval_of_leftAnodyneVertex f (𝟙 (Δ[0] : SSet.{u}))
      (fun _ _ _ _ ↦ inferInstance) (stdSimplex.obj₀Equiv.symm 0) Q₀.cone Q₀.base_eq Q₀.isLimit
  exact comp_eq_terminal_basePoint hFin _ _ _ (Q₀.basePointHom v₀ hv₀)
    (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem rawδ_comp_rawI_eq_terminal
    (n : ℕ) (hTerm : Nonempty (EdgeLimitCone f (arrowShapeProj (𝟙 (Lower.{u} n))))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    B.rawδ n ≫ B.rawI n =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
        (B.dom n).basePointHom (domBase n) (domBase_proj n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨Q_L⟩ := hTerm
  let l₀ : (Lower.{u} n) _⦋0⦌ := (equatorLower n).app (op ⦋0⦌) (boundaryLastVertex n)
  let v₀ := (arrowShapeZero (𝟙 (Lower.{u} n))).app (op ⦋0⦌) l₀
  have hv₀ : (arrowShapeProj (𝟙 (Lower.{u} n))).app (op ⦋0⦌) v₀ =
      stdSimplex.obj₀Equiv.symm 0 := arrowShapeProj_zero_app _ _
  let φ₁ : domShape.{u} n ⟶ arrowShape (𝟙 (Lower.{u} n)) :=
    arrowShapeMap (i' := 𝟙 (Equator n)) (i := 𝟙 (Lower n))
      (equatorLower n) (equatorLower n) (by simp)
  let φ₂ : arrowShape (𝟙 (Lower.{u} n)) ⟶ hemiSrcShape.{u} n :=
    arrowShapeMap (i' := 𝟙 (Lower n)) (i := lowerSphere n)
      (𝟙 (Lower n)) (lowerSphere n) (by simp)
  have hφ₁v : φ₁.app (op ⦋0⦌) (domBase n) = v₀ :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Equator.{u} n)) (i := 𝟙 (Lower.{u} n))
        (equatorLower n) (equatorLower n) (by simp)) (op ⦋0⦌)) (boundaryLastVertex n)
  have hφ₂v : φ₂.app (op ⦋0⦌) v₀ = hemiSrcBase n :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Lower.{u} n)) (i := lowerSphere.{u} n)
        (𝟙 (Lower n)) (lowerSphere n) (by simp)) (op ⦋0⦌)) l₀
  have hFac : B.rawδ n ≫ B.rawI n =
      ((B.hemiSrcToPullIso n).inv ≫
        (B.hemiSrc n).res Q_L φ₂ (arrowShapeMap_proj _ _ _)
          (hemiSrcBase n) (hemiSrcBase_proj n) v₀ hv₀ hφ₂v) ≫
      Q_L.res (B.dom n) φ₁ (arrowShapeMap_proj _ _ _)
        v₀ hv₀ (domBase n) (domBase_proj n) hφ₁v := by
    dsimp only [rawδ, rawI]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    congr 1
    dsimp only [EdgeLimitCone.res]
    rw [edgeConeResMap_comp, edgeConeResMap_comp]
    exact edgeConeResMap_congr f _ _ _ _ _ (domToHemiTgt_comp_hemiTgtToHemiSrc n)
      _ _ _ _ _ _ _ _
  rw [hFac]
  have hFin : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (Q_L.eval v₀ hv₀) :=
    isFinal_edgeConeEval_of_leftAnodyneVertex f
      (simplicialJoinInl (Δ[0] : SSet.{u}) (Equator n))
      (leftAnodyneExtensions_simplicialJoinInl_point (Equator n))
      l₀ Q_L.cone Q_L.base_eq Q_L.isLimit
  exact comp_eq_terminal_basePoint hFin _ _ _ (Q_L.basePointHom v₀ hv₀)
    (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem rawJ_comp_rawδ_eq_terminal
    (n : ℕ) (hTerm : Nonempty (EdgeLimitCone f (arrowShapeProj (𝟙 (Upper.{u} n))))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    B.rawJ (n + 1) ≫ B.rawδ n =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
        (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨Q_U⟩ := hTerm
  let u₀ : (Upper.{u} n) _⦋0⦌ := (equatorUpper n).app (op ⦋0⦌) (boundaryLastVertex n)
  let v₀ := (arrowShapeZero (𝟙 (Upper.{u} n))).app (op ⦋0⦌) u₀
  have hv₀ : (arrowShapeProj (𝟙 (Upper.{u} n))).app (op ⦋0⦌) v₀ =
      stdSimplex.obj₀Equiv.symm 0 := arrowShapeProj_zero_app _ _
  let φ₁ : hemiTgtShape.{u} n ⟶ arrowShape (𝟙 (Upper.{u} n)) :=
    arrowShapeMap (i' := equatorUpper n) (i := 𝟙 (Upper n))
      (equatorUpper n) (𝟙 (Upper n)) (by simp)
  let φ₂ : arrowShape (𝟙 (Upper.{u} n)) ⟶ domShape.{u} (n + 1) :=
    arrowShapeMap (i' := 𝟙 (Upper n)) (i := 𝟙 (Sphere n))
      (upperSphere n) (upperSphere n) (by simp)
  have hφ₁v : φ₁.app (op ⦋0⦌) (hemiTgtBase n) = v₀ :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (arrowShapeZero_map (i' := equatorUpper.{u} n) (i := 𝟙 (Upper.{u} n))
        (equatorUpper n) (𝟙 (Upper n)) (by simp)) (op ⦋0⦌)) (boundaryLastVertex n)
  have hφ₂v : φ₂.app (op ⦋0⦌) v₀ = domBase (n + 1) := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Upper.{u} n)) (i := 𝟙 (Sphere.{u} n))
        (upperSphere n) (upperSphere n) (by simp)) (op ⦋0⦌)) u₀
    have hv : (upperSphere.{u} n).app (op ⦋0⦌) u₀ = boundaryLastVertex (n + 1) := by
      have hPush := ConcreteCategory.congr_hom
        (NatTrans.congr_app (isPushout_hemispheres.{u} n).w (op ⦋0⦌)) (boundaryLastVertex n)
      have hLow : (lowerSphere.{u} n).app (op ⦋0⦌)
          ((equatorLower n).app (op ⦋0⦌) (boundaryLastVertex n)) = boundaryLastVertex (n + 1) := by
        have h2 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (RelativeHomotopyBoundary.equatorLastVertex_lowerSphere.{u} n) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
        change (lowerSphere n).app (op ⦋0⦌) ((equatorLower n).app (op ⦋0⦌)
          ((SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) =
          (SSet.const (boundaryLastVertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Sphere n).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) at h2
        rwa [const_app_zero, const_app_zero] at h2
      exact hPush.symm.trans hLow
    exact h.trans (congrArg ((arrowShapeZero (𝟙 (Sphere n))).app (op ⦋0⦌)) hv)
  have hStep : B.rawJ (n + 1) ≫ (B.hemiSrcToPullIso n).inv =
      (B.dom (n + 1)).res (B.hemiSrc n) (hemiSrcToDom n)
        (by unfold hemiSrcToDom; exact arrowShapeMap_proj _ _ _)
        (domBase (n + 1)) (domBase_proj (n + 1)) (hemiSrcBase n) (hemiSrcBase_proj n)
        (hemiSrcToDom_base n) := by
    rw [Iso.comp_inv_eq]
    dsimp only [rawJ, hemiSrcToPullIso, asIso_hom, EdgeLimitCone.res]
    rw [edgeConeResMap_comp]
    exact (edgeConeResMap_congr f _ _ _ _ _ (pullToHemiSrc_comp_hemiSrcToDom n)
      _ _ _ _ _ _ _ _).symm
  have hFac : B.rawJ (n + 1) ≫ B.rawδ n =
      ((B.dom (n + 1)).res Q_U φ₂ (arrowShapeMap_proj _ _ _)
        (domBase (n + 1)) (domBase_proj (n + 1)) v₀ hv₀ hφ₂v) ≫
      (Q_U.res (B.hemiTgt n) φ₁ (arrowShapeMap_proj _ _ _)
        v₀ hv₀ (hemiTgtBase n) (hemiTgtBase_proj n) hφ₁v ≫
        (B.fibArrowToHemiTgtIso n).inv ≫ (B.fibJoinToArrowIso n).inv) := by
    dsimp only [rawδ]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hStep]
    have hMid : (B.dom (n + 1)).res (B.hemiSrc n) (hemiSrcToDom n)
          (by unfold hemiSrcToDom; exact arrowShapeMap_proj _ _ _)
          (domBase (n + 1)) (domBase_proj (n + 1)) (hemiSrcBase n) (hemiSrcBase_proj n)
          (hemiSrcToDom_base n) ≫
        (B.hemiSrc n).res (B.hemiTgt n) (hemiTgtToHemiSrc n)
          (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
          (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
          (hemiTgtToHemiSrc_base n) =
        (B.dom (n + 1)).res Q_U φ₂ (arrowShapeMap_proj _ _ _)
          (domBase (n + 1)) (domBase_proj (n + 1)) v₀ hv₀ hφ₂v ≫
        Q_U.res (B.hemiTgt n) φ₁ (arrowShapeMap_proj _ _ _)
          v₀ hv₀ (hemiTgtBase n) (hemiTgtBase_proj n) hφ₁v := by
      dsimp only [EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ (hemiTgtToHemiSrc_comp_hemiSrcToDom n)
        _ _ _ _ _ _ _ _
    rw [hMid]
    simp only [Category.assoc]
  rw [hFac]
  have hFin : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (Q_U.eval v₀ hv₀) :=
    isFinal_edgeConeEval_of_leftAnodyneVertex f
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))))
      (leftAnodyneExtensions_initialVertex_stdSimplex (n + 1))
      u₀ Q_U.cone Q_U.base_eq Q_U.isLimit
  have hBP : Q_U.basePointHom v₀ hv₀ ≫
      (Q_U.res (B.hemiTgt n) φ₁ (arrowShapeMap_proj _ _ _)
        v₀ hv₀ (hemiTgtBase n) (hemiTgtBase_proj n) hφ₁v ≫
        (B.fibArrowToHemiTgtIso n).inv ≫ (B.fibJoinToArrowIso n).inv) =
      (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
    have hStep1 : Q_U.basePointHom v₀ hv₀ ≫
        Q_U.res (B.hemiTgt n) φ₁ (arrowShapeMap_proj _ _ _)
          v₀ hv₀ (hemiTgtBase n) (hemiTgtBase_proj n) hφ₁v =
        (B.hemiTgt n).basePointHom (hemiTgtBase n) (hemiTgtBase_proj n) := by
      dsimp only [EdgeLimitCone.basePointHom, EdgeLimitCone.res]
      exact edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [← Category.assoc, ← Category.assoc, hStep1]
    have hTgt : (B.hemiTgt n).basePointHom (hemiTgtBase n) (hemiTgtBase_proj n) ≫
        (B.fibArrowToHemiTgtIso n).inv =
        (B.fibArrow n).basePointHom (fibArrowBase n) (fibArrowBase_proj n) := by
      rw [Iso.comp_inv_eq]
      dsimp only [fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
      exact (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    have hArr : (B.fibArrow n).basePointHom (fibArrowBase n) (fibArrowBase_proj n) ≫
        (B.fibJoinToArrowIso n).inv =
        (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
      rw [Iso.comp_inv_eq]
      dsimp only [fibJoinToArrowIso, asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
      exact (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    rw [hTgt, hArr]
  exact comp_eq_terminal_basePoint hFin _ _ _ (Q_U.basePointHom v₀ hv₀) hBP

/-! #### Comparison between any two `ArrowConeBundle f` -/

/-- Canonical pointed isomorphism between two `EdgeLimitCone f π` at the same vertex `v₀`. -/
def edgeLimitConeIso {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q₁ Q₂ : EdgeLimitCone f π) (v₀ : K _⦋0⦌)
    (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (Q₁.eval v₀ hv₀) ≅ HomotopyCategory.mk (Q₂.eval v₀ hv₀) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : IsIso (Q₁.res Q₂ (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl) :=
    isIso_res_of_categoricalEquivalences Q₁ Q₂ (𝟙 K) (Category.id_comp π)
      (by rw [simplicialOvercategoryRestrict_id]; exact categoricalEquivalences.id_mem _)
      v₀ hv₀ v₀ hv₀ rfl
  asIso (Q₁.res Q₂ (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl)

theorem edgeLimitConeIso_naturality {K' K : SSet.{u}} {π' : K' ⟶ (Δ[1] : SSet.{u})}
    {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q₁ Q₂ : EdgeLimitCone f π) (Q₁' Q₂' : EdgeLimitCone f π')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (edgeLimitConeIso Q₁ Q₂ v₀ hv₀).hom ≫ Q₂.res Q₂' φ hφ v₀ hv₀ v' hv' hφv =
      Q₁.res Q₁' φ hφ v₀ hv₀ v' hv' hφv ≫ (edgeLimitConeIso Q₁' Q₂' v' hv').hom := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  dsimp only [edgeLimitConeIso, asIso_hom, EdgeLimitCone.res]
  rw [edgeConeResMap_comp, edgeConeResMap_comp]
  exact edgeConeResMap_congr f _ _ _ _ _ (by simp) _ _ _ _ _ _ _ _

theorem basePoint_comp_edgeLimitConeIso {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q₁ Q₂ : EdgeLimitCone f π) (v₀ : K _⦋0⦌)
    (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    Q₁.basePointHom v₀ hv₀ ≫ (edgeLimitConeIso Q₁ Q₂ v₀ hv₀).hom = Q₂.basePointHom v₀ hv₀ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  dsimp only [edgeLimitConeIso, asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
  exact edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Compatibility of `rawI`, `rawJ`, `rawδ` between any two `ArrowConeBundle f`. -/
theorem bundle_iso_squares (B₁ B₂ : ArrowConeBundle f) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ((edgeLimitConeIso (B₁.fibJoin n) (B₂.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n)).hom ≫
        B₂.rawI n =
      B₁.rawI n ≫ (edgeLimitConeIso (B₁.dom n) (B₂.dom n) (domBase n) (domBase_proj n)).hom) ∧
    ((edgeLimitConeIso (B₁.dom n) (B₂.dom n) (domBase n) (domBase_proj n)).hom ≫ B₂.rawJ n =
      B₁.rawJ n ≫ (edgeLimitConeIso (B₁.pull n) (B₂.pull n) (pullBase n) (pullBase_proj n)).hom) ∧
    ((edgeLimitConeIso (B₁.pull (n + 1)) (B₂.pull (n + 1)) (pullBase (n + 1))
        (pullBase_proj (n + 1))).hom ≫ B₂.rawδ n =
      B₁.rawδ n ≫
        (edgeLimitConeIso (B₁.fibJoin n) (B₂.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n)).hom) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hFA := edgeLimitConeIso_naturality (B₁.fibJoin n) (B₂.fibJoin n)
    (B₁.fibArrow n) (B₂.fibArrow n) (fibArrowToJoin n) (fibArrowToJoin_proj n)
    (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n) (fibArrowBase_proj n)
    (fibArrowToJoin_base n)
  have hAH := edgeLimitConeIso_naturality (B₁.fibArrow n) (B₂.fibArrow n)
    (B₁.hemiTgt n) (B₂.hemiTgt n) (hemiTgtToFibArrow n)
    (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _)
    (fibArrowBase n) (fibArrowBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
    (hemiTgtToFibArrow_base n)
  have hHD := edgeLimitConeIso_naturality (B₁.hemiTgt n) (B₂.hemiTgt n)
    (B₁.dom n) (B₂.dom n) (domToHemiTgt n)
    (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
    (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n)
  have hDP := edgeLimitConeIso_naturality (B₁.dom n) (B₂.dom n)
    (B₁.pull n) (B₂.pull n) (pullToDom n)
    (by unfold pullToDom; exact arrowShapeMap_proj _ _ _)
    (domBase n) (domBase_proj n) (pullBase n) (pullBase_proj n) (pullToDom_base n)
  have hSP := edgeLimitConeIso_naturality (B₁.hemiSrc n) (B₂.hemiSrc n)
    (B₁.pull (n + 1)) (B₂.pull (n + 1)) (pullToHemiSrc n)
    (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (hemiSrcBase n) (hemiSrcBase_proj n) (pullBase (n + 1)) (pullBase_proj (n + 1))
    (pullToHemiSrc_base n)
  have hSH := edgeLimitConeIso_naturality (B₁.hemiSrc n) (B₂.hemiSrc n)
    (B₁.hemiTgt n) (B₂.hemiTgt n) (hemiTgtToHemiSrc n)
    (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
    (hemiTgtToHemiSrc_base n)
  refine ⟨?_, hDP, ?_⟩
  · dsimp only [rawI, fibJoinToArrowIso, fibArrowToHemiTgtIso, asIso_hom]
    rw [← Category.assoc, hFA, Category.assoc,
      ← Category.assoc _ _ ((B₂.hemiTgt n).res (B₂.dom n) (domToHemiTgt n) _ _ _ _ _ _),
      hAH, Category.assoc, Category.assoc, hHD]
    simp only [Category.assoc]
  · have hSPinv : (edgeLimitConeIso (B₁.pull (n + 1)) (B₂.pull (n + 1)) (pullBase (n + 1))
        (pullBase_proj (n + 1))).hom ≫ (B₂.hemiSrcToPullIso n).inv =
        (B₁.hemiSrcToPullIso n).inv ≫
          (edgeLimitConeIso (B₁.hemiSrc n) (B₂.hemiSrc n) (hemiSrcBase n) (hemiSrcBase_proj n)).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hSP.symm
    have hAHinv : (edgeLimitConeIso (B₁.hemiTgt n) (B₂.hemiTgt n) (hemiTgtBase n)
        (hemiTgtBase_proj n)).hom ≫ (B₂.fibArrowToHemiTgtIso n).inv =
        (B₁.fibArrowToHemiTgtIso n).inv ≫
          (edgeLimitConeIso (B₁.fibArrow n) (B₂.fibArrow n) (fibArrowBase n) (fibArrowBase_proj n)).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hAH.symm
    have hFAinv : (edgeLimitConeIso (B₁.fibArrow n) (B₂.fibArrow n) (fibArrowBase n)
        (fibArrowBase_proj n)).hom ≫ (B₂.fibJoinToArrowIso n).inv =
        (B₁.fibJoinToArrowIso n).inv ≫
          (edgeLimitConeIso (B₁.fibJoin n) (B₂.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n)).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hFA.symm
    dsimp only [rawδ]
    rw [← Category.assoc, hSPinv, Category.assoc,
      ← Category.assoc _ ((B₂.hemiSrc n).res (B₂.hemiTgt n) (hemiTgtToHemiSrc n) _ _ _ _ _ _),
      hSH, Category.assoc, Category.assoc,
      ← Category.assoc _ (B₂.fibArrowToHemiTgtIso n).inv,
      hAHinv, Category.assoc, hFAinv]
    simp only [Category.assoc]

/-! #### Functoriality of `rawI`, `rawJ`, `rawδ` under `pointSliceMap F x` -/

theorem map_raw_eq {D : SSet.{u}} [D.Quasicategory] (F : C ⟶ D)
    (hF : ∀ {K : SSet.{u}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F)) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory := quasicategory_simplicialOvercategory _
    let BF := B.map F hF
    let P := mapHomotopyCategory (pointSliceMap F x)
    (P.map (B.rawI n) ≫ eqToHom (congrArg HomotopyCategory.mk ((B.dom n).eval_map F _ _ _)) =
        eqToHom (congrArg HomotopyCategory.mk ((B.fibJoin n).eval_map F _ _ _)) ≫ BF.rawI n) ∧
    (P.map (B.rawJ n) ≫ eqToHom (congrArg HomotopyCategory.mk ((B.pull n).eval_map F _ _ _)) =
        eqToHom (congrArg HomotopyCategory.mk ((B.dom n).eval_map F _ _ _)) ≫ BF.rawJ n) ∧
    (P.map (B.rawδ n) ≫ eqToHom (congrArg HomotopyCategory.mk ((B.fibJoin n).eval_map F _ _ _)) =
        eqToHom (congrArg HomotopyCategory.mk ((B.pull (n + 1)).eval_map F _ _ _)) ≫ BF.rawδ n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
    (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory := quasicategory_simplicialOvercategory _
  let BF := B.map F hF
  let P := mapHomotopyCategory (pointSliceMap F x)
  have hRes : ∀ {K' K : SSet.{u}} [K'.Finite] [K.Finite]
      {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
      (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f π')
      (φ : K' ⟶ K) (hφ : φ ≫ π = π')
      (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
      (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
      (hφv : φ.app (op ⦋0⦌) v' = v₀),
      P.map (Q.res Q' φ hφ v₀ hv₀ v' hv' hφv) ≫
          eqToHom (congrArg HomotopyCategory.mk (Q'.eval_map F (hF _ Q'.isLimit) v' hv')) =
        eqToHom (congrArg HomotopyCategory.mk (Q.eval_map F (hF _ Q.isLimit) v₀ hv₀)) ≫
          (Q.map F (hF _ Q.isLimit)).res (Q'.map F (hF _ Q'.isLimit)) φ hφ v₀ hv₀ v' hv' hφv :=
    fun Q Q' φ hφ v₀ hv₀ v' hv' hφv ↦
      map_edgeConeResMap F f Q.cone Q.base_eq Q'.cone Q'.base_eq Q'.isLimit
        (hF _ Q'.isLimit) φ hφ v₀ hv₀ v' hv' hφv
  let _ := finite_domShape.{u} n
  let _ := finite_domShape.{u} (n + 1)
  let _ := finite_pullShape.{u} n
  let _ := finite_pullShape.{u} (n + 1)
  let _ := finite_hemiSrcShape.{u} n
  let _ := finite_hemiTgtShape.{u} n
  let _ := finite_fibArrowShape.{u} n
  let _ := finite_fibJoinShape.{u} n
  have hFA := hRes (B.fibJoin n) (B.fibArrow n) (fibArrowToJoin n) (fibArrowToJoin_proj n)
    (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n) (fibArrowBase_proj n)
    (fibArrowToJoin_base n)
  have hAH := hRes (B.fibArrow n) (B.hemiTgt n) (hemiTgtToFibArrow n)
    (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _)
    (fibArrowBase n) (fibArrowBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
    (hemiTgtToFibArrow_base n)
  have hHD := hRes (B.hemiTgt n) (B.dom n) (domToHemiTgt n)
    (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
    (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n)
  have hDP := hRes (B.dom n) (B.pull n) (pullToDom n)
    (by unfold pullToDom; exact arrowShapeMap_proj _ _ _)
    (domBase n) (domBase_proj n) (pullBase n) (pullBase_proj n) (pullToDom_base n)
  have hSP := hRes (B.hemiSrc n) (B.pull (n + 1)) (pullToHemiSrc n)
    (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (hemiSrcBase n) (hemiSrcBase_proj n) (pullBase (n + 1)) (pullBase_proj (n + 1))
    (pullToHemiSrc_base n)
  have hSH := hRes (B.hemiSrc n) (B.hemiTgt n) (hemiTgtToHemiSrc n)
    (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
    (hemiTgtToHemiSrc_base n)
  have hInv : ∀ {a b a' b' : _} (e : a ≅ b) (e' : a' ≅ b')
      (ha : P.obj a = a') (hb : P.obj b = b'),
      P.map e.hom ≫ eqToHom hb = eqToHom ha ≫ e'.hom →
      P.map e.inv ≫ eqToHom ha = eqToHom hb ≫ e'.inv := by
    intro a b a' b' e e' ha hb h
    rw [Iso.eq_comp_inv, Category.assoc, ← h, ← Category.assoc, ← P.map_comp, e.inv_hom_id,
      P.map_id, Category.id_comp]
  refine ⟨?_, hDP, ?_⟩
  · dsimp only [rawI, fibJoinToArrowIso, fibArrowToHemiTgtIso, asIso_hom]
    rw [P.map_comp, P.map_comp, Category.assoc, Category.assoc, hHD,
      reassoc_of% hAH, reassoc_of% hFA]
    rfl
  · have hSPinv := hInv (B.hemiSrcToPullIso n) (BF.hemiSrcToPullIso n) _ _ hSP
    have hAHinv := hInv (B.fibArrowToHemiTgtIso n) (BF.fibArrowToHemiTgtIso n) _ _ hAH
    have hFAinv := hInv (B.fibJoinToArrowIso n) (BF.fibJoinToArrowIso n) _ _ hFA
    dsimp only [rawδ]
    rw [P.map_comp, P.map_comp, P.map_comp, Category.assoc, Category.assoc, Category.assoc,
      hFAinv, reassoc_of% hAHinv, reassoc_of% hSH, reassoc_of% hSPinv]
    rfl

end ArrowConeBundle

end ArrowConeBundles

/-! ### The `0`-truncated relative homotopy sequence in `pointSlice C x` -/

section TruncatedSequence

/-- A complete realization of the relative homotopy sequence of a morphism `f : Edge x y` in
`pointSlice C x`: an `ArrowConeBundle f` together with pointed `0`-truncations of `f^{Sⁿ}`,
`x^{Sⁿ}`, and `x ×_y y^{Sⁿ}` for every `n : ℕ`. -/
structure RelativeHomotopySeq {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y) where
  cones : ArrowConeBundle f
  relTrunc (n : ℕ) : PointedZeroTruncData ((cones.fibJoin n).basePointEdge (fibJoinBase n) (fibJoinBase_proj n))
  domTrunc (n : ℕ) : PointedZeroTruncData ((cones.dom n).basePointEdge (domBase n) (domBase_proj n))
  pullTrunc (n : ℕ) : PointedZeroTruncData ((cones.pull n).basePointEdge (pullBase n) (pullBase_proj n))

namespace RelativeHomotopySeq

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
  (S : RelativeHomotopySeq f)

/-- `π_n(f)` as a pointed object in `pointSlice C x`. -/
abbrev relObj (n : ℕ) : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (overcategoryVertex (Edge.id x)) := (S.relTrunc n).vertex

/-- `π_n(x)` as a pointed object in `pointSlice C x`. -/
abbrev domObj (n : ℕ) : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (overcategoryVertex (Edge.id x)) := (S.domTrunc n).vertex

/-- `f^* π_n(y)` as a pointed object in `pointSlice C x`. -/
abbrev pullObj (n : ℕ) : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (overcategoryVertex (Edge.id x)) := (S.pullTrunc n).vertex

/-- The map `i_n : π_n(f) ⟶ π_n(x)` in `pointSlice C x`. -/
def iMap (n : ℕ) : PointedMorphism (S.relObj n) (S.domObj n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  truncPointedMorphism (S.relTrunc n) (S.domTrunc n) (S.cones.rawI n) (by
    rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]
    exact S.cones.basePoint_comp_rawI n)

/-- The map `j_n : π_n(x) ⟶ f^* π_n(y)` in `pointSlice C x`. -/
def jMap (n : ℕ) : PointedMorphism (S.domObj n) (S.pullObj n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  truncPointedMorphism (S.domTrunc n) (S.pullTrunc n) (S.cones.rawJ n) (by
    rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]
    exact S.cones.basePoint_comp_rawJ n)

/-- The hemisphere boundary map `δ_{n+1} : f^* π_{n+1}(y) ⟶ π_n(f)` in `pointSlice C x`. -/
def δMap (n : ℕ) : PointedMorphism (S.pullObj (n + 1)) (S.relObj n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  truncPointedMorphism (S.pullTrunc (n + 1)) (S.relTrunc n) (S.cones.rawδ n) (by
    rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]
    exact S.cones.basePoint_comp_rawδ n)

/-- All three terms are `0`-truncated objects in `pointSlice C x`. -/
theorem isTruncatedObject_rel (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (S.relObj n).obj :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (S.relTrunc n).isTruncatedObject

theorem isTruncatedObject_dom (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (S.domObj n).obj :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (S.domTrunc n).isTruncatedObject

theorem isTruncatedObject_pull (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (S.pullObj n).obj :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (S.pullTrunc n).isTruncatedObject

/-! #### Composite-vanishing equations in `ho(pointSlice C x)` -/

theorem iMap_comp_jMap_eq_terminal
    (hTerm : Nonempty (EdgeLimitCone f (arrowShapeProj (𝟙 (Δ[0] : SSet.{u}))))) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk (S.iMap n).edge ≫ homMk (S.jMap n).edge =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
        homMk (S.pullObj n).point := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [iMap, jMap, truncPointedMorphism_comp]
  exact truncPointedMorphism_eq_terminal (isFinal_overcategoryVertex_id x)
    (S.relTrunc n) (S.pullTrunc n) _ _
    ((S.cones.rawI_comp_rawJ_eq_terminal hTerm n).trans
      (congrArg (_ ≫ ·) (EdgeLimitCone.homMk_basePointEdge _ _ _).symm))

theorem δMap_comp_iMap_eq_terminal
    (n : ℕ) (hTerm : Nonempty (EdgeLimitCone f (arrowShapeProj (𝟙 (Lower.{u} n))))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk (S.δMap n).edge ≫ homMk (S.iMap n).edge =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
        homMk (S.domObj n).point := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [δMap, iMap, truncPointedMorphism_comp]
  exact truncPointedMorphism_eq_terminal (isFinal_overcategoryVertex_id x)
    (S.pullTrunc (n + 1)) (S.domTrunc n) _ _
    ((S.cones.rawδ_comp_rawI_eq_terminal n hTerm).trans
      (congrArg (_ ≫ ·) (EdgeLimitCone.homMk_basePointEdge _ _ _).symm))

theorem jMap_comp_δMap_eq_terminal
    (n : ℕ) (hTerm : Nonempty (EdgeLimitCone f (arrowShapeProj (𝟙 (Upper.{u} n))))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk (S.jMap (n + 1)).edge ≫ homMk (S.δMap n).edge =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
        homMk (S.relObj n).point := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [jMap, δMap, truncPointedMorphism_comp]
  exact truncPointedMorphism_eq_terminal (isFinal_overcategoryVertex_id x)
    (S.domTrunc (n + 1)) (S.relTrunc n) _ _
    ((S.cones.rawJ_comp_rawδ_eq_terminal n hTerm).trans
      (congrArg (_ ≫ ·) (EdgeLimitCone.homMk_basePointEdge _ _ _).symm))

/-! #### Uniqueness up to pointed isomorphism and exactness transfer -/

/-- Any two `RelativeHomotopySeq f` have canonical pointed isomorphisms in `ho(pointSlice C x)`
commuting with `iMap`, `jMap`, and `δMap`. -/
theorem exists_iso (S₁ S₂ : RelativeHomotopySeq f) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ (eRel : ∀ n, HomotopyCategory.mk (S₁.relObj n).obj ≅ HomotopyCategory.mk (S₂.relObj n).obj)
      (eDom : ∀ n, HomotopyCategory.mk (S₁.domObj n).obj ≅ HomotopyCategory.mk (S₂.domObj n).obj)
      (ePull : ∀ n, HomotopyCategory.mk (S₁.pullObj n).obj ≅ HomotopyCategory.mk (S₂.pullObj n).obj),
      (∀ n, homMk (S₁.relObj n).point ≫ (eRel n).hom = homMk (S₂.relObj n).point) ∧
      (∀ n, homMk (S₁.domObj n).point ≫ (eDom n).hom = homMk (S₂.domObj n).point) ∧
      (∀ n, homMk (S₁.pullObj n).point ≫ (ePull n).hom = homMk (S₂.pullObj n).point) ∧
      (∀ n, homMk (S₁.iMap n).edge ≫ (eDom n).hom = (eRel n).hom ≫ homMk (S₂.iMap n).edge) ∧
      (∀ n, homMk (S₁.jMap n).edge ≫ (ePull n).hom = (eDom n).hom ≫ homMk (S₂.jMap n).edge) ∧
      (∀ n, homMk (S₁.δMap n).edge ≫ (eRel n).hom = (ePull (n + 1)).hom ≫ homMk (S₂.δMap n).edge) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let mRel (n : ℕ) := truncPointedMorphism (S₁.relTrunc n) (S₂.relTrunc n)
    (ArrowConeBundle.edgeLimitConeIso (S₁.cones.fibJoin n) (S₂.cones.fibJoin n) _ _).hom
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]
        exact ArrowConeBundle.basePoint_comp_edgeLimitConeIso _ _ _ _)
  let mDom (n : ℕ) := truncPointedMorphism (S₁.domTrunc n) (S₂.domTrunc n)
    (ArrowConeBundle.edgeLimitConeIso (S₁.cones.dom n) (S₂.cones.dom n) _ _).hom
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]
        exact ArrowConeBundle.basePoint_comp_edgeLimitConeIso _ _ _ _)
  let mPull (n : ℕ) := truncPointedMorphism (S₁.pullTrunc n) (S₂.pullTrunc n)
    (ArrowConeBundle.edgeLimitConeIso (S₁.cones.pull n) (S₂.cones.pull n) _ _).hom
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]
        exact ArrowConeBundle.basePoint_comp_edgeLimitConeIso _ _ _ _)
  let (n : ℕ) : IsIso (homMk (mRel n).edge) := truncPointedMorphism_isIso _ _ _ _
  let (n : ℕ) : IsIso (homMk (mDom n).edge) := truncPointedMorphism_isIso _ _ _ _
  let (n : ℕ) : IsIso (homMk (mPull n).edge) := truncPointedMorphism_isIso _ _ _ _
  refine ⟨fun n ↦ asIso (homMk (mRel n).edge), fun n ↦ asIso (homMk (mDom n).edge),
    fun n ↦ asIso (homMk (mPull n).edge), fun n ↦ (mRel n).pointed, fun n ↦ (mDom n).pointed,
    fun n ↦ (mPull n).pointed, ?_, ?_, ?_⟩
  · intro n
    dsimp only [asIso_hom, iMap, mRel, mDom]
    rw [truncPointedMorphism_comp, truncPointedMorphism_comp]
    apply truncPointedMorphism_unique
    rw [truncPointedMorphism_comm, (ArrowConeBundle.bundle_iso_squares S₁.cones S₂.cones n).1]
  · intro n
    dsimp only [asIso_hom, jMap, mDom, mPull]
    rw [truncPointedMorphism_comp, truncPointedMorphism_comp]
    apply truncPointedMorphism_unique
    rw [truncPointedMorphism_comm, (ArrowConeBundle.bundle_iso_squares S₁.cones S₂.cones n).2.1]
  · intro n
    dsimp only [asIso_hom, δMap, mPull, mRel]
    rw [truncPointedMorphism_comp, truncPointedMorphism_comp]
    apply truncPointedMorphism_unique
    rw [truncPointedMorphism_comm, (ArrowConeBundle.bundle_iso_squares S₁.cones S₂.cones n).2.2]

private theorem cylinder_naturality_square_edges {D : SSet.{u}} [D.Quasicategory]
    {a0 a1 b0 b1 : D _⦋0⦌}
    (Eleft : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (f0 : Edge a0 b0) (f1 : Edge a1 b1) (gA : Edge a0 a1) (gB : Edge b0 b1)
    (hE0 : SSet.ι₀ ≫ Eleft = SSet.yonedaEquiv.symm f0.edge)
    (hE1 : SSet.ι₁ ≫ Eleft = SSet.yonedaEquiv.symm f1.edge)
    (hgA : gA.edge = HigherToposTheory.cylinderEdge Eleft (MonomorphismCriteria.iv (0 : Fin 2)))
    (hgB : gB.edge = HigherToposTheory.cylinderEdge Eleft (MonomorphismCriteria.iv (1 : Fin 2))) :
    homMk f0 ≫ homMk gB = homMk gA ≫ homMk f1 := by
  let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := MonomorphismCriteria.iv (0 : Fin 2)
  let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := MonomorphismCriteria.iv (1 : Fin 2)
  let hId : Edge (X := (Δ[1] : SSet.{u})) v0 v1 :=
    ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
      by change (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)) = v0
         rw [← stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 2), Category.comp_id,
           stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const],
      by change (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _)) = v1
         rw [← stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 2), Category.comp_id,
           stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]⟩
  have hNat := RelativeHomotopyBoundary.cylinder_naturality_square Eleft hE0 hE1 hId
  have h0Eq : (hId.map (SSet.yonedaEquiv.symm f0.edge)).edge = f0.edge := by
    rw [Edge.map_edge]
    show (SSet.yonedaEquiv.symm f0.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have h1Eq : (hId.map (SSet.yonedaEquiv.symm f1.edge)).edge = f1.edge := by
    rw [Edge.map_edge]
    show (SSet.yonedaEquiv.symm f1.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hSrc0 : (SSet.yonedaEquiv.symm f0.edge).app (op ⦋0⦌) v0 = a0 :=
    ((hId.map (SSet.yonedaEquiv.symm f0.edge)).src_eq.symm.trans (congrArg (D.δ 1) h0Eq)).trans f0.src_eq
  have hTgt0 : (SSet.yonedaEquiv.symm f0.edge).app (op ⦋0⦌) v1 = b0 :=
    ((hId.map (SSet.yonedaEquiv.symm f0.edge)).tgt_eq.symm.trans (congrArg (D.δ 0) h0Eq)).trans f0.tgt_eq
  have hSrc1 : (SSet.yonedaEquiv.symm f1.edge).app (op ⦋0⦌) v0 = a1 :=
    ((hId.map (SSet.yonedaEquiv.symm f1.edge)).src_eq.symm.trans (congrArg (D.δ 1) h1Eq)).trans f1.src_eq
  have hTgt1 : (SSet.yonedaEquiv.symm f1.edge).app (op ⦋0⦌) v1 = b1 :=
    ((hId.map (SSet.yonedaEquiv.symm f1.edge)).tgt_eq.symm.trans (congrArg (D.δ 0) h1Eq)).trans f1.tgt_eq
  have key : ∀ {u0 u1 w0 w1 u0' u1' w0' w1' : D _⦋0⦌}
      (hu0 : u0 = u0') (hu1 : u1 = u1') (hw0 : w0 = w0') (hw1 : w1 = w1')
      (p0 : Edge u0 w0) (p1 : Edge u1 w1) (qA : Edge u0 u1) (qB : Edge w0 w1)
      (p0' : Edge u0' w0') (p1' : Edge u1' w1') (qA' : Edge u0' u1') (qB' : Edge w0' w1'),
      p0.edge = p0'.edge → p1.edge = p1'.edge → qA.edge = qA'.edge → qB.edge = qB'.edge →
      homMk p0 ≫ homMk qB = homMk qA ≫ homMk p1 →
      homMk p0' ≫ homMk qB' = homMk qA' ≫ homMk p1' := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl p0 p1 qA qB p0' p1' qA' qB' hp0 hp1 hqA hqB hN
    rw [← Edge.ext hp0, ← Edge.ext hp1, ← Edge.ext hqA, ← Edge.ext hqB]
    exact hN
  exact key hSrc0 hSrc1 hTgt0 hTgt1
    (hId.map (SSet.yonedaEquiv.symm f0.edge))
    (hId.map (SSet.yonedaEquiv.symm f1.edge))
    (RelativeHomotopyBoundary.cylinderCompEdge Eleft hE0 hE1 v0)
    (RelativeHomotopyBoundary.cylinderCompEdge Eleft hE0 hE1 v1)
    f0 f1 gA gB h0Eq h1Eq hgA.symm hgB.symm hNat

set_option maxHeartbeats 600000 in
/-- Transport `IsExactPointedPair` along a homotopy-category pointed isomorphism of composable
pairs `(A --α--> B --β--> C) ≅ (A' --α'--> B' --β'--> C')`. -/
theorem isExactPointedPair_of_pointedIso {D : SSet.{u}} [D.Quasicategory] {t : D _⦋0⦌}
    {A B C A' B' C' : PointedVertex D t}
    {α : PointedMorphism A B} {β : PointedMorphism B C}
    {α' : PointedMorphism A' B'} {β' : PointedMorphism B' C'}
    (h : IsExactPointedPair α β)
    (eA : HomotopyCategory.mk A.obj ≅ HomotopyCategory.mk A'.obj)
    (eB : HomotopyCategory.mk B.obj ≅ HomotopyCategory.mk B'.obj)
    (eC : HomotopyCategory.mk C.obj ≅ HomotopyCategory.mk C'.obj)
    (hα : homMk α.edge ≫ eB.hom = eA.hom ≫ homMk α'.edge)
    (hβ : homMk β.edge ≫ eC.hom = eB.hom ≫ homMk β'.edge)
    (hPoint : homMk C.point ≫ eC.hom = homMk C'.point) :
    IsExactPointedPair α' β' := by
  let K₀ := h.choose
  obtain ⟨uB, huB⟩ := exists_edge_of_homotopyCategory_hom eB.hom
  obtain ⟨uC, huC⟩ := exists_edge_of_homotopyCategory_hom eC.hom
  have huBIso : IsIso (homMk uB) := huB ▸ inferInstance
  have huCIso : IsIso (homMk uC) := huC ▸ inferInstance
  obtain ⟨s₁, hs₁l, hs₁t, hs₁b, hs₁r⟩ :=
    DisjointCoproductPullback.exists_square_of_commuting_edges β.edge uB uC β'.edge
      (by rw [huB, huC]; exact hβ)
  obtain ⟨s₂, hs₂l, hs₂t, hs₂b, hs₂r⟩ :=
    DisjointCoproductPullback.exists_square_of_commuting_edges C.point (Edge.id t) uC C'.point
      (by rw [huC, HomotopyCategory.homMk_id, Category.id_comp]; exact hPoint)
  have hSideEqs :
      (DisjointCoproductPullback.upperSide = (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.bottomSide = (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.leftSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))) ∧
      (DisjointCoproductPullback.rightSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl))
  rw [hSideEqs.1] at hs₁l hs₂l
  rw [hSideEqs.2.1] at hs₁r hs₂r
  rw [hSideEqs.2.2.1] at hs₁t hs₂t
  rw [hSideEqs.2.2.2] at hs₁b hs₂b
  have hIsoOfEdge : ∀ {a₁ b₁ a₂ b₂ : D _⦋0⦌} (p : Edge a₁ b₁) (q : Edge a₂ b₂),
      p.edge = q.edge → IsIso (homMk p) → IsIso (homMk q) := by
    intro a₁ b₁ a₂ b₂ p q hpq hp
    obtain rfl : a₁ = a₂ := p.src_eq.symm.trans ((congrArg (D.δ 1) hpq).trans q.src_eq)
    obtain rfl : b₁ = b₂ := p.tgt_eq.symm.trans ((congrArg (D.δ 0) hpq).trans q.tgt_eq)
    rwa [← Edge.ext hpq]
  have hPushCyl : IsPushout
      (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u}))
      (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u}))
      (SSet.horn₂₂.ι₀₂ ▷ (Δ[1] : SSet.{u}))
      (SSet.horn₂₂.ι₁₂ ▷ (Δ[1] : SSet.{u})) :=
    SSet.horn₂₂.isPushout.map (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))
  have hGlue : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ s₁ =
      (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ s₂ := by
    have hEq (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D) :
        (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ s =
          snd (Δ[0] : SSet.{u}) Δ[1] ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ s := by
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, stdSimplex.δ_zero_eq_const, Category.assoc, lift_fst, SSet.comp_const,
          SSet.comp_const]
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
    rw [hEq s₁, hEq s₂, hs₁b, hs₂b]
  let ε : (Λ[2, 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D := hPushCyl.desc s₁ s₂ hGlue
  have hε₀ : SSet.ι₀ ≫ ε = RelativeHomotopyBoundary.cospanEdges β.edge C.point := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hPushCyl.inl_desc,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inl_desc]
      exact hs₁l
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hPushCyl.inr_desc,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inr_desc]
      exact hs₂l
  have hε₁ : SSet.ι₁ ≫ ε = RelativeHomotopyBoundary.cospanEdges β'.edge C'.point := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hPushCyl.inl_desc,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inl_desc]
      exact hs₁r
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hPushCyl.inr_desc,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inr_desc]
      exact hs₂r
  have hεEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder ε := by
    apply (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff ε).2
    intro v
    have hV : (∃ j : Fin 2, SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = v) ∨
        (∃ j : Fin 2, SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = v) := by
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
      fin_cases j
      · left; refine ⟨0, Subtype.ext ?_⟩; rw [← hj]; apply stdSimplex.obj₀Equiv.injective; decide
      · right; refine ⟨0, Subtype.ext ?_⟩; rw [← hj]; apply stdSimplex.obj₀Equiv.injective; decide
      · left; refine ⟨1, Subtype.ext ?_⟩; rw [← hj]; apply stdSimplex.obj₀Equiv.injective; decide
    have hCylApp (ι : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
        (hs : (ι ▷ (Δ[1] : SSet.{u})) ≫ ε = s) (j : Fin 2)
        (hv : ι.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = v) :
        HigherToposTheory.cylinderEdge ε v =
          SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ s) := by
      rw [HigherToposTheory.cylinderEdge, ← hv, ← SSet.const_comp,
        ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, hs]
    rcases hV with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hE := hCylApp SSet.horn₂₂.ι₀₂ s₁ (hPushCyl.inl_desc _ _ _) j hj
      fin_cases j
      · change HigherToposTheory.cylinderEdge ε v =
            SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s₁) at hE
        rw [hs₁t, Equiv.apply_symm_apply] at hE
        exact hIsoOfEdge uB _ (by rw [Edge.mk'_edge, hE]) huBIso
      · change HigherToposTheory.cylinderEdge ε v =
            SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s₁) at hE
        rw [hs₁b, Equiv.apply_symm_apply] at hE
        exact hIsoOfEdge uC _ (by rw [Edge.mk'_edge, hE]) huCIso
    · have hE := hCylApp SSet.horn₂₂.ι₁₂ s₂ (hPushCyl.inr_desc _ _ _) j hj
      fin_cases j
      · change HigherToposTheory.cylinderEdge ε v =
            SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s₂) at hE
        rw [hs₂t, Equiv.apply_symm_apply] at hE
        exact hIsoOfEdge (Edge.id t) _ (by rw [Edge.mk'_edge, hE])
          (by rw [HomotopyCategory.homMk_id]; infer_instance)
      · change HigherToposTheory.cylinderEdge ε v =
            SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s₂) at hE
        rw [hs₂b, Equiv.apply_symm_apply] at hE
        exact hIsoOfEdge uC _ (by rw [Edge.mk'_edge, hE]) huCIso
  let i : (Λ[2, 2] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) :=
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  have hInrK₀ : i ≫ arrowCoherentSquare K₀.square = RelativeHomotopyBoundary.cospanEdges β.edge C.point := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [(RelativeHomotopyBoundary.arrowCoherentSquare_cospan_legs K₀.square).1, K₀.bottom_eq,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inl_desc]
    · rw [(RelativeHomotopyBoundary.arrowCoherentSquare_cospan_legs K₀.square).2, K₀.right_eq,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inr_desc]
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      i (arrowCoherentSquare K₀.square) ε (hε₀.trans hInrK₀.symm)
      ((isIso_homMk_iff_nonempty_invStruct _).1 hεEq)
  have hE : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder E :=
    (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  let q' : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D := SSet.ι₁ ≫ E
  have hq'Lim : IsLimitDiagram q' :=
    (HigherToposTheory.limitDiagram_iff_of_equivalenceCylinder E hE).1 (hE₀.symm ▸
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram K₀.square).1 K₀.isCartesian)
  have hq'Base : i ≫ q' = RelativeHomotopyBoundary.cospanEdges β'.edge C'.point := by
    dsimp only [q']
    rw [← SSet.ι₁_comp_assoc, hEbase, hε₁]
  let K' : RelativeHomotopyBoundary.KernelSquare β' :=
    RelativeHomotopyBoundary.kernelSquareOfLimitCone β' q' hq'Lim hq'Base
  let leftLeg : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) :=
    lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
      horn22LeftConeIsoSquare.inv
  let Eleft : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D := (leftLeg ▷ (Δ[1] : SSet.{u})) ≫ E
  have hEleft₀ : SSet.ι₀ ≫ Eleft = SSet.yonedaEquiv.symm K₀.inclusion.edge := by
    dsimp only [Eleft, leftLeg]
    rw [SSet.ι₀_comp_assoc, hE₀, arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      Category.assoc, Iso.inv_hom_id_assoc, ← arrowVertexEquiv_δ_comp K₀.square 1, K₀.left_eq]
  have hEleft₁ : SSet.ι₁ ≫ Eleft = SSet.yonedaEquiv.symm K'.inclusion.edge := by
    dsimp only [Eleft, leftLeg]
    rw [SSet.ι₁_comp_assoc]
    have hArrow : arrowCoherentSquare K'.square = q' := by
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change horn22LeftConeIsoSquare.hom ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (horn22LeftConeIsoSquare.inv ≫ q')) = q'
      rw [MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]
    change (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
      horn22LeftConeIsoSquare.inv) ≫ q' = SSet.yonedaEquiv.symm K'.inclusion.edge
    rw [← hArrow, arrowCoherentSquare_eq_horn22LeftConeIsoSquare, Category.assoc,
      Iso.inv_hom_id_assoc, ← arrowVertexEquiv_δ_comp K'.square 1, K'.left_eq]
  let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let eKraw := RelativeHomotopyBoundary.cylinderCompEdge Eleft hEleft₀ hEleft₁ v0
  let eBraw := RelativeHomotopyBoundary.cylinderCompEdge Eleft hEleft₀ hEleft₁ v1
  have hEdgeApp0 {u₁ u₂ : D _⦋0⦌} (p : Edge u₁ u₂) :
      (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v0 = u₁ := by
    have h1 : (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v0 =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact p.src_eq
  have hEdgeApp1 {u₁ u₂ : D _⦋0⦌} (p : Edge u₁ u₂) :
      (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v1 = u₂ := by
    have h1 : (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v1 =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact p.tgt_eq
  have hSrc0 := hEdgeApp0 K₀.inclusion
  have hSrc1 := hEdgeApp0 K'.inclusion
  have hTgt0 := hEdgeApp1 K₀.inclusion
  have hTgt1 := hEdgeApp1 K'.inclusion
  let eK : Edge K₀.obj K'.obj := ⟨eKraw.edge, eKraw.src_eq.trans hSrc0, eKraw.tgt_eq.trans hSrc1⟩
  let eB_edge : Edge B.obj B'.obj := ⟨eBraw.edge, eBraw.src_eq.trans hTgt0, eBraw.tgt_eq.trans hTgt1⟩
  let : IsIso (homMk eK) := by
    have hEq := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff E).1 hE
      (leftLeg.app (op ⦋0⦌) v0)
    have hEd : eK.edge = HigherToposTheory.cylinderEdge E (leftLeg.app (op ⦋0⦌) v0) := by
      change HigherToposTheory.cylinderEdge Eleft v0 = _
      dsimp only [Eleft, HigherToposTheory.cylinderEdge]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hIsoOfEdge _ _ (by rw [Edge.mk'_edge, hEd]) hEq
  have heBEq : eB_edge.edge = uB.edge := by
    change HigherToposTheory.cylinderEdge Eleft v1 = uB.edge
    have hV1 : leftLeg.app (op ⦋0⦌) v1 =
        i.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) v0) := by
      apply (horn22LeftConeIsoSquare.app (op ⦋0⦌)).toEquiv.injective
      change ((leftLeg ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v1) =
        ((SSet.horn₂₂.ι₀₂ ≫ i ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v0)
      dsimp only [leftLeg]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hSqI : SSet.horn₂₂.ι₀₂ ≫ i ≫ horn22LeftConeIsoSquare.hom =
          lift (SSet.const (MonomorphismCriteria.iv (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
        have h1 := (RelativeHomotopyBoundary.arrowCoherentSquare_cospan_legs
          (MonoidalClosed.curry (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])))).1
        rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, MonoidalClosed.uncurry_curry,
          Category.comp_id] at h1
        rw [MonomorphismCriteria.curry_arrowEndpoint_eq _ 1, MonoidalClosed.uncurry_curry,
          Category.comp_id] at h1
        exact h1
      rw [hSqI]
      apply Prod.ext <;> (apply stdSimplex.obj₀Equiv.injective; decide)
    dsimp only [Eleft, HigherToposTheory.cylinderEdge]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hV1,
      ← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, hEbase,
      ← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc,
      hPushCyl.inl_desc, hs₁t, Equiv.apply_symm_apply]
  have hSqK : homMk K₀.inclusion ≫ eB.hom = homMk eK ≫ homMk K'.inclusion := by
    have hStep := cylinder_naturality_square_edges Eleft K₀.inclusion K'.inclusion eK eB_edge
      hEleft₀ hEleft₁ rfl rfl
    rw [Edge.ext heBEq, huB] at hStep
    exact hStep
  exact h.of_iso_square K' eA eB hα ⟨asIso (homMk eK), hSqK⟩

/-- Exactness at every position is independent of the choice of `RelativeHomotopySeq f`. -/
theorem exactness_iff (S₁ S₂ : RelativeHomotopySeq f) :
    (∀ n, IsExactPointedPair (S₁.iMap n) (S₁.jMap n)) ∧
    (∀ n, IsExactPointedPair (S₁.δMap n) (S₁.iMap n)) ∧
    (∀ n, IsExactPointedPair (S₁.jMap (n + 1)) (S₁.δMap n)) ↔
    (∀ n, IsExactPointedPair (S₂.iMap n) (S₂.jMap n)) ∧
    (∀ n, IsExactPointedPair (S₂.δMap n) (S₂.iMap n)) ∧
    (∀ n, IsExactPointedPair (S₂.jMap (n + 1)) (S₂.δMap n)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hDir : ∀ (A B : RelativeHomotopySeq f),
      (∀ n, IsExactPointedPair (A.iMap n) (A.jMap n)) ∧
      (∀ n, IsExactPointedPair (A.δMap n) (A.iMap n)) ∧
      (∀ n, IsExactPointedPair (A.jMap (n + 1)) (A.δMap n)) →
      (∀ n, IsExactPointedPair (B.iMap n) (B.jMap n)) ∧
      (∀ n, IsExactPointedPair (B.δMap n) (B.iMap n)) ∧
      (∀ n, IsExactPointedPair (B.jMap (n + 1)) (B.δMap n)) := by
    intro A B ⟨hIJ, hDI, hJD⟩
    obtain ⟨eRel, eDom, ePull, hPRel, hPDom, hPPull, hI, hJ, hD⟩ := exists_iso A B
    exact ⟨fun n ↦ isExactPointedPair_of_pointedIso (hIJ n) (eRel n) (eDom n) (ePull n)
        (hI n) (hJ n) (hPPull n),
      fun n ↦ isExactPointedPair_of_pointedIso (hDI n) (ePull (n + 1)) (eRel n) (eDom n)
        (hD n) (hI n) (hPDom n),
      fun n ↦ isExactPointedPair_of_pointedIso (hJD n) (eDom (n + 1)) (ePull (n + 1)) (eRel n)
        (hJ (n + 1)) (hD n) (hPRel n)⟩
  exact ⟨hDir S₁ S₂, hDir S₂ S₁⟩

/-! #### Functoriality under functors preserving finite limits and slice `0`-truncations -/

theorem edgeLimitCone_map_basePointEdge {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y} (F : C ⟶ D)
    {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (Q : EdgeLimitCone f π) (hLimF : IsLimitDiagram (Q.cone ≫ F))
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    letI : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory := quasicategory_simplicialOvercategory _
    eqToHom (congrArg HomotopyCategory.mk (pointSliceMap_id F x).symm) ≫
      homMk ((Q.basePointEdge v₀ hv₀).map (pointSliceMap F x)) ≫
      eqToHom (congrArg HomotopyCategory.mk (Q.eval_map F hLimF v₀ hv₀)) =
    homMk ((Q.map F hLimF).basePointEdge v₀ hv₀) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
    (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory := quasicategory_simplicialOvercategory _
  rw [EdgeLimitCone.homMk_basePointEdge]
  have hM : homMk ((Q.basePointEdge v₀ hv₀).map (pointSliceMap F x)) =
      (mapHomotopyCategory (pointSliceMap F x)).map (Q.basePointHom v₀ hv₀) := by
    rw [← EdgeLimitCone.homMk_basePointEdge]; rfl
  rw [hM]
  have hBpEq : ∀ {E : SSet.{u}} [E.Quasicategory] {u v : E _⦋0⦌} (g : Edge u v)
      (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ E)
      (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram g π)
      (hlim : IsLimitDiagram q),
      edgeConeBasePoint g q hq hlim v₀ hv₀ =
      eqToHom (congrArg HomotopyCategory.mk (edgeConeEval_constEdgeCone g v₀ hv₀).symm) ≫
      edgeConeResMap g (constEdgeCone g π) (inr_constEdgeCone g π) q hq hlim
        (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl := by
    intro E _ u v g q hq hlim
    dsimp only [edgeConeBasePoint, edgeConeResMap]
    let R := simplicialOvercategoryRestrict (𝟙 K) (edgeDiagram_precomp g (𝟙 K) (Category.id_comp π))
    have hR : R = 𝟙 _ := simplicialOvercategoryRestrict_id (edgeDiagram g π)
    have hV : R.app (op ⦋0⦌) (coneSliceVertex (constEdgeCone g π) (inr_constEdgeCone g π)) =
        coneSliceVertex (constEdgeCone g π) (inr_constEdgeCone g π) := by rw [hR]; rfl
    let tq := (isTerminal_coneSliceVertex hq hlim).some
    have hF : tq.from (HomotopyCategory.mk
        (R.app (op ⦋0⦌) (coneSliceVertex (constEdgeCone g π) (inr_constEdgeCone g π)))) =
        eqToHom (congrArg HomotopyCategory.mk hV) ≫
        tq.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone g π) (inr_constEdgeCone g π))) :=
      tq.hom_ext _ _
    rw [hF, Functor.map_comp, eqToHom_map, ← Category.assoc, ← Category.assoc,
      eqToHom_trans, eqToHom_trans]
  have hRes := map_edgeConeResMap F f
    (constEdgeCone f π) (inr_constEdgeCone f π)
    Q.cone Q.base_eq Q.isLimit hLimF (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl
  have hId : (constEdgeCone f π) ≫ F = constEdgeCone (f.map F) π := comp_constEdgeCone F f π
  have hEqRes : edgeConeResMap (f.map F) (constEdgeCone f π ≫ F)
      (by rw [← Category.assoc, inr_constEdgeCone, edgeDiagram_postcomp])
      (Q.cone ≫ F) (by rw [← Category.assoc, Q.base_eq, edgeDiagram_postcomp]) hLimF
      (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl =
      eqToHom (congrArg HomotopyCategory.mk (by
        have : edgeConeEval (f.map F) (constEdgeCone f π ≫ F)
            (by rw [← Category.assoc, inr_constEdgeCone, edgeDiagram_postcomp]) v₀ hv₀ =
            edgeConeEval (f.map F) (constEdgeCone (f.map F) π)
              (inr_constEdgeCone (f.map F) π) v₀ hv₀ := by congr 1
        exact this)) ≫
      edgeConeResMap (f.map F) (constEdgeCone (f.map F) π) (inr_constEdgeCone (f.map F) π)
        (Q.cone ≫ F) (by rw [← Category.assoc, Q.base_eq, edgeDiagram_postcomp]) hLimF
        (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl := by
    have key : ∀ (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D)
        (hc : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = edgeDiagram (f.map F) π)
        (heq : c = constEdgeCone (f.map F) π),
        edgeConeResMap (f.map F) c hc (Q.cone ≫ F)
            (by rw [← Category.assoc, Q.base_eq, edgeDiagram_postcomp]) hLimF
            (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl =
        eqToHom (congrArg HomotopyCategory.mk (by subst heq; rfl)) ≫
        edgeConeResMap (f.map F) (constEdgeCone (f.map F) π) (inr_constEdgeCone (f.map F) π)
            (Q.cone ≫ F) (by rw [← Category.assoc, Q.base_eq, edgeDiagram_postcomp]) hLimF
            (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl := by
      intro c hc heq; subst heq; rw [eqToHom_refl, Category.id_comp]
    exact key (constEdgeCone f π ≫ F) _ hId
  change eqToHom _ ≫ (mapHomotopyCategory (pointSliceMap F x)).map
      (edgeConeBasePoint f Q.cone Q.base_eq Q.isLimit v₀ hv₀) ≫ eqToHom _ =
    edgeConeBasePoint (f.map F) (Q.cone ≫ F)
      (by rw [← Category.assoc, Q.base_eq, edgeDiagram_postcomp]) hLimF v₀ hv₀
  rw [hBpEq f Q.cone Q.base_eq Q.isLimit, hBpEq (f.map F) (Q.cone ≫ F) _ hLimF,
    (mapHomotopyCategory (pointSliceMap F x)).map_comp, eqToHom_map]
  rw [Category.assoc (eqToHom _), hRes, hEqRes]
  simp only [← Category.assoc, eqToHom_trans]

/-- Push a `RelativeHomotopySeq f` forward along a functor `F : C ⟶ D` that preserves finite limit
diagrams and `0`-truncations in `pointSlice C x`. -/
def map {D : SSet.{u}} [D.Quasicategory] (F : C ⟶ D)
    (hLim : ∀ {K : SSet.{u}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F))
    (hTrunc : ∀ {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
      (τ : Edge a t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) →
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (τ.map (pointSliceMap F x)).edge)) :
    RelativeHomotopySeq (f.map F) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
    (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory := quasicategory_simplicialOvercategory _
  let BF := S.cones.map F hLim
  exact
    { cones := BF
      relTrunc := fun n ↦
        let _ := finite_fibJoinShape.{u} n
        ((S.relTrunc n).map (pointSliceMap F x) (hTrunc _ (S.relTrunc n).isLoc)).ofEq
          (pointSliceMap_id F x) ((S.cones.fibJoin n).eval_map F _ _ _)
          (edgeLimitCone_map_basePointEdge F (S.cones.fibJoin n)
            (hLim _ (S.cones.fibJoin n).isLimit) (fibJoinBase n) (fibJoinBase_proj n))
      domTrunc := fun n ↦
        let _ := finite_domShape.{u} n
        ((S.domTrunc n).map (pointSliceMap F x) (hTrunc _ (S.domTrunc n).isLoc)).ofEq
          (pointSliceMap_id F x) ((S.cones.dom n).eval_map F _ _ _)
          (edgeLimitCone_map_basePointEdge F (S.cones.dom n)
            (hLim _ (S.cones.dom n).isLimit) (domBase n) (domBase_proj n))
      pullTrunc := fun n ↦
        let _ := finite_pullShape.{u} n
        ((S.pullTrunc n).map (pointSliceMap F x) (hTrunc _ (S.pullTrunc n).isLoc)).ofEq
          (pointSliceMap_id F x) ((S.cones.pull n).eval_map F _ _ _)
          (edgeLimitCone_map_basePointEdge F (S.cones.pull n)
            (hLim _ (S.cones.pull n).isLimit) (pullBase n) (pullBase_proj n)) }

set_option maxHeartbeats 600000 in
/-- Exactness of `(S.map F hLim hTrunc)` is equivalent to exactness of the `pointSliceMap F x`-image
of `S`! -/
theorem exactness_map_iff_pointSliceMap {D : SSet.{u}} [D.Quasicategory] (F : C ⟶ D)
    (hLim : ∀ {K : SSet.{u}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F))
    (hTrunc : ∀ {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
      (τ : Edge a t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) →
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (τ.map (pointSliceMap F x)).edge)) :
    let SF := S.map F hLim hTrunc
    ((∀ n, IsExactPointedPair (SF.iMap n) (SF.jMap n)) ∧
      (∀ n, IsExactPointedPair (SF.δMap n) (SF.iMap n)) ∧
      (∀ n, IsExactPointedPair (SF.jMap (n + 1)) (SF.δMap n))) ↔
    ((∀ n, IsExactPointedPair ((S.iMap n).map (pointSliceMap F x))
        ((S.jMap n).map (pointSliceMap F x))) ∧
      (∀ n, IsExactPointedPair ((S.δMap n).map (pointSliceMap F x))
        ((S.iMap n).map (pointSliceMap F x))) ∧
      (∀ n, IsExactPointedPair ((S.jMap (n + 1)).map (pointSliceMap F x))
        ((S.δMap n).map (pointSliceMap F x)))) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
    (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory := quasicategory_simplicialOvercategory _
  let SF := S.map F hLim hTrunc
  let P := mapHomotopyCategory (pointSliceMap F x)
  have hKeyOfEq : ∀ {a b c : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌} (h : a = b) (e : Edge a c),
      homMk (e.ofEq h rfl) = eqToHom (congrArg HomotopyCategory.mk h.symm) ≫ homMk e := by
    rintro a _ c rfl e; simp; exact congrArg homMk (Edge.ext rfl)
  have hEqSq : ∀ {X Y X' Y' : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory}
      {hX : X = X'} {hY : Y = Y'}
      {u : X ⟶ Y} {v : X' ⟶ Y'},
      u ≫ eqToHom hY = eqToHom hX ≫ v →
      eqToHom hX.symm ≫ u = v ≫ eqToHom hY.symm := by
    rintro X Y _ _ rfl rfl u v h; simpa using h
  have hI (n : ℕ) : homMk ((S.iMap n).map (pointSliceMap F x)).edge = homMk (SF.iMap n).edge := by
    let _ := finite_fibJoinShape.{u} n
    let _ := finite_domShape.{u} n
    refine truncPointedMorphism_unique (SF.relTrunc n) (SF.domTrunc n) _ _
      (homMk ((S.iMap n).map (pointSliceMap F x)).edge) ?_
    have hC := congrArg P.map (truncPointedMorphism_comm (S.relTrunc n) (S.domTrunc n) (S.cones.rawI n)
      (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S.cones.basePoint_comp_rawI n))
    rw [P.map_comp, P.map_comp] at hC
    change P.map (homMk (S.relTrunc n).truncEdge) ≫ P.map (homMk (S.iMap n).edge) = _ at hC
    have hRaw := hEqSq (S.cones.map_raw_eq F hLim n).1
    have hT1 : homMk (SF.relTrunc n).truncEdge =
        eqToHom (congrArg HomotopyCategory.mk
          ((S.cones.fibJoin n).eval_map F (hLim _ (S.cones.fibJoin n).isLimit)
            (fibJoinBase n) (fibJoinBase_proj n)).symm) ≫
          P.map (homMk (S.relTrunc n).truncEdge) :=
      hKeyOfEq ((S.cones.fibJoin n).eval_map F (hLim _ (S.cones.fibJoin n).isLimit)
        (fibJoinBase n) (fibJoinBase_proj n)) _
    have hT2 : homMk (SF.domTrunc n).truncEdge =
        eqToHom (congrArg HomotopyCategory.mk
          ((S.cones.dom n).eval_map F (hLim _ (S.cones.dom n).isLimit)
            (domBase n) (domBase_proj n)).symm) ≫
          P.map (homMk (S.domTrunc n).truncEdge) :=
      hKeyOfEq ((S.cones.dom n).eval_map F (hLim _ (S.cones.dom n).isLimit)
        (domBase n) (domBase_proj n)) _
    rw [hT1, hT2, Category.assoc]
    change eqToHom _ ≫ P.map (homMk (S.relTrunc n).truncEdge) ≫ P.map (homMk (S.iMap n).edge) = _
    rw [hC, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P.map (homMk (S.domTrunc n).truncEdge)) hRaw
  have hJ (n : ℕ) : homMk ((S.jMap n).map (pointSliceMap F x)).edge = homMk (SF.jMap n).edge := by
    let _ := finite_domShape.{u} n
    let _ := finite_pullShape.{u} n
    refine truncPointedMorphism_unique (SF.domTrunc n) (SF.pullTrunc n) _ _
      (homMk ((S.jMap n).map (pointSliceMap F x)).edge) ?_
    have hC := congrArg P.map (truncPointedMorphism_comm (S.domTrunc n) (S.pullTrunc n) (S.cones.rawJ n)
      (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S.cones.basePoint_comp_rawJ n))
    rw [P.map_comp, P.map_comp] at hC
    change P.map (homMk (S.domTrunc n).truncEdge) ≫ P.map (homMk (S.jMap n).edge) = _ at hC
    have hRaw := hEqSq (S.cones.map_raw_eq F hLim n).2.1
    have hT1 : homMk (SF.domTrunc n).truncEdge =
        eqToHom (congrArg HomotopyCategory.mk
          ((S.cones.dom n).eval_map F (hLim _ (S.cones.dom n).isLimit)
            (domBase n) (domBase_proj n)).symm) ≫
          P.map (homMk (S.domTrunc n).truncEdge) :=
      hKeyOfEq ((S.cones.dom n).eval_map F (hLim _ (S.cones.dom n).isLimit)
        (domBase n) (domBase_proj n)) _
    have hT2 : homMk (SF.pullTrunc n).truncEdge =
        eqToHom (congrArg HomotopyCategory.mk
          ((S.cones.pull n).eval_map F (hLim _ (S.cones.pull n).isLimit)
            (pullBase n) (pullBase_proj n)).symm) ≫
          P.map (homMk (S.pullTrunc n).truncEdge) :=
      hKeyOfEq ((S.cones.pull n).eval_map F (hLim _ (S.cones.pull n).isLimit)
        (pullBase n) (pullBase_proj n)) _
    rw [hT1, hT2, Category.assoc]
    change eqToHom _ ≫ P.map (homMk (S.domTrunc n).truncEdge) ≫ P.map (homMk (S.jMap n).edge) = _
    rw [hC, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P.map (homMk (S.pullTrunc n).truncEdge)) hRaw
  have hD (n : ℕ) : homMk ((S.δMap n).map (pointSliceMap F x)).edge = homMk (SF.δMap n).edge := by
    let _ := finite_pullShape.{u} (n + 1)
    let _ := finite_fibJoinShape.{u} n
    refine truncPointedMorphism_unique (SF.pullTrunc (n + 1)) (SF.relTrunc n) _ _
      (homMk ((S.δMap n).map (pointSliceMap F x)).edge) ?_
    have hC := congrArg P.map (truncPointedMorphism_comm (S.pullTrunc (n + 1)) (S.relTrunc n) (S.cones.rawδ n)
      (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S.cones.basePoint_comp_rawδ n))
    rw [P.map_comp, P.map_comp] at hC
    change P.map (homMk (S.pullTrunc (n + 1)).truncEdge) ≫ P.map (homMk (S.δMap n).edge) = _ at hC
    have hRaw := hEqSq (S.cones.map_raw_eq F hLim n).2.2
    have hT1 : homMk (SF.pullTrunc (n + 1)).truncEdge =
        eqToHom (congrArg HomotopyCategory.mk
          ((S.cones.pull (n + 1)).eval_map F (hLim _ (S.cones.pull (n + 1)).isLimit)
            (pullBase (n + 1)) (pullBase_proj (n + 1))).symm) ≫
          P.map (homMk (S.pullTrunc (n + 1)).truncEdge) :=
      hKeyOfEq ((S.cones.pull (n + 1)).eval_map F (hLim _ (S.cones.pull (n + 1)).isLimit)
        (pullBase (n + 1)) (pullBase_proj (n + 1))) _
    have hT2 : homMk (SF.relTrunc n).truncEdge =
        eqToHom (congrArg HomotopyCategory.mk
          ((S.cones.fibJoin n).eval_map F (hLim _ (S.cones.fibJoin n).isLimit)
            (fibJoinBase n) (fibJoinBase_proj n)).symm) ≫
          P.map (homMk (S.relTrunc n).truncEdge) :=
      hKeyOfEq ((S.cones.fibJoin n).eval_map F (hLim _ (S.cones.fibJoin n).isLimit)
        (fibJoinBase n) (fibJoinBase_proj n)) _
    rw [hT1, hT2, Category.assoc]
    change eqToHom _ ≫ P.map (homMk (S.pullTrunc (n + 1)).truncEdge) ≫ P.map (homMk (S.δMap n).edge) = _
    rw [hC, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P.map (homMk (S.relTrunc n).truncEdge)) hRaw
  -- Note: `SF`'s vertices have the same `.obj` as `(S.*).map (pointSliceMap F x)` and basepoint
  -- shifted only by `pointSliceMap_id F x : (pointSliceMap F x)(id_x) = id_{Fx}`.
  have hPair : ∀ {A₁ B₁ C₁ : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id x))}
      (α₁ : PointedMorphism A₁ B₁) (β₁ : PointedMorphism B₁ C₁)
      (α₂ : PointedMorphism
        ({ obj := (A₁.map (pointSliceMap F x)).obj,
           point := (A₁.map (pointSliceMap F x)).point.ofEq (pointSliceMap_id F x) rfl } :
          PointedVertex _ (overcategoryVertex (Edge.id (F.app (op ⦋0⦌) x))))
        ({ obj := (B₁.map (pointSliceMap F x)).obj,
           point := (B₁.map (pointSliceMap F x)).point.ofEq (pointSliceMap_id F x) rfl } :
          PointedVertex _ (overcategoryVertex (Edge.id (F.app (op ⦋0⦌) x)))))
      (β₂ : PointedMorphism
        ({ obj := (B₁.map (pointSliceMap F x)).obj,
           point := (B₁.map (pointSliceMap F x)).point.ofEq (pointSliceMap_id F x) rfl } :
          PointedVertex _ (overcategoryVertex (Edge.id (F.app (op ⦋0⦌) x))))
        ({ obj := (C₁.map (pointSliceMap F x)).obj,
           point := (C₁.map (pointSliceMap F x)).point.ofEq (pointSliceMap_id F x) rfl } :
          PointedVertex _ (overcategoryVertex (Edge.id (F.app (op ⦋0⦌) x))))),
      homMk (α₁.map (pointSliceMap F x)).edge = homMk α₂.edge →
      homMk (β₁.map (pointSliceMap F x)).edge = homMk β₂.edge →
      (IsExactPointedPair α₂ β₂ ↔
        IsExactPointedPair (α₁.map (pointSliceMap F x)) (β₁.map (pointSliceMap F x))) := by
    intro A₁ B₁ C₁ α₁ β₁ α₂ β₂ hα hβ
    have key : ∀ {t₁ t₂ : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) :
        (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌} (ht : t₁ = t₂)
        (U V W : PointedVertex _ t₁) (u : PointedMorphism U V) (v : PointedMorphism V W)
        (u' : PointedMorphism
          ({ obj := U.obj, point := U.point.ofEq ht rfl } : PointedVertex _ t₂)
          ({ obj := V.obj, point := V.point.ofEq ht rfl } : PointedVertex _ t₂))
        (v' : PointedMorphism
          ({ obj := V.obj, point := V.point.ofEq ht rfl } : PointedVertex _ t₂)
          ({ obj := W.obj, point := W.point.ofEq ht rfl } : PointedVertex _ t₂)),
        homMk u.edge = homMk u'.edge → homMk v.edge = homMk v'.edge →
        (IsExactPointedPair u' v' ↔ IsExactPointedPair u v) := by
      rintro t₁ _ rfl U V W u v u' v' hu hv
      refine ⟨fun h ↦ isExactPointedPair_of_pointedIso h (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simpa using hu.symm) (by simpa using hv.symm) (by simp; rfl),
        fun h ↦ isExactPointedPair_of_pointedIso h (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simpa using hu) (by simpa using hv) (by simp; rfl)⟩
    exact key (pointSliceMap_id F x) _ _ _ _ _ _ _ hα hβ
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun n ↦ (hPair (S.iMap n) (S.jMap n) (SF.iMap n) (SF.jMap n) (hI n) (hJ n)).1 (h1 n),
      fun n ↦ (hPair (S.δMap n) (S.iMap n) (SF.δMap n) (SF.iMap n) (hD n) (hI n)).1 (h2 n),
      fun n ↦ (hPair (S.jMap (n + 1)) (S.δMap n) (SF.jMap (n + 1)) (SF.δMap n) (hJ (n + 1)) (hD n)).1 (h3 n)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun n ↦ (hPair (S.iMap n) (S.jMap n) (SF.iMap n) (SF.jMap n) (hI n) (hJ n)).2 (h1 n),
      fun n ↦ (hPair (S.δMap n) (S.iMap n) (SF.δMap n) (SF.iMap n) (hD n) (hI n)).2 (h2 n),
      fun n ↦ (hPair (S.jMap (n + 1)) (S.δMap n) (SF.jMap (n + 1)) (SF.δMap n) (hJ (n + 1)) (hD n)).2 (h3 n)⟩

/-- Existence of `RelativeHomotopySeq f` in any ∞-topos `X`. -/
theorem nonempty_of_isInfinityTopos {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌} (f : Edge x y) :
    Nonempty (RelativeHomotopySeq f) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨B⟩ := ArrowConeBundle.nonempty_of_finiteLimits
    (fun K _ p ↦ hX.connectivityAmbient.exists_isLimitDiagram K p) f
  have mkT : ∀ {s : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (σ : Edge (overcategoryVertex (Edge.id x)) s), Nonempty (PointedZeroTruncData σ) := fun σ ↦ by
    obtain ⟨t, τ, hτ, -⟩ := hX.exists_isLocalizationMorphism_overcategory (n := 0) (by simp) _
    obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom (homMk σ ≫ homMk τ)
    exact ⟨⟨⟨t, b⟩, τ, hτ, hb.symm⟩⟩
  exact ⟨⟨B, fun n ↦ (mkT _).some, fun n ↦ (mkT _).some, fun n ↦ (mkT _).some⟩⟩

/-! ### Identifications of the three terms (`π_n(x)`, `π_n(f)`, `f^* π_n(y)`) -/

set_option maxHeartbeats 600000 in
/-- **Identification 1 (`domObj n` = `π_n(x)`):** for any `S : RelativeHomotopySeq f`,
`S.domObj n` satisfies `IsSphereHomotopyGroup n (boundaryLastVertex n) (S.domObj n).point`. -/
theorem isSphereHomotopyGroup_dom (n : ℕ) :
    IsSphereHomotopyGroup n (boundaryLastVertex n) (S.domObj n).point := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram f (arrowShapeProj (𝟙 (Equator.{u} n))))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : Equator.{u} n ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let Q := S.cones.dom n
  let z₀ : Equator.{u} n ⟶ domShape.{u} n := arrowShapeZero (𝟙 (Equator n))
  have hz₀ : z₀ ≫ edgeDiagram f (arrowShapeProj (𝟙 (Equator n))) = SSet.const x := by
    rw [edgeDiagram, ← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge]
  let q₀ : simplicialJoin (Δ[0] : SSet.{u}) (Equator n) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ z₀) ≫ Q.cone
  have hq₀ : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator n) ≫ q₀ = SSet.const x := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, Q.base_eq, hz₀]
  let R := simplicialOvercategoryRestrict z₀ hz₀
  have hCat : categoricalEquivalences R :=
    categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations_restrict_domZero f (Equator n))
  have hLim₀ : IsLimitDiagram q₀ := by
    have hFin : IsFinal (simplicialOvercategory (edgeDiagram f (arrowShapeProj (𝟙 (Equator.{u} n)))))
        (coneSliceVertex Q.cone Q.base_eq) := isFinal_coneSliceVertex Q.isLimit Q.base_eq
    have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences R hCat
    have hFin' := (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq _).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin))
    have hApp : R.app (op ⦋0⦌) (coneSliceVertex Q.cone Q.base_eq) = coneSliceVertex q₀ hq₀ := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        Equiv.apply_symm_apply]
    rw [hApp] at hFin'
    have key : ∀ {p : Equator.{u} n ⟶ C} (hp : simplicialJoinInr _ _ ≫ q₀ = p),
        IsFinal (simplicialOvercategory p) (coneSliceVertex q₀ hp) → IsLimitDiagram q₀ := by
      intro p hp hf; subst hp; exact hf
    exact key hq₀ hFin'
  obtain ⟨κ, hκ⟩ := hLim₀.exists_isConstantConeMorphism hq₀
  -- Compare `cotensorEvaluation q₀ hκ.inr_comp_target (boundaryLastVertex n)` with `Q.eval (domBase n) _`.
  have hEvalEq : cotensorEvaluation q₀ hκ.inr_comp_target (boundaryLastVertex n) =
      S.cones.domVertex n := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [cotensorEvaluation, coneSliceVertex, Equiv.apply_symm_apply]
    change _ = (simplicialOvercategoryVertexEquiv _ (edgeConeEval f Q.cone Q.base_eq (domBase n) _)).val
    rw [edgeConeEval, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only [q₀]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
  -- Compare `hκ.constantPoint (boundaryLastVertex n)` with `Q.basePointEdge (domBase n) _`.
  have hBPEq : homMk (hκ.constantPoint (boundaryLastVertex n)) ≫
      eqToHom (congrArg HomotopyCategory.mk hEvalEq) =
      homMk ((S.cones.dom n).basePointEdge (domBase n) (domBase_proj n)) := by
    rw [EdgeLimitCone.homMk_basePointEdge]
    let tQ := (isTerminal_coneSliceVertex Q.base_eq Q.isLimit).some
    let tQ₀ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hLim₀ hκ.inr_comp_target)).isTerminal_homotopyCategory.some
    let E₀ := constantSliceRestrict x (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n)
    let E := simplicialOvercategoryRestrict (SSet.const (domBase n) : (Δ[0] : SSet.{u}) ⟶ domShape n)
      (const_edgeDiagram_eq f (domBase n) (domBase_proj n))
    have hRE : R ≫ E₀ = E := by
      refine (simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
      exact simplicialOvercategoryRestrict_congr (SSet.const_comp (boundaryLastVertex n) z₀) _ _
    have hConstR : R.app (op ⦋0⦌) (coneSliceVertex (constEdgeCone f _) (inr_constEdgeCone f _)) =
        coneSliceVertex (SSet.const x) (SSet.comp_const _ x) := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        Equiv.apply_symm_apply, precomp_constEdgeCone f z₀ (arrowShapeZero_proj _)]
      change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ collapseConeMap ≫
            SSet.yonedaEquiv.symm f.edge = SSet.const x
      have hConst0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Equator.{u} n ⟶ Δ[1]) =
          stdSimplex.isTerminalObj₀.from (Equator n) ≫
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := (SSet.comp_const _ _).symm
      have hMap0 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Equator.{u} n ⟶ Δ[1])) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            stdSimplex.isTerminalObj₀.from (Equator n)) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
        rw [← Functor.map_comp, prod_comp, Category.id_comp, ← hConst0]
      rw [hMap0, Category.assoc,
        ← Category.assoc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))),
        leg_zero_collapseConeMap, Category.assoc, const_zero_comp_edge, SSet.comp_const,
        SSet.comp_const]
    have hFrom : (mapHomotopyCategory R).map
          (tQ.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f _) (inr_constEdgeCone f _)))) ≫
        eqToHom (congrArg HomotopyCategory.mk (show R.app (op ⦋0⦌) (coneSliceVertex Q.cone Q.base_eq) =
          coneSliceVertex q₀ hκ.inr_comp_target from by
            apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
            rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
              simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
            have hL : (simplicialOvercategoryVertexEquiv _ (coneSliceVertex Q.cone Q.base_eq)).val = Q.cone := by
              rw [coneSliceVertex, Equiv.apply_symm_apply]
            have hR : (simplicialOvercategoryVertexEquiv _ (coneSliceVertex q₀ hκ.inr_comp_target)).val = q₀ := by
              rw [coneSliceVertex, Equiv.apply_symm_apply]
            rw [hL, hR])) =
        eqToHom (congrArg HomotopyCategory.mk hConstR) ≫ homMk hκ.coneEdge :=
      tQ₀.hom_ext _ _
    have hE₀_obj : E₀.app (op ⦋0⦌) (coneSliceVertex (SSet.const x) (SSet.comp_const _ x)) =
        overcategoryVertex (Edge.id x) := by
      rw [← coneSliceVertex_const x]
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
      dsimp only [E₀, constantSliceRestrict]
      rw [simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
      have h1 : (simplicialOvercategoryVertexEquiv (SSet.const x : Equator n ⟶ C)
          (coneSliceVertex (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) (Equator n) ⟶ C)
            (SSet.comp_const _ x))).val = SSet.const x := by
        rw [coneSliceVertex, Equiv.apply_symm_apply]
      have h2 : (simplicialOvercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
          (coneSliceVertex (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C)
            (SSet.comp_const _ x))).val = SSet.const x := by
        rw [coneSliceVertex, Equiv.apply_symm_apply]
      rw [h1, h2, SSet.comp_const]
    have hE₀_obj1 : cotensorEvaluation q₀ hκ.inr_comp_target (boundaryLastVertex n) =
        E₀.app (op ⦋0⦌) (coneSliceVertex q₀ hκ.inr_comp_target) := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      symm
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
      dsimp only [E₀, constantSliceRestrict]
      rw [simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
      have h1 : (simplicialOvercategoryVertexEquiv _ (cotensorEvaluation q₀ hκ.inr_comp_target (boundaryLastVertex n))).val =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (boundaryLastVertex n)) ≫ q₀ := by
        rw [cotensorEvaluation, coneSliceVertex, Equiv.apply_symm_apply]
      have h2 : (simplicialOvercategoryVertexEquiv _ (coneSliceVertex q₀ hκ.inr_comp_target)).val = q₀ := by
        rw [coneSliceVertex, Equiv.apply_symm_apply]
      rw [h1, h2]
    have hE₀ : (mapHomotopyCategory E₀).map (homMk hκ.coneEdge) =
        eqToHom (congrArg HomotopyCategory.mk hE₀_obj) ≫
        homMk (hκ.constantPoint (boundaryLastVertex n)) ≫
        eqToHom (congrArg HomotopyCategory.mk hE₀_obj1) := by
      have hEdge := hκ.map_coneEdge_edge (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n)
      have key : ∀ {a b c d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
          (hab : a = b) (hcd : c = d) (e₁ : Edge a d) (e₂ : Edge b c), e₁.edge = e₂.edge →
          homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hab) ≫ homMk e₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hcd) := by
        rintro a _ c _ rfl rfl e₁ e₂ he
        simp [Edge.ext he]
      exact key hE₀_obj hE₀_obj1 (hκ.coneEdge.map E₀) (hκ.constantPoint (boundaryLastVertex n)) hEdge
    have hRQ : R.app (op ⦋0⦌) (coneSliceVertex Q.cone Q.base_eq) =
        coneSliceVertex q₀ hκ.inr_comp_target := by
      apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
      have hL : (simplicialOvercategoryVertexEquiv _ (coneSliceVertex Q.cone Q.base_eq)).val = Q.cone := by
        rw [coneSliceVertex, Equiv.apply_symm_apply]
      have hR : (simplicialOvercategoryVertexEquiv _ (coneSliceVertex q₀ hκ.inr_comp_target)).val = q₀ := by
        rw [coneSliceVertex, Equiv.apply_symm_apply]
      rw [hL, hR]
    dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint]
    have key : ∀ {A B D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
        (F : A ⟶ B) (G : B ⟶ D) (H : A ⟶ D) (hFG : F ≫ G = H)
        {a0 a1 : A _⦋0⦌} {b0 b1 : B _⦋0⦌} {d0 d1 : D _⦋0⦌}
        (hb0 : F.app (op ⦋0⦌) a0 = b0) (hb1 : F.app (op ⦋0⦌) a1 = b1)
        (hd0 : G.app (op ⦋0⦌) b0 = d0) (hd1 : d1 = G.app (op ⦋0⦌) b1)
        (he0 : H.app (op ⦋0⦌) a0 = d0) (he1 : d1 = H.app (op ⦋0⦌) a1)
        (u : HomotopyCategory.mk a0 ⟶ HomotopyCategory.mk a1)
        (v : HomotopyCategory.mk b0 ⟶ HomotopyCategory.mk b1)
        (w : HomotopyCategory.mk d0 ⟶ HomotopyCategory.mk d1),
        (mapHomotopyCategory F).map u ≫ eqToHom (congrArg HomotopyCategory.mk hb1) =
          eqToHom (congrArg HomotopyCategory.mk hb0) ≫ v →
        (mapHomotopyCategory G).map v =
          eqToHom (congrArg HomotopyCategory.mk hd0) ≫ w ≫
            eqToHom (congrArg HomotopyCategory.mk hd1) →
        w ≫ eqToHom (congrArg HomotopyCategory.mk he1) =
          eqToHom (congrArg HomotopyCategory.mk he0.symm) ≫ (mapHomotopyCategory H).map u := by
      intro A B D _ _ _ F G H hFG a0 a1 b0 b1 d0 d1 hb0 hb1 hd0 hd1 he0 he1 u v w h1 h2
      subst hFG; subst hb0; subst hb1; subst hd0; subst hd1
      have hM := congrArg (mapHomotopyCategory G).map h1
      have hComp : (mapHomotopyCategory G).map ((mapHomotopyCategory F).map u) =
          (mapHomotopyCategory (F ≫ G)).map u := by
        have := Functor.congr_hom (mapHomotopyCategory_comp_eq F G).symm u
        simpa using this
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp, h2] at hM ⊢
      rw [← hComp, hM]
    exact key R E₀ E hRE hConstR hRQ hE₀_obj hE₀_obj1
      (edgeConeEval_constEdgeCone f (domBase n) (domBase_proj n)) hEvalEq
      (tQ.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f (arrowShapeProj (𝟙 (Equator.{u} n))))
        (inr_constEdgeCone f (arrowShapeProj (𝟙 (Equator.{u} n)))))))
      (homMk hκ.coneEdge) (homMk (hκ.constantPoint (boundaryLastVertex n))) hFrom hE₀
  refine ⟨q₀, κ, hκ, hLim₀, ?_⟩
  exact (S.domTrunc n).isPointedZeroTruncation.of_iso
    (eqToIso (congrArg HomotopyCategory.mk hEvalEq.symm))
    (by
      rw [eqToIso.hom, ← hBPEq, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    (Iso.refl _) (Category.comp_id _)

private theorem hom_ext_stdSimplex {A : SSet.{u}} {k : ℕ} {g₁ g₂ : A ⟶ (Δ[k] : SSet.{u})}
    (h : ∀ v : A _⦋0⦌, g₁.app (op ⦋0⦌) v = g₂.app (op ⦋0⦌) v) : g₁ = g₂ := by
  ext ⟨m⟩ a
  apply stdSimplex.ext
  intro i
  have h1 := ConcreteCategory.congr_hom (g₁.naturality (SimplexCategory.const ⦋0⦌ m i).op) a
  have h2 := ConcreteCategory.congr_hom (g₂.naturality (SimplexCategory.const ⦋0⦌ m i).op) a
  have hv := h (A.map (SimplexCategory.const ⦋0⦌ m i).op a)
  have hEq : (Δ[k] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m i).op (g₁.app (op m) a) =
      (Δ[k] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m i).op (g₂.app (op m) a) :=
    h1.symm.trans (hv.trans h2)
  exact congrArg stdSimplex.obj₀Equiv hEq

set_option maxHeartbeats 1200000 in
private theorem collapseCone_fibJoinProj_eq_assoc (n : ℕ) :
    (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Equator n) Δ[0]).inv ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) (Equator n)) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 0 0).hom =
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ fibJoinProj.{u} n) ≫ collapseConeMap := by
  let fromE : Equator.{u} n ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from (Equator n)
  have hLHS : (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Equator n) Δ[0]).inv ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) (Equator n)) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 0 0).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (fromE ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 0 0).hom := by
    have hNat : (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Equator n) Δ[0]).inv ≫
        simplicialJoinBifunctor.map
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ fromE) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (fromE ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv := by
      have hN := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality
        (𝟙 (Δ[0] : SSet.{u})) fromE (𝟙 (Δ[0] : SSet.{u}))
      rw [Iso.inv_comp_eq, ← Category.assoc]
      exact (Iso.eq_comp_inv _).2 hN
    have hFrom : stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) (Equator n)) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ fromE) ≫
          stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hProd : simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) (Equator n)) ×ₘ
            𝟙 (Δ[0] : SSet.{u})) =
        simplicialJoinBifunctor.map
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ fromE) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ
            𝟙 (Δ[0] : SSet.{u})) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, ← hFrom]
    rw [hProd, ← Category.assoc (simplicialJoinAssociator _ _ _).inv,
      ← Category.assoc (simplicialJoinAssociator _ _ _).inv, hNat]
    simp only [Category.assoc]
  have hRHS : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ fibJoinProj.{u} n) ≫
      collapseConeMap =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (fromE ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
      collapseConeMap := by
    have hProd : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ fibJoinProj.{u} n) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (fromE ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp]; rfl
    rw [hProd, Category.assoc]
  rw [hLHS, hRHS]
  congr 1
  -- Compare both maps `Δ[0] ★ (Δ[0] ★ Δ[0]) ⟶ Δ[1]` after precomposing with `e.inv : Δ[0+1+1] ≅ Δ[0] ★ (Δ[0] ★ Δ[0])`.
  let e1 : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≅
      simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) :=
    simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0))
  let e : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≅
      (Δ[0 + 1 + 1] : SSet.{u}) := e1 ≪≫ simplicialJoinStdIso 0 1
  apply (cancel_epi e.inv).1
  apply hom_ext_stdSimplex
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  suffices hV : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫ e.inv ≫
      ((simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
        simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ
            𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 0 0).hom) =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫ e.inv ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
        collapseConeMap) by
    simpa [const_app_zero] using
      ConcreteCategory.congr_hom (NatTrans.congr_app hV (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have hE1Hom : e1.hom = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) := rfl
  have hE1Inv : e1.inv = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) := rfl
  have hRHS_simp : e.inv ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
        collapseConeMap) = stdSimplex.σ (0 : Fin 2) := by
    dsimp only [e, collapseConeMap]
    rw [Iso.trans_inv, hE1Inv, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [hRHS_simp]
  have hInlAssoc : ∀ (X Y Z : SSet.{u}),
      simplicialJoinInl (simplicialJoin X Y) Z ≫ (simplicialJoinAssociator X Y Z).hom =
        simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
    fun X Y Z ↦ LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z
  have hInrAssoc : ∀ (X Y Z : SSet.{u}),
      simplicialJoinInr X (simplicialJoin Y Z) ≫ (simplicialJoinAssociator X Y Z).inv =
        simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) :=
    fun X Y Z ↦ inr_joinAssoc_inv X Y Z
  fin_cases i
  · change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫ _ = _
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫
        e.inv = simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
      rw [Iso.comp_inv_eq]
      dsimp only [e]
      rw [Iso.trans_hom, hE1Hom, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
        simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, h0]
    have hA0 : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] := by
      rw [Iso.comp_inv_eq, Category.assoc, hInlAssoc, simplicialJoinInl_naturality, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, hA0, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0]),
      simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInl _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[0] : SSet.{u})),
      Category.id_comp]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  · change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫ _ = _
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫
        e.inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
      rw [Iso.comp_inv_eq]
      dsimp only [e]
      rw [Iso.trans_hom, hE1Hom, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, ← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inl,
        Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      hInrAssoc, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0]),
      simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInr _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[0] : SSet.{u})),
      Category.id_comp]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  · change (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫ _ = _
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 1 + 1]) ≫
        e.inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
      rw [Iso.comp_inv_eq]
      have hStep1 :
          (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
              simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])) ≫
            e.hom =
          (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom) ≫
            simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom := by
        change (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
            simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
            (simplicialJoinStdIso 0 1).hom = _
        rw [Category.assoc,
          ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])),
          simplicialJoinInr_naturality, Category.assoc, ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])]
      rw [hStep1, simplicialJoinStdIso_inr, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, h2, Category.assoc,
      ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])),
      hInrAssoc, ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]),
      simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc (simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0]),
      simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl

private theorem isFinal_iff_isLimitDiagram_empty {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsLimitDiagram (SSet.const (X := simplicialLeftCone (⊥_ SSet.{u})) x) := by
  let O := SSet.opFunctor.{u}
  let : PreservesColimits O := SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  have hE : Limits.IsInitial (O.obj (⊥_ SSet.{u})) :=
    Limits.IsInitial.isInitialObj O _ initialIsInitial
  rw [HigherToposTheory.isFinal_iff_isInitial_op, isLimitDiagram_iff_isColimitDiagram_opposite,
    isColimitDiagram_iff_isInitial_of_isInitial hE]
  have hC : oppositeLimitConeDiagram (SSet.const (X := simplicialLeftCone (⊥_ SSet.{u})) x) =
      SSet.const (opObjEquiv.symm x) := by
    unfold oppositeLimitConeDiagram
    have he : O.map (SSet.const (X := simplicialLeftCone (⊥_ SSet.{u})) x) =
        SSet.const (opObjEquiv.symm x) := rfl
    rw [he, SSet.comp_const]
  rw [hC, SSet.comp_const, SSet.yonedaEquiv_const]

set_option maxHeartbeats 1200000 in
/-- **Identification 2 (`relObj n` = `π_n(f)`):** for any `S : RelativeHomotopySeq f`,
`S.relObj n` satisfies `IsRelativeSphereHomotopyGroup f n (boundaryLastVertex n) (S.relObj n).point`. -/
theorem isRelativeSphereHomotopyGroup_rel (n : ℕ) :
    IsRelativeSphereHomotopyGroup f n (boundaryLastVertex n) (S.relObj n).point := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let Q := S.cones.fibJoin n
  let πy := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hDiag : overcategoryJoinDiagram (SSet.const y)
      (SSet.const (overcategoryVertex f) : Equator.{u} n ⟶ _) =
      edgeDiagram f (fibJoinProj n) := by
    have hC : (SSet.const (overcategoryVertex f) : Equator.{u} n ⟶ _) =
        stdSimplex.isTerminalObj₀.from (Equator n) ≫ SSet.yonedaEquiv.symm (overcategoryVertex f) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hC, overcategoryJoinDiagram_comp]
    have hV : overcategoryJoinDiagram (SSet.const y) (SSet.yonedaEquiv.symm (overcategoryVertex f)) =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge := by
      rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val,
        simplicialOvercategoryVertexEquiv_overcategoryVertex]
    rw [hV, ← Category.assoc]
    rfl
  obtain ⟨qS, hqS, hAmb, hLimS⟩ := exists_limitDiagram_overcategory (SSet.const y)
    (SSet.const (overcategoryVertex f) : Equator.{u} n ⟶ _)
    (r := Q.cone) (Q.base_eq.trans hDiag.symm) Q.isLimit
  obtain ⟨κS, hκS⟩ := hLimS.exists_isConstantConeMorphism hqS
  have hκX : IsConstantConeMorphism x (qS ≫ πy) (κS ≫ πy) := by
    have h := hκS.comp πy
    rwa [simplicialOvercategoryProjection_overcategoryVertex f] at h
  have hComp : qS ≫ πy =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (Equator n) Δ[0]) ≫
        Q.cone := by
    rw [← simplicialJoinInl_overcategoryJoinDiagram, ← hAmb, overcategoryAmbientCone,
      ← Category.assoc]
    congr 1
    rw [Iso.eq_comp_inv]
    exact LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator (Δ[0] : SSet.{u})
      (Equator n) (Δ[0] : SSet.{u})
  have hEvalEq : cotensorEvaluation (qS ≫ πy) hκX.inr_comp_target (boundaryLastVertex n) =
      S.cones.fibJoinVertex n := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [cotensorEvaluation, coneSliceVertex, Equiv.apply_symm_apply]
    change _ = (simplicialOvercategoryVertexEquiv _ (edgeConeEval f Q.cone Q.base_eq (fibJoinBase n) _)).val
    rw [edgeConeEval, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only
    rw [hComp, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
  -- Compare `hκX.constantPoint (boundaryLastVertex n)` with `Q.basePointEdge`.
  have hBPEq : homMk (hκX.constantPoint (boundaryLastVertex n)) ≫
      eqToHom (congrArg HomotopyCategory.mk hEvalEq) =
      homMk ((S.cones.fibJoin n).basePointEdge (fibJoinBase n) (fibJoinBase_proj n)) := by
    rw [EdgeLimitCone.homMk_basePointEdge]
    let eIt := iteratedOvercategoryJoinIso (SSet.const y)
      (SSet.const (overcategoryVertex f) : Equator.{u} n ⟶ _)
    let eEq : simplicialOvercategory (overcategoryJoinDiagram (SSet.const y)
        (SSet.const (overcategoryVertex f) : Equator.{u} n ⟶ _)) ≅
        simplicialOvercategory (edgeDiagram f (fibJoinProj n)) :=
      eqToIso (congrArg simplicialOvercategory hDiag)
    let Φ := eIt.hom ≫ eEq.hom
    let : (simplicialOvercategory (SSet.const (overcategoryVertex f) : Equator.{u} n ⟶ _)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f (fibJoinProj n))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let E := simplicialOvercategoryRestrict (SSet.const (fibJoinBase n) :
        (Δ[0] : SSet.{u}) ⟶ fibJoinShape n) (const_edgeDiagram_eq f (fibJoinBase n) (fibJoinBase_proj n))
    let E_slice : simplicialOvercategory (SSet.const (overcategoryVertex f) : Equator.{u} n ⟶ _) ⟶
        simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
      constantSliceRestrict (overcategoryVertex f)
          (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n) ≫
        simplicialOvercategoryChange (SSet.const (overcategoryVertex f)) (𝟙 Δ[0]) πy (by
          rw [Category.id_comp, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex])
    have hEqVal : ∀ {T : SSet.{u}} {p₁ p₂ : fibJoinShape.{u} n ⟶ C} (hp : p₁ = p₂)
        (w : T ⟶ simplicialOvercategory p₁),
        (simplicialOvercategoryHomEquiv p₂ T (w ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
          (simplicialOvercategoryHomEquiv p₁ T w).val := by
      rintro T p₁ _ rfl w; simp
    have hComm : Φ ≫ E = E_slice := by
      apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      have hProbe (T : SSet.{u}) (g : T ⟶ simplicialOvercategory (SSet.const (overcategoryVertex f) :
          Equator.{u} n ⟶ _)) :
          (simplicialOvercategoryHomEquiv _ T (g ≫ Φ ≫ E)).val =
          (simplicialOvercategoryHomEquiv _ T (g ≫ E_slice)).val := by
        have hLHS : (simplicialOvercategoryHomEquiv _ T (g ≫ Φ ≫ E)).val =
            simplicialJoinBifunctor.map (𝟙 T ×ₘ SSet.const (fibJoinBase n)) ≫
              (simplicialJoinAssociator T (Equator n) Δ[0]).inv ≫
              overcategoryJoinDiagram (SSet.const y) (overcategoryJoinDiagram _ g) := by
          rw [← Category.assoc, simplicialOvercategoryHomEquiv_restrict]
          dsimp only [Φ]
          rw [← Category.assoc g eIt.hom eEq.hom, hEqVal hDiag]
          exact congrArg _ (overcategoryJoinDiagram_iteratedOvercategoryJoinIso _ _ g)
        have hRHS : (simplicialOvercategoryHomEquiv _ T (g ≫ E_slice)).val =
            simplicialJoinBifunctor.map (𝟙 T ×ₘ SSet.const (boundaryLastVertex n)) ≫
              overcategoryJoinDiagram _ g ≫ πy := by
          dsimp only [E_slice, constantSliceRestrict]
          rw [← Category.assoc, simplicialOvercategoryHomEquiv_change, ← prod_id,
            CategoryTheory.Functor.map_id, Category.id_comp, simplicialOvercategoryHomEquiv_restrict,
            Category.assoc]
          rfl
        rw [hLHS, hRHS, ← simplicialJoinInl_overcategoryJoinDiagram, ← Category.assoc,
          ← Category.assoc]
        congr 1
        rw [Iso.comp_inv_eq, Category.assoc]
        have hInlA : simplicialJoinInl (simplicialJoin T (Equator n)) (Δ[0] : SSet.{u}) ≫
            (simplicialJoinAssociator T (Equator n) (Δ[0] : SSet.{u})).hom =
            simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInl (Equator n) (Δ[0] : SSet.{u})) :=
          LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator T (Equator n) (Δ[0] : SSet.{u})
        refine Eq.trans ?_ (congrArg (simplicialJoinBifunctor.map (𝟙 T ×ₘ SSet.const (boundaryLastVertex n)) ≫ ·) hInlA.symm)
        rw [← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
      exact hProbe _ (𝟙 _)
    have hΦ_qS : Φ.app (op ⦋0⦌) (coneSliceVertex qS hκS.inr_comp_target) =
        coneSliceVertex Q.cone Q.base_eq := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
      have hR : (simplicialOvercategoryVertexEquiv _ (coneSliceVertex Q.cone Q.base_eq)).val = Q.cone := by
        rw [coneSliceVertex, Equiv.apply_symm_apply]
      rw [hR]
      dsimp only [Φ]
      rw [← Category.assoc, hEqVal hDiag]
      refine (overcategoryJoinDiagram_iteratedOvercategoryJoinIso _ _ _).trans ?_
      have hc : overcategoryJoinDiagram _ (SSet.yonedaEquiv.symm (coneSliceVertex qS hκS.inr_comp_target)) =
          qS := by
        rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val, coneSliceVertex,
          Equiv.apply_symm_apply]
      rw [hc]
      exact hAmb
    have hΦ_const : Φ.app (op ⦋0⦌) (coneSliceVertex (SSet.const (overcategoryVertex f))
        (SSet.comp_const _ _)) = coneSliceVertex (constEdgeCone f (fibJoinProj n))
          (inr_constEdgeCone f (fibJoinProj n)) := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
      have hR : (simplicialOvercategoryVertexEquiv _
          (coneSliceVertex (constEdgeCone f (fibJoinProj n))
            (inr_constEdgeCone f (fibJoinProj n)))).val = constEdgeCone f (fibJoinProj n) := by
        rw [coneSliceVertex, Equiv.apply_symm_apply]
      rw [hR]
      dsimp only [Φ]
      rw [← Category.assoc, hEqVal hDiag]
      refine (overcategoryJoinDiagram_iteratedOvercategoryJoinIso _ _ _).trans ?_
      have hc : overcategoryJoinDiagram (SSet.const (overcategoryVertex f) : Equator n ⟶ _)
          (SSet.yonedaEquiv.symm (coneSliceVertex (SSet.const (overcategoryVertex f)) (SSet.comp_const _ _))) =
          SSet.const (overcategoryVertex f) := by
        rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val, coneSliceVertex,
          Equiv.apply_symm_apply]
      rw [hc]
      have hConstF : (SSet.const (overcategoryVertex f) :
          simplicialJoin (Δ[0] : SSet.{u}) (Equator n) ⟶ _) =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (overcategoryVertex f) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hConstF, overcategoryJoinDiagram_comp]
      have hV : overcategoryJoinDiagram (SSet.const y) (SSet.yonedaEquiv.symm (overcategoryVertex f)) =
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge := by
        rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val,
          simplicialOvercategoryVertexEquiv_overcategoryVertex]
      rw [hV, ← Category.assoc, ← Category.assoc, constEdgeCone, ← Category.assoc]
      exact congrArg (· ≫ SSet.yonedaEquiv.symm f.edge) (collapseCone_fibJoinProj_eq_assoc n)
    let tQ := (isTerminal_coneSliceVertex Q.base_eq Q.isLimit).some
    have hFrom : (mapHomotopyCategory Φ).map (homMk hκS.coneEdge) ≫
        eqToHom (congrArg HomotopyCategory.mk hΦ_qS) =
        eqToHom (congrArg HomotopyCategory.mk hΦ_const) ≫
        tQ.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f (fibJoinProj n))
          (inr_constEdgeCone f (fibJoinProj n)))) :=
      tQ.hom_ext _ _
    have hE_slice_obj0 : E_slice.app (op ⦋0⦌) (coneSliceVertex (SSet.const (overcategoryVertex f))
        (SSet.comp_const _ _)) = overcategoryVertex (Edge.id x) := by
      rw [← hComm]
      change E.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) _) = _
      rw [hΦ_const]
      exact edgeConeEval_constEdgeCone f (fibJoinBase n) (fibJoinBase_proj n)
    have hE_slice_obj1 : cotensorEvaluation (qS ≫ πy) hκX.inr_comp_target (boundaryLastVertex n) =
        E_slice.app (op ⦋0⦌) (coneSliceVertex qS hκS.inr_comp_target) := by
      rw [hEvalEq, ← hComm]
      change _ = E.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) _)
      rw [hΦ_qS]
      rfl
    have hE_slice : (mapHomotopyCategory E_slice).map (homMk hκS.coneEdge) =
        eqToHom (congrArg HomotopyCategory.mk hE_slice_obj0) ≫
        homMk (hκX.constantPoint (boundaryLastVertex n)) ≫
        eqToHom (congrArg HomotopyCategory.mk hE_slice_obj1) := by
      have hEdge : (hκS.coneEdge.map E_slice).edge =
          (hκX.constantPoint (boundaryLastVertex n)).edge := by
        let ch := simplicialOvercategoryChange (SSet.const (overcategoryVertex f))
          (𝟙 (Δ[0] : SSet.{u})) πy (by
            rw [Category.id_comp, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex])
        have h1 : (hκS.coneEdge.map E_slice).edge =
            ((hκS.coneEdge.map (constantSliceRestrict (overcategoryVertex f)
              (SSet.const (boundaryLastVertex n)))).map ch).edge := rfl
        have h2 : (hκS.coneEdge.map (constantSliceRestrict (overcategoryVertex f)
            (SSet.const (boundaryLastVertex n)))).edge =
            (hκS.constantPoint (boundaryLastVertex n)).edge :=
          hκS.map_coneEdge_edge (SSet.const (boundaryLastVertex n))
        have h3 : ((hκS.coneEdge.map (constantSliceRestrict (overcategoryVertex f)
            (SSet.const (boundaryLastVertex n)))).map ch).edge =
            ((hκS.constantPoint (boundaryLastVertex n)).map ch).edge :=
          congrArg (ch.app (op ⦋1⦌)) h2
        have h4 : ((hκS.constantPoint (boundaryLastVertex n)).map ch).edge =
            (hκX.constantPoint (boundaryLastVertex n)).edge := by
          apply SSet.yonedaEquiv.symm.injective
          apply (simplicialOvercategoryHomEquiv _ _).injective
          apply Subtype.ext
          refine Eq.trans ?_ ((hκX.precomp (SSet.const (boundaryLastVertex n))).homEquiv_coneEdge).symm
          have e : SSet.yonedaEquiv.symm ((hκS.constantPoint (boundaryLastVertex n)).map ch).edge =
              SSet.yonedaEquiv.symm (hκS.precomp (SSet.const (boundaryLastVertex n))).coneEdge.edge ≫ ch :=
            (SSet.yonedaEquiv_symm_comp _ _).symm
          rw [e, simplicialOvercategoryHomEquiv_change,
            (hκS.precomp (SSet.const (boundaryLastVertex n))).homEquiv_coneEdge,
            ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
        exact (h1.trans h3).trans h4
      have key : ∀ {a b c d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
          (hab : a = b) (hcd : c = d) (e₁ : Edge a d) (e₂ : Edge b c), e₁.edge = e₂.edge →
          homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hab) ≫ homMk e₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hcd) := by
        rintro a _ c _ rfl rfl e₁ e₂ he
        simp [Edge.ext he]
      exact key hE_slice_obj0 hE_slice_obj1 (hκS.coneEdge.map E_slice)
        (hκX.constantPoint (boundaryLastVertex n)) hEdge
    have hE_slice_obj0' : E.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) (coneSliceVertex (SSet.const (overcategoryVertex f))
        (SSet.comp_const _ _))) = overcategoryVertex (Edge.id x) := by
      change (Φ ≫ E).app (op ⦋0⦌) _ = _; rw [hComm]; exact hE_slice_obj0
    have hE_slice_obj1' : cotensorEvaluation (qS ≫ πy) hκX.inr_comp_target (boundaryLastVertex n) =
        E.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) (coneSliceVertex qS hκS.inr_comp_target)) := by
      change _ = (Φ ≫ E).app (op ⦋0⦌) _; rw [hComm]; exact hE_slice_obj1
    have hStep :
        eqToHom (congrArg HomotopyCategory.mk hE_slice_obj0') ≫
          homMk (hκX.constantPoint (boundaryLastVertex n)) ≫
          eqToHom (congrArg HomotopyCategory.mk hE_slice_obj1') ≫
          eqToHom (congrArg HomotopyCategory.mk (congrArg (E.app (op ⦋0⦌)) hΦ_qS)) =
        eqToHom (congrArg HomotopyCategory.mk (congrArg (E.app (op ⦋0⦌)) hΦ_const)) ≫
          (mapHomotopyCategory E).map
            (tQ.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f _) (inr_constEdgeCone f _)))) := by
      have key : ∀ {A B D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
          (F : A ⟶ B) (G : B ⟶ D) (H : A ⟶ D) (hFG : F ≫ G = H)
          {a0 a1 : A _⦋0⦌} {b0 b1 : B _⦋0⦌} {d0 d1 : D _⦋0⦌}
          (hb0 : F.app (op ⦋0⦌) a0 = b0) (hb1 : F.app (op ⦋0⦌) a1 = b1)
          (hd0 : H.app (op ⦋0⦌) a0 = d0) (hd1 : d1 = H.app (op ⦋0⦌) a1)
          (hd0' : G.app (op ⦋0⦌) (F.app (op ⦋0⦌) a0) = d0)
          (hd1' : d1 = G.app (op ⦋0⦌) (F.app (op ⦋0⦌) a1))
          (u : HomotopyCategory.mk a0 ⟶ HomotopyCategory.mk a1)
          (v : HomotopyCategory.mk b0 ⟶ HomotopyCategory.mk b1)
          (w : HomotopyCategory.mk d0 ⟶ HomotopyCategory.mk d1),
          (mapHomotopyCategory F).map u ≫ eqToHom (congrArg HomotopyCategory.mk hb1) =
            eqToHom (congrArg HomotopyCategory.mk hb0) ≫ v →
          (mapHomotopyCategory H).map u =
            eqToHom (congrArg HomotopyCategory.mk hd0) ≫ w ≫
              eqToHom (congrArg HomotopyCategory.mk hd1) →
          eqToHom (congrArg HomotopyCategory.mk hd0') ≫ w ≫
            eqToHom (congrArg HomotopyCategory.mk hd1') ≫
            eqToHom (congrArg HomotopyCategory.mk (congrArg (G.app (op ⦋0⦌)) hb1)) =
          eqToHom (congrArg HomotopyCategory.mk (congrArg (G.app (op ⦋0⦌)) hb0)) ≫
            (mapHomotopyCategory G).map v := by
        intro A B D _ _ _ F G H hFG a0 a1 b0 b1 d0 d1 hb0 hb1 hd0 hd1 hd0' hd1' u v w h1 h2
        subst hFG
        have hM := congrArg (mapHomotopyCategory G).map h1
        rw [(mapHomotopyCategory G).map_comp, (mapHomotopyCategory G).map_comp,
          eqToHom_map, eqToHom_map] at hM
        have hComp : (mapHomotopyCategory G).map ((mapHomotopyCategory F).map u) =
            (mapHomotopyCategory (F ≫ G)).map u := by
          have := Functor.congr_hom (mapHomotopyCategory_comp_eq F G).symm u
          simpa using this
        rw [hComp, h2] at hM
        simpa only [Category.assoc] using hM
      exact key Φ E E_slice hComm hΦ_const hΦ_qS hE_slice_obj0 hE_slice_obj1
        hE_slice_obj0' hE_slice_obj1'
        (homMk hκS.coneEdge)
        (tQ.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f _) (inr_constEdgeCone f _))))
        (homMk (hκX.constantPoint (boundaryLastVertex n))) hFrom hE_slice
    dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint]
    have hFin := congrArg (eqToHom (congrArg HomotopyCategory.mk hE_slice_obj0'.symm) ≫ ·) hStep
    rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      eqToHom_trans] at hFin
    rw [hFin, ← Category.assoc, eqToHom_trans]
  refine (isRelativeCotensorComponents_iff
    (isRightFibration_simplicialOvercategoryProjection _)
    (simplicialOvercategoryProjection_overcategoryVertex f)
    (boundaryLastVertex n) (S.relObj n).point hκS hLimS hκX).2 ?_
  exact (S.relTrunc n).isPointedZeroTruncation.of_iso
    (eqToIso (congrArg HomotopyCategory.mk hEvalEq.symm))
    (by
      rw [eqToIso.hom, ← hBPEq, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    (Iso.refl _) (Category.comp_id _)

end RelativeHomotopySeq

end TruncatedSequence

/-! ### Identification 3: `pullObj n` agrees with `SlicePullback` of `π_n(y)` -/

section SlicePullbackIdentification

/-- **Pullback functors preserve pointed `0`-truncations in slices of an ∞-topos.** -/
theorem isLocalizationMorphism_zero_slicePullback {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {a t : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τ : Edge a t)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (τ.map P.functor).edge) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hConnY : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (τ.map (simplicialOvercategoryProjection _)) :=
    hX.isNConnective_map_of_isLocalizationMorphism_zero τ hτ
  have hSqM : IsSquareWithSides
      ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ P.morphismSquare (SSet.yonedaEquiv.symm τ.edge))
      ((τ.map P.functor).map (simplicialOvercategoryProjection _))
      (P.edge a) (P.edge t) (τ.map (simplicialOvercategoryProjection _)) :=
    { left := by rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_map_functor]
      top := by rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_edge_source]
      bottom := by rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_edge_target]
      right := by rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_map_projection] }
  have hConnX : IsNConnective (connectivityDegreeOfInt (0 + 1))
      ((τ.map P.functor).map (simplicialOvercategoryProjection _)) :=
    hX.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)) hSqM hConnY
  have htY : IsTruncatedObject 0 t := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  have htY' : IsTruncatedMorphism 0 (overVertexEdgeStruct y t) :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 (overVertexEdgeStruct y t)).2
      (by rwa [overcategoryVertex_overVertexEdgeStruct])
  have hSqO : IsSquareWithSides (P.objectSquare t)
      (overVertexEdgeStruct x (P.functor.app (op ⦋0⦌) t)) (P.edge t) f (overVertexEdgeStruct y t) :=
    { left := P.yonedaEquiv_symm_overVertexEdgeStruct_functor t
      top := (P.objectSquare_zero t).symm
      bottom := (P.objectSquare_one t).symm
      right := P.yonedaEquiv_symm_overVertexEdgeStruct t }
  have htX' : IsTruncatedMorphism 0 (overVertexEdgeStruct x (P.functor.app (op ⦋0⦌) t)) :=
    isTruncatedMorphism_left_of_isPullbackSquare (P.isPullbackSquare_objectSquare t) hSqO htY'
  have htX : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) := by
    rw [← overcategoryVertex_overVertexEdgeStruct x (P.functor.app (op ⦋0⦌) t)]
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1 htX'
  exact hX.connectivityAmbient.isLocalizationMorphism_overcategory (n := 0) (τ.map P.functor)
    hConnX htX

/-- Pullback along `f` preserves the terminal object `id_y ↦ id_x`. -/
theorem isFinal_slicePullback_id {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)) :
    IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hY : IsFinal (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id y)) := isFinal_overcategoryVertex_id y
  -- A vertex `t` is final iff the empty-shape cone `Δ[0] ★ ⊥ ⟶ D` at `t` is a limit diagram.
  have hEmpty := (RelativeHomotopySeq.isFinal_iff_isLimitDiagram_empty (overcategoryVertex (Edge.id y))).1 hY
  have hEmpty' := P.isLimitDiagram_comp_functor hEmpty
  rw [SSet.const_comp] at hEmpty'
  exact (RelativeHomotopySeq.isFinal_iff_isLimitDiagram_empty _).2 hEmpty'

end SlicePullbackIdentification

end

end HigherToposTheory.RelativeHomotopySequence
