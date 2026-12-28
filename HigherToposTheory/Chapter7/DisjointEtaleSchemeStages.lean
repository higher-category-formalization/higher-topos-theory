module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleHypercoverCharts
public import HigherToposTheory.Chapter7.DisjointGeometricEtaleComponents

/-! The scheme stages of the original affine hypercovers, realized on the discrete
geometric charts. Each degree uses the actual étale scheme coproduct of those charts. -/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry SSet
open HigherToposTheory.HypercoverIndex

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

private abbrev chartFamily (A : I → Type u) : (Σ i, A i) → Scheme.{u} :=
  fun a ↦ summands K a.1

private def chartUnion (A : I → Type u) : (base K).Etale :=
  MorphismProperty.Over.mk ⊤ (Sigma.desc fun a : Σ i, A i ↦ Sigma.ι (summands K) a.1)
    (by
      let : IsZariskiLocalAtSource (@Etale.{u}) :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
      exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u})
        (fun a : Σ i, A i ↦ inferInstanceAs (Etale (Sigma.ι (summands K) a.1))))

private def chartUnionι {A : I → Type u} (i : I) (a : A i) :
    chart K i ⟶ chartUnion K A :=
  MorphismProperty.Over.homMk (Sigma.ι (chartFamily K A) ⟨i, a⟩)
    (Sigma.ι_comp_desc (fun (b : Σ j, A j) ↦ Sigma.ι (summands K) b.1) ⟨i, a⟩)

set_option backward.isDefEq.respectTransparency false in
private def chartUnionMap {A B : I → Type u} (f : ∀ i, A i → B i) :
    chartUnion K A ⟶ chartUnion K B :=
  MorphismProperty.Over.homMk
    (Sigma.desc fun a : Σ i, A i ↦ Sigma.ι (chartFamily K B) ⟨a.1, f a.1 a.2⟩)
    (by
      apply Sigma.hom_ext
      intro a
      change Sigma.ι (chartFamily K A) a ≫
          Sigma.desc (fun b : Σ i, A i ↦ Sigma.ι (chartFamily K B) ⟨b.1, f b.1 b.2⟩) ≫
          Sigma.desc (fun b : Σ i, B i ↦ Sigma.ι (summands K) b.1) =
        Sigma.ι (chartFamily K A) a ≫
          Sigma.desc (fun b : Σ i, A i ↦ Sigma.ι (summands K) b.1)
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc])

private theorem chartUnionι_comp {A B : I → Type u} (f : ∀ i, A i → B i) (i : I) (a : A i) :
    chartUnionι K i a ≫ chartUnionMap K f = chartUnionι K i (f i a) := by
  apply MorphismProperty.Over.Hom.ext
  exact Sigma.ι_comp_desc (fun b : Σ i, A i ↦ Sigma.ι (chartFamily K B) ⟨b.1, f b.1 b.2⟩) ⟨i, a⟩

set_option backward.isDefEq.respectTransparency false in
private theorem chartUnion_hom_ext {A : I → Type u} {T : (base K).Etale}
    {f g : chartUnion K A ⟶ T}
    (h : ∀ i a, chartUnionι K i a ≫ f = chartUnionι K i a ≫ g) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  apply Sigma.hom_ext
  rintro ⟨i, a⟩
  exact congrArg (fun p : chart K i ⟶ T ↦ p.left) (h i a)

private theorem chartUnionMap_id (A : I → Type u) :
    chartUnionMap K (fun i (a : A i) ↦ a) = 𝟙 (chartUnion K A) := by
  apply chartUnion_hom_ext K
  intro i a
  rw [chartUnionι_comp, Category.comp_id]

private theorem chartUnionMap_comp {A B D : I → Type u} (f : ∀ i, A i → B i)
    (g : ∀ i, B i → D i) :
    chartUnionMap K (fun i a ↦ g i (f i a)) = chartUnionMap K f ≫ chartUnionMap K g := by
  apply chartUnion_hom_ext K
  intro i a
  rw [chartUnionι_comp, ← Category.assoc, chartUnionι_comp, chartUnionι_comp]

variable [∀ i, IsSepClosed (K i)]

private def unionLabel (A : I → Type u) :
    (Σ i, A i) ≃ ConnectedComponents (chartUnion K A).left := by
  let T := chartUnion K A
  letI : DiscreteTopology (∐ chartFamily K A : Scheme.{u}) := etaleDiscrete K T
  let e : (Σ i, A i) ≃ Σ a : (Σ i, A i), chartFamily K A a :=
    { toFun := fun a ↦ ⟨a, default⟩
      invFun := Sigma.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨a, x⟩ ↦ congrArg (Sigma.mk a) (Subsingleton.elim _ x) }
  exact e.trans ((sigmaMk (chartFamily K A)).toEquiv.trans
    (Equiv.ofBijective (ConnectedComponents.mk : T.left → ConnectedComponents T.left)
      ⟨fun x y h ↦ by
        have hx : x ∈ connectedComponent (α := (∐ chartFamily K A : Scheme.{u})) y :=
          ConnectedComponents.coe_eq_coe'.1 h
        rw [connectedComponent_eq_singleton y] at hx
        exact hx, ConnectedComponents.surjective_coe⟩))

private theorem unionLabel_chart {A : I → Type u} (i : I) (a : A i) :
    unionLabel K A ⟨i, a⟩ = chartComponentEquiv K _ ⟨i, chartUnionι K i a⟩ := by
  change ConnectedComponents.mk (sigmaMk (chartFamily K A) ⟨⟨i, a⟩, default⟩) = _
  rw [sigmaMk_mk, chartComponentEquiv_apply]
  rfl

private theorem unionLabel_natural {A B : I → Type u} (f : ∀ i, A i → B i) (a : Σ i, A i) :
    (chartUnionMap K f).left.continuous.connectedComponentsMap (unionLabel K A a) =
      unionLabel K B ⟨a.1, f a.1 a.2⟩ := by
  rw [unionLabel_chart, ← chartComponentEquiv_natural, chartUnionι_comp, unionLabel_chart]

variable [Finite I]

/-- The stage in degree `n` is the scheme coproduct of the chart copies indexed by
the simplices of the original hypercover on each summand. -/
def originalSchemeStage (a : OriginalHypercover K) : SimplexCategoryᵒᵖ ⥤ (base K).Etale where
  obj n := chartUnion K fun i ↦ ((originalSummandDiagram K i).obj a).obj n
  map g := chartUnionMap K fun i ↦ ((originalSummandDiagram K i).obj a).map g
  map_id n := by
    rw [← chartUnionMap_id K (fun i ↦ ((originalSummandDiagram K i).obj a).obj n)]
    congr 1
    funext i x
    exact ConcreteCategory.congr_hom (((originalSummandDiagram K i).obj a).map_id n) x
  map_comp f g := by
    rw [← chartUnionMap_comp]
    congr 1
    funext i x
    exact ConcreteCategory.congr_hom (((originalSummandDiagram K i).obj a).map_comp f g) x

/-- The scheme arrow of a strict refinement uses its original evaluation on every chart. -/
def originalSchemeDiagram : OriginalHypercover K ⥤ (SimplexCategoryᵒᵖ ⥤ (base K).Etale) where
  obj := originalSchemeStage K
  map r :=
    { app := fun n ↦ chartUnionMap K fun i ↦ ((originalSummandDiagram K i).map r).app n
      naturality := by
        intro n m g
        change chartUnionMap K _ ≫ chartUnionMap K _ = chartUnionMap K _ ≫ chartUnionMap K _
        rw [← chartUnionMap_comp, ← chartUnionMap_comp]
        congr 1
        funext i x
        exact ConcreteCategory.congr_hom (((originalSummandDiagram K i).map r).naturality g) x }
  map_id a := by
    ext n : 1
    change chartUnionMap K (fun i ↦ ((originalSummandDiagram K i).map (𝟙 a)).app n) = _
    exact chartUnionMap_id K (fun i ↦ ((originalSummandDiagram K i).obj a).obj n)
  map_comp r s := by
    ext n : 1
    change chartUnionMap K (fun i ↦ ((originalSummandDiagram K i).map (r ≫ s)).app n) = _
    change _ =
      chartUnionMap K (fun i ↦ ((originalSummandDiagram K i).map r).app n) ≫
        chartUnionMap K (fun i ↦ ((originalSummandDiagram K i).map s).app n)
    rw [← chartUnionMap_comp]
    congr 1

/-- Take actual connected components in each degree of the original scheme diagram. -/
def originalSchemeComponents : OriginalHypercover K ⥤ SSet.{u} :=
  originalSchemeDiagram K ⋙ (Functor.whiskeringRight _ _ _).obj
    (show (base K).Etale ⥤ Type u from
      { obj := fun T ↦ ConnectedComponents T.left
        map := fun g ↦ TypeCat.ofHom g.left.continuous.connectedComponentsMap
        map_id := by
          intro T
          apply ConcreteCategory.hom_ext
          intro z
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
          rfl
        map_comp := by
          intro T U V f g
          apply ConcreteCategory.hom_ext
          intro z
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
          rfl })

/-- Label the actual scheme component by the original chart and its simplex. -/
def originalSchemeLabel (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ) :
    (Σ i, ((originalSummandDiagram K i).obj a).obj n) ≃
      ((originalSchemeComponents K).obj a).obj n :=
  unionLabel K _

/-- The original simplex specifies the indicated copy of the geometric chart. -/
def originalSchemeChartInclusion (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ)
    (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) :
    chart K i ⟶ (originalSchemeStage K a).obj n := by
  change chart K i ⟶ chartUnion K (fun j ↦ ((originalSummandDiagram K j).obj a).obj n)
  exact chartUnionι K i x

omit [∀ i, IsSepClosed (K i)] in
/-- The degree of the component diagram is the connected-component type of the scheme. -/
theorem originalSchemeComponents_obj (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ) :
    ((originalSchemeComponents K).obj a).obj n = ConnectedComponents ((originalSchemeStage K a).obj n).left := by
  exact Eq.refl _

/-- The label is the component of the specified original chart inclusion. -/
theorem originalSchemeLabel_chart (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ)
    (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) :
    cast (originalSchemeComponents_obj K a n) (originalSchemeLabel K a n ⟨i, x⟩) =
      chartComponentEquiv K ((originalSchemeStage K a).obj n) ⟨i, originalSchemeChartInclusion K a n i x⟩ := by
  rw [show originalSchemeComponents_obj K a n = rfl from Subsingleton.elim _ _]
  exact unionLabel_chart K (A := fun j ↦ ((originalSummandDiagram K j).obj a).obj n) i x

/-- All simplicial operators preserve the chart coordinate and act by the actual operator. -/
theorem originalSchemeLabel_operator (a : OriginalHypercover K) {n m : SimplexCategoryᵒᵖ}
    (g : n ⟶ m) (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) :
    ((originalSchemeComponents K).obj a).map g (originalSchemeLabel K a n ⟨i, x⟩) =
      originalSchemeLabel K a m ⟨i, ((originalSummandDiagram K i).obj a).map g x⟩ :=
  unionLabel_natural K
    (fun j ↦ ((originalSummandDiagram K j).obj a).map g) ⟨i, x⟩

/-- The component arrow keeps the original strict refinement, evaluated chart by chart. -/
theorem originalSchemeLabel_refinement {a b : OriginalHypercover K} (r : a ⟶ b)
    (n : SimplexCategoryᵒᵖ) (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) :
    ((originalSchemeComponents K).map r).app n (originalSchemeLabel K a n ⟨i, x⟩) =
      originalSchemeLabel K b n ⟨i, (((originalSummandDiagram K i).map r).app n) x⟩ :=
  unionLabel_natural K
    (fun j ↦ ((originalSummandDiagram K j).map r).app n) ⟨i, x⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
