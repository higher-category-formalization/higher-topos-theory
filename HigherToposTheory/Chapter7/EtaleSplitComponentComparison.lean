module

public import HigherToposTheory.Chapter7.EtaleSplitSchemeStages
public import HigherToposTheory.Chapter7.ChartComponentCocone
public import HigherToposTheory.Chapter7.HypercoverComponentRealization

/-!
# Connected chart labels of split étale hypercovers

An original split level gives a coproduct of actual étale schemes and a coproduct of
representables with the same summands. An actual component determines a summand.
The map to summand labels is invertible when all the summands are connected. The
presheaf labels use the degreewise component cocones of the original hypercover.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.EtaleSchemeComponents

open HypercoverFiniteRefinement HypercoverIndex HypercoverInitiality SmallEtaleLimitSite

universe u

variable {C : Type u} [SmallCategory C]

/-- The summand labels and their maps in the formal coproduct category. -/
def labels : FormalCoproduct.{u} C ⥤ Type u where
  obj A := A.I
  map f := TypeCat.ofHom f.f

set_option backward.isDefEq.respectTransparency false in
/-- Send a section of a coproduct of representables to the chart it selects. -/
def labelLeg : FormalCoproduct.yoneda (C := C) ⟶ labels ⋙ Functor.const Cᵒᵖ where
  app A := Sigma.desc fun i ↦ CategoryTheory.yonedaEquiv.symm i
  naturality {A B} f := by
    apply Sigma.hom_ext
    intro i
    simp only [← Category.assoc]
    rw [yoneda_map_chart]
    simp only [Category.assoc, Sigma.ι_comp_desc]
    apply CategoryTheory.yonedaEquiv.injective
    change CategoryTheory.yonedaEquiv (yoneda.map (f.φ i) ≫ CategoryTheory.yonedaEquiv.symm (f.f i)) =
      CategoryTheory.yonedaEquiv (CategoryTheory.yonedaEquiv.symm i ≫ (Functor.const Cᵒᵖ).map (labels.map f))
    rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_comp,
      Equiv.apply_symm_apply, CategoryTheory.yonedaEquiv_yoneda_map]
    rfl

/-- The identity of a chart has that chart's presheaf label. -/
theorem labelLeg_chart (A : FormalCoproduct.{u} C) (i : A.I) :
    (labelLeg.app A).app (op (A.obj i))
      ((Sigma.ι (fun j ↦ yoneda.obj (A.obj j)) i).app (op (A.obj i)) (𝟙 _)) = i := by
  let leg (j : A.I) : yoneda.obj (A.obj j) ⟶ (Functor.const Cᵒᵖ).obj (A.I : Type u) :=
    CategoryTheory.yonedaEquiv.symm j
  change CategoryTheory.yonedaEquiv
    (Sigma.ι (fun j ↦ yoneda.obj (A.obj j)) i ≫ Sigma.desc leg) = i
  rw [Sigma.ι_comp_desc]
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- The chart labels give the degreewise colimit cocone. -/
def isColimitLabelLeg (A : FormalCoproduct.{u} C) : IsColimit (Cocone.mk A.I (labelLeg.app A)) := by
  letI : TopologicalSpace A.I := ⊥
  letI : DiscreteTopology A.I := ⟨rfl⟩
  let e : ConnectedComponents A.I ≃ A.I :=
    (Equiv.ofBijective ConnectedComponents.mk
      ⟨fun x y h ↦ by
        have hx : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.1 h
        rwa [connectedComponent_eq_singleton] at hx,
        ConnectedComponents.surjective_coe⟩).symm
  let p : FormalCoproduct.yoneda.obj A ≅ ∐ fun i ↦ yoneda.obj (A.obj i) := Iso.refl _
  refine IsColimit.ofIsoColimit (ChartComponentCocone.isColimit p e) (Cocone.ext e.toIso ?_)
  intro V
  have h : (ChartComponentCocone.cocone p e).ι ≫ (Functor.const Cᵒᵖ).map e.toIso.hom =
      labelLeg.app A := by
    apply Sigma.hom_ext
    intro i
    let j := Sigma.ι (fun k ↦ yoneda.obj (A.obj k)) i
    calc
      j ≫ _ = (j ≫ (ChartComponentCocone.cocone p e).ι) ≫
          (Functor.const Cᵒᵖ).map e.toIso.hom := by simp only [Category.assoc]
      _ = j ≫ labelLeg.app A := by
        have hj : j ≫ (ChartComponentCocone.cocone p e).ι = CategoryTheory.yonedaEquiv.symm (e.symm i) := by
          change j ≫ 𝟙 _ ≫ Sigma.desc _ = _
          rw [Category.id_comp]
          exact Sigma.ι_comp_desc _ i
        rw [hj]
        rw [show j ≫ labelLeg.app A = _ from Sigma.ι_comp_desc _ i]
        apply CategoryTheory.yonedaEquiv.injective
        rw [CategoryTheory.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change e (e.symm i) = CategoryTheory.yonedaEquiv
          (X := A.obj i) (F := (Functor.const Cᵒᵖ).obj A.I) (CategoryTheory.yonedaEquiv.symm i)
        simp only [Equiv.apply_symm_apply]
  exact NatTrans.congr_app h V

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The component map of a formal coproduct arrow acts on each actual chart by its own arrow. -/
theorem realize_map_component {A B : FormalCoproduct.{u} (Site X)} (f : A ⟶ B)
    (i : A.I) (z : ConnectedComponents ((inclusion X).obj (A.obj i)).left) :
    (components X).map ((realize X).map f)
        (coproductEquiv (fun j ↦ (inclusion X).obj (A.obj j)) ⟨i, z⟩) =
      coproductEquiv (fun j ↦ (inclusion X).obj (B.obj j))
        ⟨f.f i, (components X).map ((inclusion X).map (f.φ i)) z⟩ := by
  rw [coproductEquiv_apply, coproductEquiv_apply]
  have h := ((components X).map_comp _ _).symm.trans
    (((components X).congr_map (realize_map_chart X f i)).trans ((components X).map_comp _ _))
  exact ConcreteCategory.congr_hom h z

set_option backward.isDefEq.respectTransparency false in
/-- A component of the realized scheme selects the chart containing it. -/
def componentToLabel : realize X ⋙ components X ⟶ labels where
  app A := TypeCat.ofHom fun z ↦
    ((coproductEquiv (fun i ↦ (inclusion X).obj (A.obj i))).symm z).1
  naturality {A B} f := by
    apply ConcreteCategory.hom_ext
    intro z
    let eA := coproductEquiv (fun i ↦ (inclusion X).obj (A.obj i))
    let eB := coproductEquiv (fun i ↦ (inclusion X).obj (B.obj i))
    obtain ⟨⟨i, z⟩, rfl⟩ := eA.surjective z
    change (eB.symm ((components X).map ((realize X).map f) (eA ⟨i, z⟩))).1 =
      f.f (eA.symm (eA ⟨i, z⟩)).1
    dsimp only [eA, eB]
    rw [realize_map_component, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The actual component of a chart maps to that chart's label. -/
theorem componentToLabel_chart (A : FormalCoproduct.{u} (Site X)) (i : A.I)
    (z : ConnectedComponents ((inclusion X).obj (A.obj i)).left) :
    (componentToLabel X).app A
      (coproductEquiv (fun j ↦ (inclusion X).obj (A.obj j)) ⟨i, z⟩) = i := by
  let e := coproductEquiv (fun j ↦ (inclusion X).obj (A.obj j))
  change (e.symm (e ⟨i, z⟩)).1 = i
  rw [Equiv.symm_apply_apply]

/-- A connected chart is exactly one component, giving a bijection with the chart labels. -/
theorem componentToLabel_bijective (A : FormalCoproduct.{u} (Site X))
    (h : ∀ i, ConnectedSpace ((inclusion X).obj (A.obj i)).left) :
    Function.Bijective ((componentToLabel X).app A) := by
  let (i : A.I) : ConnectedSpace ((inclusion X).obj (A.obj i)).left := h i
  let (i : A.I) : Unique (ConnectedComponents ((inclusion X).obj (A.obj i)).left) :=
    Classical.choice (nonempty_unique _)
  exact ((coproductEquiv (fun i ↦ (inclusion X).obj (A.obj i))).symm.trans
    (Equiv.sigmaUnique _ _)).bijective

abbrev SplitEtaleIndex :=
  Index (ObjectClass.split (topology X) (⊤_ (Site X)))

/-- The original split hypercover diagram with its summand labels at every degree. -/
def splitLabels : SplitEtaleIndex X ⥤ SSet.{u} :=
  formalStages _ _ ⋙ (Functor.whiskeringRight _ _ _).obj labels

/-- The actual component functions commute with passage to the summand labels. -/
def splitComponentsToLabels : splitComponentDiagram X ⟶ splitLabels X where
  app a := Functor.whiskerLeft ((formalStages _ _).obj a) (componentToLabel X)
  naturality {a b} r := by
    apply NatTrans.ext
    funext n
    exact (componentToLabel X).naturality (((formalStages _ _).map r).app n)

/-- The chart cocones supply the existing component realization of the label diagram
of the original split hypercovers. -/
def splitLabelRealization : ComponentRealization (splitLabels X) where
  legs a := (flipFunctor _ _ _).map
    ((formalStagesYonedaIso _ _).inv.app a ≫
      Functor.whiskerLeft ((formalStages _ _).obj a) (labelLeg (C := Site X)))
  naturality {a b} r := by
    apply NatTrans.ext
    funext V
    apply NatTrans.ext
    funext n
    let F := formalStages (topology X) (⊤_ (Site X))
    let e := (formalStagesYonedaIso (topology X) (⊤_ (Site X))).inv
    let f := (F.map r).app n
    have h : ((splitLevels _ _).map r).app n ≫ (e.app b).app n =
        (e.app a).app n ≫ FormalCoproduct.yoneda.map f :=
      NatTrans.congr_app (e.naturality r) n
    have h' : ((splitLevels _ _).map r).app n ≫ (e.app b).app n ≫
        labelLeg.app ((F.obj b).obj n) =
        ((e.app a).app n ≫ labelLeg.app ((F.obj a).obj n)) ≫
          (labels ⋙ Functor.const (Site X)ᵒᵖ).map f := by
      rw [← Category.assoc, h, Category.assoc, labelLeg.naturality, ← Category.assoc]
    exact NatTrans.congr_app h' V
  isColimitDegree a n := by
    let e := (formalStagesYonedaIso (topology X) (⊤_ (Site X))).app a |>.app n
    let A := ((formalStages (topology X) (⊤_ (Site X))).obj a).obj n
    exact (IsColimit.precomposeHomEquiv e.symm _).2 (isColimitLabelLeg A)

/-- The actual topological component diagram maps to the existing degreewise presheaf
component diagram. The arrow has the original operators and strict refinements. -/
def splitComponentsToPresheaf :
    splitComponentDiagram X ⟶ strictComponentDiagram (topology X) (⊤_ (Site X)) :=
  splitComponentsToLabels X ≫ (splitLabelRealization X).diagramIso.inv

/-- At any split level presented by connected charts, the component comparison is invertible. -/
theorem isIso_splitComponentsToPresheaf_app (a : SplitEtaleIndex X) (n : SimplexCategoryᵒᵖ)
    (h : ∀ i, ConnectedSpace ((inclusion X).obj
      ((((formalStages (topology X) (⊤_ (Site X))).obj a).obj n).obj i)).left) :
    IsIso (((splitComponentsToPresheaf X).app a).app n) := by
  have h' : IsIso (((splitComponentsToLabels X).app a).app n) :=
    (isIso_iff_bijective _).2 (componentToLabel_bijective X _ h)
  change IsIso (((splitComponentsToLabels X).app a).app n ≫
    ((splitLabelRealization X).diagramIso.inv.app a).app n)
  infer_instance

/-- On the connected-chart split hypercovers the comparison is an isomorphism of simplicial
sets in every stage, natural for the original strict refinements. -/
def connectedSplitComponentsIso
    (P : ObjectProperty (SplitEtaleIndex X))
    (h : ∀ (a : P.FullSubcategory) (n : SimplexCategoryᵒᵖ) i,
      ConnectedSpace ((inclusion X).obj
        ((((formalStages (topology X) (⊤_ (Site X))).obj a.obj).obj n).obj i)).left) :
    P.ι ⋙ splitComponentDiagram X ≅ P.ι ⋙ strictComponentDiagram (topology X) (⊤_ (Site X)) :=
  let f := Functor.whiskerLeft P.ι (splitComponentsToPresheaf X)
  have (a : P.FullSubcategory) : IsIso (f.app a) :=
    have (n : SimplexCategoryᵒᵖ) : IsIso ((f.app a).app n) :=
      isIso_splitComponentsToPresheaf_app X a.obj n (h a n)
    NatIso.isIso_of_isIso_app _
  have : IsIso f := NatIso.isIso_of_isIso_app f
  asIso f

end HigherToposTheory.EtaleSchemeComponents
