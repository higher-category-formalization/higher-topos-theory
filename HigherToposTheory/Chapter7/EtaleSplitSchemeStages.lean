module

public import HigherToposTheory.Chapter7.EtaleSchemeComponents
public import HigherToposTheory.Chapter7.SmallEtaleLimitSite
public import HigherToposTheory.Chapter7.HypercoverIndex
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Scheme stages of the original split étale hypercovers

A coproduct of representables determines a formal coproduct of site objects. Realize it by
the coproduct of the corresponding étale schemes. Maps are read on the identity sections
of the source summands, so this construction retains the original operators and refinements.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.EtaleSchemeComponents

open HypercoverFiniteRefinement HypercoverIndex

universe u

section FormalStages

variable {C : Type u} [SmallCategory C]

/-- The pointwise coordinates of the coproduct of the indicated representables. -/
def chartSections (A : FormalCoproduct.{u} C) (T : C) :
    (FormalCoproduct.yoneda.obj A).obj (op T) ≃ Σ i, T ⟶ A.obj i :=
  (PreservesCoproduct.iso ((evaluation Cᵒᵖ (Type u)).obj (op T))
    (fun i ↦ yoneda.obj (A.obj i)) ≪≫ Types.coproductIso _).toEquiv

set_option backward.isDefEq.respectTransparency false in
theorem chartSections_symm_mk (A : FormalCoproduct.{u} C) {T : C}
    (i : A.I) (g : T ⟶ A.obj i) :
    (chartSections A T).symm ⟨i, g⟩ = (Sigma.ι (fun j ↦ yoneda.obj (A.obj j)) i).app (op T) g := by
  change (PreservesCoproduct.iso ((evaluation Cᵒᵖ (Type u)).obj (op T))
    (fun i ↦ yoneda.obj (A.obj i))).inv ((Types.coproductIso _).inv ⟨i, g⟩) = _
  rw [Types.coproductIso_mk_comp_inv_apply, PreservesCoproduct.inv_hom]
  exact ConcreteCategory.congr_hom (ι_comp_sigmaComparison
    ((evaluation Cᵒᵖ (Type u)).obj (op T)) (fun j ↦ yoneda.obj (A.obj j)) i) g

/-- The formal Yoneda map acts on each original summand by the specified chart arrow. -/
theorem yoneda_map_chart {A B : FormalCoproduct.{u} C} (f : A ⟶ B) (i : A.I) :
    Sigma.ι (fun j ↦ yoneda.obj (A.obj j)) i ≫ FormalCoproduct.yoneda.map f =
      yoneda.map (f.φ i) ≫ Sigma.ι (fun j ↦ yoneda.obj (B.obj j)) (f.f i) :=
  Sigma.ι_comp_desc _ i

/-- Read a map of coproduct presheaves on the identity section of a source chart. -/
def imageChart {A B : FormalCoproduct.{u} C}
    (f : FormalCoproduct.yoneda.obj A ⟶ FormalCoproduct.yoneda.obj B) (i : A.I) :
    Σ j, A.obj i ⟶ B.obj j :=
  chartSections B (A.obj i)
    (yonedaEquiv (Sigma.ι (fun j ↦ yoneda.obj (A.obj j)) i ≫ f))

set_option backward.isDefEq.respectTransparency false in
private theorem imageChart_map {A B : FormalCoproduct.{u} C} (f : A ⟶ B) (i : A.I) :
    imageChart (FormalCoproduct.yoneda.map f) i = ⟨f.f i, f.φ i⟩ := by
  apply (chartSections B (A.obj i)).symm.injective
  unfold imageChart
  rw [Equiv.symm_apply_apply, yoneda_map_chart, chartSections_symm_mk]
  simp [CategoryTheory.yonedaEquiv_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Yoneda extends fully faithfully to the formal coproducts of site objects. -/
def formalYonedaFullyFaithful :
    (FormalCoproduct.yoneda (C := C)).FullyFaithful where
  preimage f := ⟨fun i ↦ (imageChart f i).1, fun i ↦ (imageChart f i).2⟩
  map_preimage {A B} f := by
    apply Sigma.hom_ext
    intro i
    rw [yoneda_map_chart]
    apply CategoryTheory.yonedaEquiv.injective
    change CategoryTheory.yonedaEquiv (yoneda.map (imageChart f i).2 ≫
        Sigma.ι (fun j ↦ yoneda.obj (B.obj j)) (imageChart f i).1) = _
    rw [yonedaEquiv_apply]
    change (Sigma.ι (fun j ↦ yoneda.obj (B.obj j)) (imageChart f i).1).app (op (A.obj i))
      (𝟙 _ ≫ (imageChart f i).2) = _
    rw [Category.id_comp, ← chartSections_symm_mk]
    exact Equiv.symm_apply_apply _ _
  preimage_map {A B} f := by
    rw [FormalCoproduct.hom_ext_iff']
    intro i
    have h {p q : Σ j, A.obj i ⟶ B.obj j} (e : p = q) :
        ∃ e' : p.1 = q.1, p.2 ≫ eqToHom (congrArg B.obj e') = q.2 := by
      subst q
      exact ⟨rfl, Category.comp_id _⟩
    exact h (imageChart_map f i)

local instance : (FormalCoproduct.yoneda (C := C)).Full := formalYonedaFullyFaithful.full
local instance : (FormalCoproduct.yoneda (C := C)).Faithful := formalYonedaFullyFaithful.faithful

variable (J : GrothendieckTopology C) (T : C)

/-- The original split hypercovers, with their original operators, regarded as simplicial
objects in presheaves of sets. -/
def splitLevels :
    Index (ObjectClass.split J T) ⥤ (SimplexCategoryᵒᵖ ⥤ (Cᵒᵖ ⥤ Type u)) where
  obj a := levels a.obj.left
  map r :=
    { app := fun n ↦ (Functor.whiskeringRight _ _ _).obj
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n) |>.map r.hom.left
      naturality := by
        intro n m g
        apply NatTrans.ext
        funext V
        exact (r.hom.left.app V).naturality g }
  map_id _ := rfl
  map_comp _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each original split level lies in the image of the formal coproduct Yoneda functor. -/
theorem splitLevel_mem (a : Index (ObjectClass.split J T)) (n : SimplexCategoryᵒᵖ) :
    FormalCoproduct.yoneda.essImage (((splitLevels J T).obj a).obj n) := by
  obtain ⟨⟨k⟩⟩ := n
  obtain ⟨I, U, ⟨e⟩⟩ := a.property.1.2 k
  exact ⟨⟨I, U⟩, ⟨e.symm⟩⟩

/-- Each original simplicial presheaf of split levels is presented by a diagram of formal
coproducts. -/
theorem splitLevels_mem (a : Index (ObjectClass.split J T)) :
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj FormalCoproduct.yoneda).essImage
      ((splitLevels J T).obj a) :=
  ⟨Functor.essImage.liftFunctor _ _ (splitLevel_mem J T a),
    ⟨Functor.essImage.liftFunctorCompIso _ _ (splitLevel_mem J T a)⟩⟩

/-- The formal coproducts of the original split levels, functorial in the operators and
the original refinements. -/
def formalStages :
    Index (ObjectClass.split J T) ⥤ (SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} C) :=
  let ff := (formalYonedaFullyFaithful (C := C)).whiskeringRight SimplexCategoryᵒᵖ
  letI := ff.full
  letI := ff.faithful
  Functor.essImage.liftFunctor (splitLevels J T) _ (splitLevels_mem J T)

/-- The formal stage presentation recovers every original presheaf operator and refinement. -/
def formalStagesYonedaIso :
    formalStages J T ⋙ (Functor.whiskeringRight _ _ _).obj FormalCoproduct.yoneda ≅ splitLevels J T :=
  let ff := (formalYonedaFullyFaithful (C := C)).whiskeringRight SimplexCategoryᵒᵖ
  letI := ff.full
  letI := ff.faithful
  Functor.essImage.liftFunctorCompIso (splitLevels J T) _ (splitLevels_mem J T)

end FormalStages

/-- Realize formal sums of site objects by actual coproducts in the étale slice. -/
abbrev realize (X : Scheme.{u}) : FormalCoproduct.{u} (SmallEtaleLimitSite.Site X) ⥤ X.Etale :=
  (FormalCoproduct.eval _ _).obj (SmallEtaleLimitSite.inclusion X)

variable (X : Scheme.{u})

/-- The realization of an arrow extends the original map on each source chart. -/
theorem realize_map_chart {A B : FormalCoproduct.{u} (SmallEtaleLimitSite.Site X)}
    (f : A ⟶ B) (i : A.I) :
    Sigma.ι (fun j ↦ (SmallEtaleLimitSite.inclusion X).obj (A.obj j)) i ≫ (realize X).map f =
      (SmallEtaleLimitSite.inclusion X).map (f.φ i) ≫
        Sigma.ι (fun j ↦ (SmallEtaleLimitSite.inclusion X).obj (B.obj j)) (f.f i) :=
  Sigma.ι_comp_desc _ i

/-- The actual étale scheme stages of the original split hypercovers of the base. -/
def splitSchemeDiagram :
    Index (ObjectClass.split (SmallEtaleLimitSite.topology X) (⊤_ (SmallEtaleLimitSite.Site X))) ⥤
      (SimplexCategoryᵒᵖ ⥤ X.Etale) :=
  formalStages _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (realize X)

/-- The topological connected components in each degree of the scheme stages. -/
def splitComponentDiagram :
    Index (ObjectClass.split (SmallEtaleLimitSite.topology X) (⊤_ (SmallEtaleLimitSite.Site X))) ⥤ SSet.{u} :=
  splitSchemeDiagram X ⋙ simplicialComponents X

end HigherToposTheory.EtaleSchemeComponents
