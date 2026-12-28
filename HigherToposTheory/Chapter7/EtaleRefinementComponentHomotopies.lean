module

public import HigherToposTheory.Chapter7.EtaleRefinementHomotopies
public import LeanFormalizations.Quasicategories.KanReplacement

/-! The actual component diagram takes scheme cylinders to simplicial homotopies. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.EtaleSchemeComponents

open SimplicialCopower VerdierClasses SmallEtaleLimitSite
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u

private def tensorToCopower (U K : SSet.{u}) : U ⊗ K ⟶ copower U K where
  app n := TypeCat.ofHom fun p ↦ leg U p.2 p.1
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨w, t⟩
    exact (ConcreteCategory.congr_hom (leg_map U t f) w).symm

private theorem tensorToCopower_zero (U : SSet.{u}) :
    SSet.ι₀ ≫ tensorToCopower U Δ[1] =
      atVertex U (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) := by
  rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rfl

private theorem tensorToCopower_one (U : SSet.{u}) :
    SSet.ι₁ ≫ tensorToCopower U Δ[1] =
      atVertex U (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) := by
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  rfl

variable (X : Scheme.{u})

/-- The realized component diagram on the original connected affine stages. -/
abbrev connectedSplitComponents :=
  connectedSplitSchemeDiagram X ⋙ simplicialComponents X

set_option backward.isDefEq.respectTransparency false in
/-- The two actual refinement maps induce simplicially homotopic maps on their scheme
components, by applying connected components to the actual scheme cylinder. -/
def schemeComponentHomotopy {a b : ConnectedAffineSplitEtaleIndex X} {r s : a ⟶ b}
    (H : SchemeRefinementHomotopy X r s) :
    SSet.Homotopy ((connectedSplitComponents X).map r) ((connectedSplitComponents X).map s) := by
  let U := (connectedSplitSchemeDiagram X).obj a
  let F := components X
  let h := tensorToCopower (U ⋙ F) Δ[1] ≫ (componentsCopowerIso X U Δ[1]).hom ≫
    Functor.whiskerRight H.val F
  have endpoint (j : Fin 2) (f : a ⟶ b)
      (hf : atVertex U (SSet.yonedaEquiv (stdSimplex.δ j)) ≫ H.val =
        (connectedSplitSchemeDiagram X).map f) :
      atVertex (U ⋙ F) (SSet.yonedaEquiv (stdSimplex.δ j)) ≫
          (componentsCopowerIso X U Δ[1]).hom ≫ Functor.whiskerRight H.val F =
        (connectedSplitComponents X).map f := by
    rw [atVertex_comparison_assoc, ← Functor.whiskerRight_comp, hf]
    rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · change SSet.ι₀ ≫ h = _
    rw [show h = _ from rfl, ← Category.assoc, tensorToCopower_zero]
    exact endpoint 1 r H.property.1
  · change SSet.ι₁ ≫ h = _
    rw [show h = _ from rfl, ← Category.assoc, tensorToCopower_one]
    exact endpoint 0 s H.property.2
  · ext n ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- The actual component maps represent the same map of spaces whenever their
refinements agree in the original ordinary component index. -/
theorem schemeComponentMap_eq_of_componentMap_eq {a b : ConnectedAffineSplitEtaleIndex X}
    {r s : a ⟶ b} (h : componentMap r.hom = componentMap s.hom) :
    toKanHomotopyCategory.map ((connectedSplitComponents X).map r) =
      toKanHomotopyCategory.map ((connectedSplitComponents X).map s) := by
  have h' := (componentMap_eq_iff_schemeHomotopies X r s).1 h
  clear h
  induction h' with
  | rel _ _ hH =>
    obtain ⟨H⟩ := hH
    exact map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
      (fun {_ _} _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi)
      (schemeComponentHomotopy X H)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₀ ih₁ => exact ih₀.trans ih₁

/-- The original ordinary component index restricted to the connected affine stages. -/
def connectedRefinementStages : ObjectProperty (ComponentCategory.{u} (SplitEtaleIndex X)) :=
  fun a ↦ IsConnectedAffineHypercover X (show SplitEtaleIndex X from a)

private abbrev strictStage (a : (connectedRefinementStages X).FullSubcategory) :
    ConnectedAffineSplitEtaleIndex X := ⟨a.obj, a.property⟩

/-- The ordinary class of an original strict refinement of connected affine stages. -/
def strictToRefinementClass : ConnectedAffineSplitEtaleIndex X ⥤
    (connectedRefinementStages X).FullSubcategory where
  obj a := ⟨SimplicialComponents.of a.obj, a.property⟩
  map f := ObjectProperty.homMk (componentMap f.hom)
  map_id a := ObjectProperty.hom_ext _ (componentMap_id a.obj)
  map_comp f g := ObjectProperty.hom_ext _ (componentMap_comp f.hom g.hom)

private theorem exists_strict_refinement {a b : (connectedRefinementStages X).FullSubcategory}
    (f : a ⟶ b) : ∃ r : strictStage X a ⟶ strictStage X b, componentMap r.hom = f.hom := by
  obtain ⟨r, hr⟩ := componentMap_surjective (strictStage X a).obj (strictStage X b).obj f.hom
  exact ⟨ObjectProperty.homMk r, hr⟩

private def componentClassMap {a b : (connectedRefinementStages X).FullSubcategory} (f : a ⟶ b) :
    toKanHomotopyCategory.obj ((connectedSplitComponents X).obj (strictStage X a)) ⟶
      toKanHomotopyCategory.obj ((connectedSplitComponents X).obj (strictStage X b)) :=
  toKanHomotopyCategory.map ((connectedSplitComponents X).map (exists_strict_refinement X f).choose)

private theorem componentClassMap_eq {a b : (connectedRefinementStages X).FullSubcategory}
    (f : a ⟶ b) (r : strictStage X a ⟶ strictStage X b) (hr : componentMap r.hom = f.hom) :
    componentClassMap X f = toKanHomotopyCategory.map ((connectedSplitComponents X).map r) :=
  schemeComponentMap_eq_of_componentMap_eq X ((exists_strict_refinement X f).choose_spec.trans hr.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise scheme components descend to the original ordinary homotopy quotient
on the connected affine stages, with values in the homotopy category of spaces. -/
def schemeComponentsOnRefinementClasses :
    (connectedRefinementStages X).FullSubcategory ⥤ KanHomotopyCategory.{u} where
  obj a := toKanHomotopyCategory.obj ((connectedSplitComponents X).obj (strictStage X a))
  map f := componentClassMap X f
  map_id a := by
    let r : strictStage X a ⟶ strictStage X a := 𝟙 _
    have h : componentMap r.hom = InducedCategory.Hom.hom (𝟙 a) :=
      componentMap_id (strictStage X a).obj
    rw [componentClassMap_eq X (𝟙 a) r h]
    dsimp only [r]
    exact (congrArg toKanHomotopyCategory.map ((connectedSplitComponents X).map_id _)).trans
      (toKanHomotopyCategory.map_id _)
  map_comp {a b c} f g := by
    obtain ⟨r, hr⟩ := exists_strict_refinement X f
    obtain ⟨s, hs⟩ := exists_strict_refinement X g
    have h : componentMap (InducedCategory.Hom.hom (r ≫ s)) =
        InducedCategory.Hom.hom (f ≫ g) := by
      rw [ObjectProperty.FullSubcategory.comp_hom, componentMap_comp, hr, hs]
      rfl
    rw [componentClassMap_eq X f r hr, componentClassMap_eq X g s hs,
      componentClassMap_eq X (f ≫ g) (r ≫ s) h, Functor.map_comp, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Descending to refinement classes recovers the actual components on strict
refinements, with the same realized objects. -/
def schemeComponentsOnRefinementClassesIso :
    strictToRefinementClass X ⋙ schemeComponentsOnRefinementClasses X ≅
      connectedSplitComponents X ⋙ toKanHomotopyCategory :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {a b} r ↦ by
    change componentClassMap X ((strictToRefinementClass X).map r) ≫ 𝟙 _ =
      𝟙 _ ≫ toKanHomotopyCategory.map ((connectedSplitComponents X).map r)
    rw [Category.comp_id, Category.id_comp]
    exact componentClassMap_eq X ((strictToRefinementClass X).map r) r rfl)

end HigherToposTheory.EtaleSchemeComponents
