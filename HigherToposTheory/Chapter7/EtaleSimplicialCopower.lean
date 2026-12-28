module

public import HigherToposTheory.Chapter7.EtaleConnectedSimplicialRealization
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Degreewise copowers of simplicial étale schemes

The copy at a parameter simplex is an actual coproduct summand over the base.
Realization preserves these coproducts, as does the scheme component functor.
The comparison maps retain every parameter simplex.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SimplicialCopower

set_option backward.isDefEq.respectTransparency false

universe u v

variable {D : Type v} [Category.{u} D] [HasCoproducts.{u} D]

/-- The coproduct in each degree, indexed by the simplices of the parameter. -/
def copower (U : SimplexCategoryᵒᵖ ⥤ D) (K : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ D where
  obj n := ∐ fun _ : K.obj n ↦ U.obj n
  map {n m} f := Sigma.desc (f := fun _ : K.obj n ↦ U.obj n) fun t ↦
    U.map f ≫ Sigma.ι (fun _ : K.obj m ↦ U.obj m) (K.map f t)
  map_id n := by
    apply Sigma.hom_ext
    intro t
    simp
  map_comp f g := by
    apply Sigma.hom_ext
    intro t
    simp only [Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc_assoc,
      Functor.map_comp]
    rfl

/-- The inclusion of the copy at a specified parameter simplex. -/
abbrev leg (U : SimplexCategoryᵒᵖ ⥤ D) {K : SSet.{u}} {n : SimplexCategoryᵒᵖ} (t : K.obj n) :
    U.obj n ⟶ (copower U K).obj n := Sigma.ι (fun _ : K.obj n ↦ U.obj n) t

@[reassoc (attr := simp)]
theorem leg_map (U : SimplexCategoryᵒᵖ ⥤ D) {K : SSet.{u}} {n m : SimplexCategoryᵒᵖ}
    (t : K.obj n) (f : n ⟶ m) :
    leg U t ≫ (copower U K).map f = U.map f ≫ leg U (K.map f t) := by
  exact Sigma.ι_comp_desc _ t

/-- Extend a map on every copy of the source diagram. -/
def mapDiagram {U V : SimplexCategoryᵒᵖ ⥤ D} (g : U ⟶ V) (K : SSet.{u}) :
    copower U K ⟶ copower V K where
  app n := Sigma.desc (f := fun _ : K.obj n ↦ U.obj n) fun t ↦ g.app n ≫ leg V t
  naturality n m f := by
    apply Sigma.hom_ext
    intro t
    rw [← Category.assoc (Sigma.ι _ t) (Sigma.desc _)]
    change leg U t ≫ (copower U K).map f ≫ _ = _
    rw [leg_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc,
      Category.assoc, leg_map, ← Category.assoc, ← Category.assoc, g.naturality]

@[reassoc (attr := simp)]
theorem leg_mapDiagram {U V : SimplexCategoryᵒᵖ ⥤ D} (g : U ⟶ V) (K : SSet.{u})
    {n : SimplexCategoryᵒᵖ} (t : K.obj n) :
    leg U t ≫ (mapDiagram g K).app n = g.app n ≫ leg V t := Sigma.ι_comp_desc _ t

/-- Copowers take isomorphisms of diagrams to isomorphisms. -/
def mapDiagramIso {U V : SimplexCategoryᵒᵖ ⥤ D} (e : U ≅ V) (K : SSet.{u}) :
    copower U K ≅ copower V K where
  hom := mapDiagram e.hom K
  inv := mapDiagram e.inv K
  hom_inv_id := by
    ext n : 1
    apply Sigma.hom_ext
    intro t
    change leg U t ≫ (mapDiagram e.hom K).app n ≫ (mapDiagram e.inv K).app n = leg U t ≫ 𝟙 _
    rw [leg_mapDiagram_assoc, leg_mapDiagram, ← Category.assoc, Iso.hom_inv_id_app,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    ext n : 1
    apply Sigma.hom_ext
    intro t
    change leg V t ≫ (mapDiagram e.inv K).app n ≫ (mapDiagram e.hom K).app n = leg V t ≫ 𝟙 _
    rw [leg_mapDiagram_assoc, leg_mapDiagram, ← Category.assoc, Iso.inv_hom_id_app,
      Category.id_comp, Category.comp_id]

/-- Restrict a parameter by a simplicial map. -/
def mapParameter (U : SimplexCategoryᵒᵖ ⥤ D) {K L : SSet.{u}} (g : K ⟶ L) :
    copower U K ⟶ copower U L where
  app n := Sigma.desc (f := fun _ : K.obj n ↦ U.obj n) fun t ↦ leg U (g.app n t)
  naturality n m f := by
    apply Sigma.hom_ext
    intro t
    rw [← Category.assoc (Sigma.ι _ t) (Sigma.desc _)]
    change leg U t ≫ (copower U K).map f ≫ _ = _
    rw [leg_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, leg_map]
    exact congrArg (fun s ↦ U.map f ≫ leg U s) (ConcreteCategory.congr_hom (g.naturality f) t)

@[reassoc (attr := simp)]
theorem leg_mapParameter (U : SimplexCategoryᵒᵖ ⥤ D) {K L : SSet.{u}} (g : K ⟶ L)
    {n : SimplexCategoryᵒᵖ} (t : K.obj n) :
    leg U t ≫ (mapParameter U g).app n = leg U (g.app n t) := Sigma.ι_comp_desc _ t

@[reassoc]
theorem mapParameter_mapDiagram {U V : SimplexCategoryᵒᵖ ⥤ D} (g : U ⟶ V)
    {K L : SSet.{u}} (i : K ⟶ L) :
    mapParameter U i ≫ mapDiagram g L = mapDiagram g K ≫ mapParameter V i := by
  ext n : 1
  apply Sigma.hom_ext
  intro t
  change leg U t ≫ (mapParameter U i).app n ≫ (mapDiagram g L).app n =
    leg U t ≫ (mapDiagram g K).app n ≫ (mapParameter V i).app n
  rw [leg_mapParameter_assoc, leg_mapDiagram, leg_mapDiagram_assoc, leg_mapParameter]

/-- The endpoint inclusion specified by a vertex of the parameter. -/
def atVertex (U : SimplexCategoryᵒᵖ ⥤ D) {K : SSet.{u}} (x : K _⦋0⦌) :
    U ⟶ copower U K where
  app n := leg U ((SSet.const x (X := Δ[0])).app n
    (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)))
  naturality n m f := by
    rw [leg_map]
    congr 2
    change K.map (m.unop.const _ 0).op x = K.map f (K.map (n.unop.const _ 0).op x)
    rw [← CategoryTheory.comp_apply, ← K.map_comp]
    rfl

@[reassoc]
theorem atVertex_mapDiagram {U V : SimplexCategoryᵒᵖ ⥤ D} (g : U ⟶ V)
    {K : SSet.{u}} (x : K _⦋0⦌) :
    atVertex U x ≫ mapDiagram g K = g ≫ atVertex V x :=
  NatTrans.ext (by funext n; exact leg_mapDiagram g K _)

variable {E : Type*} [Category.{u} E] [HasCoproducts.{u} E]

set_option backward.isDefEq.respectTransparency false in
/-- A coproduct-preserving functor commutes with the degreewise copower. -/
def comparison (F : D ⥤ E) [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F]
    (U : SimplexCategoryᵒᵖ ⥤ D) (K : SSet.{u}) :
    copower (U ⋙ F) K ≅ copower U K ⋙ F :=
  NatIso.ofComponents (fun n ↦ (PreservesCoproduct.iso F (fun _ : K.obj n ↦ U.obj n)).symm)
    (fun {n m} f ↦ by
      apply Sigma.hom_ext
      intro t
      rw [leg_map_assoc]
      change F.map (U.map f) ≫ Sigma.ι (fun _ : K.obj m ↦ F.obj (U.obj m)) (K.map f t) ≫
          sigmaComparison F (fun _ : K.obj m ↦ U.obj m) =
        Sigma.ι (fun _ : K.obj n ↦ F.obj (U.obj n)) t ≫
          sigmaComparison F (fun _ : K.obj n ↦ U.obj n) ≫ F.map ((copower U K).map f)
      rw [ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc, ← F.map_comp, ← F.map_comp, leg_map])

/-- The comparison reads each actual coproduct inclusion. -/
@[reassoc (attr := simp)]
theorem leg_comparison (F : D ⥤ E) [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F]
    (U : SimplexCategoryᵒᵖ ⥤ D) {K : SSet.{u}} {n : SimplexCategoryᵒᵖ} (t : K.obj n) :
    leg (U ⋙ F) t ≫ (comparison F U K).hom.app n = F.map (leg U t) :=
  ι_comp_sigmaComparison F (fun _ : K.obj n ↦ U.obj n) t

/-- The two maps of each endpoint agree under the comparison. -/
@[reassoc]
theorem atVertex_comparison (F : D ⥤ E) [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F]
    (U : SimplexCategoryᵒᵖ ⥤ D) {K : SSet.{u}} (x : K _⦋0⦌) :
    atVertex (U ⋙ F) x ≫ (comparison F U K).hom = Functor.whiskerRight (atVertex U x) F :=
  NatTrans.ext (by funext n; exact leg_comparison F U _)

@[reassoc]
theorem mapParameter_comparison (F : D ⥤ E) [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F]
    (U : SimplexCategoryᵒᵖ ⥤ D) {K L : SSet.{u}} (i : K ⟶ L) :
    mapParameter (U ⋙ F) i ≫ (comparison F U L).hom =
      (comparison F U K).hom ≫ Functor.whiskerRight (mapParameter U i) F := by
  ext n : 1
  apply Sigma.hom_ext
  intro t
  change leg (U ⋙ F) t ≫ (mapParameter (U ⋙ F) i).app n ≫ (comparison F U L).hom.app n =
    leg (U ⋙ F) t ≫ (comparison F U K).hom.app n ≫ F.map ((mapParameter U i).app n)
  rw [leg_mapParameter_assoc, leg_comparison, leg_comparison_assoc, ← F.map_comp, leg_mapParameter]

end HigherToposTheory.SimplicialCopower

namespace HigherToposTheory.EtaleSchemeComponents

open AlgebraicGeometry SimplicialCopower

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Connected components of étale schemes preserve their actual coproducts. -/
instance components_preservesCoproducts (X : Scheme.{u}) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (components X) := by
  let (U : I → X.Etale) : PreservesColimit (Discrete.functor U) (components X) := by
    apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct U)
    refine (isColimitMapCoconeCofanMkEquiv (components X) U (Sigma.ι U)).symm ?_
    apply Nonempty.some
    apply (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
    change Function.Bijective (fun z : Σ i, ConnectedComponents (U i).left ↦
      (components X).map (Sigma.ι U z.1) z.2)
    have h : (fun z : Σ i, ConnectedComponents (U i).left ↦
        (components X).map (Sigma.ι U z.1) z.2) = coproductEquiv U := by
      funext z
      exact (coproductEquiv_apply U z.1 z.2).symm
    rw [h]
    exact (coproductEquiv U).bijective
  exact preservesColimitsOfShape_of_discrete (components X)

/-- Realization commutes with the degreewise copower in the actual étale slice. -/
abbrev realizeCopowerIso (X : Scheme.{u})
    (U : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} (SmallEtaleLimitSite.Site X)) (K : SSet.{u}) :=
  @comparison.{u, u + 1, u + 1} _ _
    (FormalCoproduct.instHasCoproducts.{u, u, u} (C := SmallEtaleLimitSite.Site X)) _ _ _
    (realize X)
    (fun I ↦ FormalCoproduct.instPreservesColimitsOfShapeDiscreteObjFunctorEval.{u, u, u, u, u + 1}
      I (SmallEtaleLimitSite.inclusion X)) U K

/-- The component diagram of the actual scheme copower is the copower of component diagrams. -/
abbrev componentsCopowerIso (X : Scheme.{u}) (U : SimplexCategoryᵒᵖ ⥤ X.Etale) (K : SSet.{u}) :
    copower (U ⋙ components X) K ≅ copower U K ⋙ components X :=
  comparison (components X) U K

end HigherToposTheory.EtaleSchemeComponents
