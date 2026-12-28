module

public import HigherToposTheory.Chapter7.PresheafSimplicialCopower
public import HigherToposTheory.Chapter7.VerdierMarkedIndex
import all HigherToposTheory.Chapter7.EtaleConnectedSimplicialRealization
import all HigherToposTheory.Chapter7.VerdierMarkedIndex
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections

/-!
# Homotopies of connected affine étale refinements

The fixed-augmentation tensor families correspond to scheme maps out of the
actual degreewise coproduct, with the same endpoint refinements.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.EtaleSchemeComponents

open HypercoverIndex HypercoverFiniteRefinement SmallEtaleLimitSite SimplicialCopower

universe u

local instance (X : Scheme.{u}) : HasCoproducts.{u} (FormalCoproduct.{u} (Site X)) :=
  FormalCoproduct.instHasCoproducts.{u, u, u}

variable (X : Scheme.{u})

private abbrev stages (a : SplitEtaleIndex X) :=
  (formalStages (topology X) (⊤_ (Site X))).obj a

private abbrev stagesIso (a : SplitEtaleIndex X) :=
  (formalStagesYonedaIso (topology X) (⊤_ (Site X))).app a

private abbrev chartYoneda : FormalCoproduct.{u} (Site X) ⥤ ((Site X)ᵒᵖ ⥤ Type u) :=
  FormalCoproduct.yoneda

local instance chartYonedaPreserves (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (FormalCoproduct.yoneda : FormalCoproduct.{u} (Site X) ⥤ (Site X)ᵒᵖ ⥤ Type u) :=
  FormalCoproduct.instPreservesColimitsOfShapeDiscreteObjFunctorEval.{u, u, u, u, u + 1}
    I (yoneda (C := Site X))

private def cylinderYonedaIso (a : SplitEtaleIndex X) (K : SSet.{u}) :
    copower (stages X a) K ⋙ chartYoneda X ≅ levels (presheafTensor a.obj.left K) :=
  (comparison (chartYoneda X) (stages X a) K).symm ≪≫
    mapDiagramIso (stagesIso X a) K ≪≫ tensorIso a.obj.left K

private theorem connectedCopower {U : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} (Site X)}
    (hU : connectedFormalDiagrams X U) (K : SSet.{u}) :
    connectedFormalDiagrams X (copower U K) := by
  intro n
  apply connectedFormalStage_of_iso X (FormalCoproduct.coproductIsoCofanPt _ _)
  exact fun p ↦ hU n p.2

private abbrev formalCylinder (a : ConnectedAffineSplitEtaleIndex X) (K : SSet.{u}) :
    (connectedFormalDiagrams X).FullSubcategory :=
  ⟨copower (stages X a.obj) K, connectedCopower X (connectedFormalStages X a.obj a.property) K⟩

private abbrev connectedStage (a : ConnectedAffineSplitEtaleIndex X) :
    (connectedFormalDiagrams X).FullSubcategory :=
  ⟨stages X a.obj, connectedFormalStages X a.obj a.property⟩

private abbrev flipFF :
    (flipLevels (C := Site X)).FullyFaithful :=
  (Functor.flipping : (Site X)ᵒᵖ ⥤ SSet.{u} ≌
    SimplexCategoryᵒᵖ ⥤ (Site X)ᵒᵖ ⥤ Type u).fullyFaithfulFunctor

private abbrev yonedaFF :=
  (formalYonedaFullyFaithful (C := Site X)).whiskeringRight SimplexCategoryᵒᵖ

private def overTerminal {a b : SplitEtaleIndex X} (K : SSet.{u}) :
    {f : presheafTensor a.obj.left K ⟶ b.obj.left //
      f ≫ b.obj.hom = presheafTensorFst a.obj.left K ≫ a.obj.hom} ≃
      (presheafTensor a.obj.left K ⟶ b.obj.left) where
  toFun f := f.val
  invFun f := ⟨f, by ext V n x; exact terminalIsTerminal.hom_ext _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A parameter family in the original fixed-augmentation mapping complex corresponds
to a simplicial map of actual étale schemes out of the parameter copower. -/
def schemeFamilyEquiv (a b : ConnectedAffineSplitEtaleIndex X) (K : SSet.{u}) :
    (K ⟶ (a.obj ⟶[SSet.{u}] b.obj)) ≃
      (copower ((connectedSplitSchemeDiagram X).obj a) K ⟶ (connectedSplitSchemeDiagram X).obj b) :=
  (familyEquiv a.obj b.obj K).trans <| (overTerminal X K).trans <|
    (flipFF X).homEquiv.trans <|
    (Iso.homCongr (cylinderYonedaIso X a.obj K).symm (stagesIso X b.obj).symm).trans <|
    (yonedaFF X).homEquiv.symm.trans <|
    ((connectedFormalDiagrams X).fullyFaithfulι.homEquiv
      (X := formalCylinder X a K) (Y := connectedStage X b)).symm.trans <|
    (realizeConnectedDiagramsFullyFaithful X).homEquiv.trans <|
    Iso.homCongr (realizeCopowerIso X (stages X a.obj) K).symm (Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem cylinderYonedaIso_atVertex (a : SplitEtaleIndex X) {K : SSet.{u}} (x : K _⦋0⦌) :
    Functor.whiskerRight (atVertex (stages X a) x) (chartYoneda X) ≫
      (cylinderYonedaIso X a K).hom =
        (stagesIso X a).hom ≫ (flipLevels (C := Site X)).map (atTensorVertex a.obj.left K x) := by
  rw [← atVertex_comparison (chartYoneda X), cylinderYonedaIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact (atVertex_mapDiagram_assoc (stagesIso X a).hom x _).trans
    (congrArg ((stagesIso X a).hom ≫ ·) (atVertex_tensorIso a.obj.left K x))

set_option backward.isDefEq.respectTransparency false in
/-- Realization reads a parameter vertex as the original strict refinement. -/
theorem schemeFamilyEquiv_atVertex {a b : ConnectedAffineSplitEtaleIndex X}
    {K : SSet.{u}} (h : K ⟶ (a.obj ⟶[SSet.{u}] b.obj)) (x : K _⦋0⦌)
    (r : a ⟶ b)
    (hr : atTensorVertex a.obj.obj.left K x ≫ (familyEquiv a.obj b.obj K h).val =
      r.hom.hom.left) :
    atVertex ((connectedSplitSchemeDiagram X).obj a) x ≫ schemeFamilyEquiv X a b K h =
      (connectedSplitSchemeDiagram X).map r := by
  let e := cylinderYonedaIso X a.obj K
  let f := (flipLevels (C := Site X)).map (familyEquiv a.obj b.obj K h).val
  let g := (yonedaFF X).preimage (e.hom ≫ f ≫ (stagesIso X b.obj).inv)
  let r' := (formalStages (topology X) (⊤_ (Site X))).map r.hom
  have hg : atVertex (stages X a.obj) x ≫ g = r' := by
    apply (yonedaFF X).map_injective
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
    change Functor.whiskerRight (atVertex (stages X a.obj) x) (chartYoneda X) ≫
      e.hom ≫ f ≫ (stagesIso X b.obj).inv = Functor.whiskerRight r' (chartYoneda X)
    rw [cylinderYonedaIso_atVertex_assoc, ← Functor.map_comp_assoc, hr]
    have hr' := (formalStagesYonedaIso (topology X) (⊤_ (Site X))).hom.naturality r.hom
    change Functor.whiskerRight r' (chartYoneda X) ≫ (stagesIso X b.obj).hom =
      (stagesIso X a.obj).hom ≫ (flipLevels (C := Site X)).map r.hom.hom.left at hr'
    rw [← Category.assoc, ← hr', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change atVertex (stages X a.obj ⋙ realize X) x ≫
    (realizeCopowerIso X (stages X a.obj) K).hom ≫
    Functor.whiskerRight g (realize X) ≫ 𝟙 _ = Functor.whiskerRight r' (realize X)
  rw [Category.comp_id, atVertex_comparison_assoc]
  ext n : 1
  change (realize X).map ((atVertex (stages X a.obj) x).app n) ≫ (realize X).map (g.app n) =
    (realize X).map (r'.app n)
  rw [← Functor.map_comp]
  exact (realize X).congr_map (NatTrans.congr_app hg n)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem cylinderYonedaIso_parameter (a : SplitEtaleIndex X) {K L : SSet.{u}} (i : K ⟶ L) :
    Functor.whiskerRight (mapParameter (stages X a) i) (chartYoneda X) ≫
      (cylinderYonedaIso X a L).hom =
        (cylinderYonedaIso X a K).hom ≫
          (flipLevels (C := Site X)).map (presheafTensorMapRight a.obj.left i) := by
  apply (cancel_epi (comparison (chartYoneda X) (stages X a) K).hom).1
  rw [← Category.assoc, ← mapParameter_comparison]
  simp only [cylinderYonedaIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  change mapParameter (stages X a ⋙ chartYoneda X) i ≫
    mapDiagram (stagesIso X a).hom L ≫ (tensorIso a.obj.left L).hom =
      mapDiagram (stagesIso X a).hom K ≫ (tensorIso a.obj.left K).hom ≫ _
  rw [mapParameter_mapDiagram_assoc]
  exact congrArg (mapDiagram (stagesIso X a).hom K ≫ ·) (mapParameter_tensorIso a.obj.left K i)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme readback commutes with restriction of a parameter, including a relative
side or boundary. -/
theorem schemeFamilyEquiv_parameter {a b : ConnectedAffineSplitEtaleIndex X}
    {K L : SSet.{u}} (i : K ⟶ L) (h : L ⟶ (a.obj ⟶[SSet.{u}] b.obj)) :
    schemeFamilyEquiv X a b K (i ≫ h) =
      mapParameter ((connectedSplitSchemeDiagram X).obj a) i ≫ schemeFamilyEquiv X a b L h := by
  let g {M : SSet.{u}} (p : M ⟶ (a.obj ⟶[SSet.{u}] b.obj)) :=
    (yonedaFF X).preimage ((cylinderYonedaIso X a.obj M).hom ≫
      (flipLevels (C := Site X)).map (familyEquiv a.obj b.obj M p).val ≫ (stagesIso X b.obj).inv)
  have hg : g (i ≫ h) = mapParameter (stages X a.obj) i ≫ g h := by
    apply (yonedaFF X).map_injective
    rw [Functor.map_comp]
    let Y := (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (chartYoneda X)
    change Y.map _ = Functor.whiskerRight (mapParameter (stages X a.obj) i) (chartYoneda X) ≫
      Y.map _
    dsimp only [g]
    rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage,
      cylinderYonedaIso_parameter_assoc, familyEquiv_parameter, Functor.map_comp, Category.assoc]
  change (realizeCopowerIso X (stages X a.obj) K).hom ≫
    Functor.whiskerRight (g (i ≫ h)) (realize X) ≫ 𝟙 _ =
    mapParameter (stages X a.obj ⋙ realize X) i ≫ (realizeCopowerIso X (stages X a.obj) L).hom ≫
      Functor.whiskerRight (g h) (realize X) ≫ 𝟙 _
  rw [hg, mapParameter_comparison_assoc, Category.comp_id, Category.comp_id]
  ext n : 1
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.map_comp]

/-- Families extending a prescribed side correspond to actual scheme families extending
the realization of that same side. -/
def schemeRelativeFamilyEquiv {a b : ConnectedAffineSplitEtaleIndex X}
    {K L : SSet.{u}} (i : K ⟶ L) (k : K ⟶ (a.obj ⟶[SSet.{u}] b.obj)) :
    {h : L ⟶ (a.obj ⟶[SSet.{u}] b.obj) // i ≫ h = k} ≃
      {H : copower ((connectedSplitSchemeDiagram X).obj a) L ⟶
        (connectedSplitSchemeDiagram X).obj b //
        mapParameter ((connectedSplitSchemeDiagram X).obj a) i ≫ H =
          schemeFamilyEquiv X a b K k} :=
  (schemeFamilyEquiv X a b L).subtypeEquiv (fun h ↦ by
    rw [← schemeFamilyEquiv_parameter]
    exact (schemeFamilyEquiv X a b K).apply_eq_iff_eq.symm)

private theorem atTensorVertex_const (a : SplitEtaleIndex X) {K : SSet.{u}} (x : K _⦋0⦌) :
    atTensorVertex a.obj.left K x = presheafTensorPoint a.obj.left ≫
      presheafTensorMapRight a.obj.left (SSet.const x : Δ[0] ⟶ K) := by
  unfold atTensorVertex presheafTensorPoint
  ext V n w
  rfl

/-- The realized family reads the vertex of its original mapping complex. -/
theorem schemeFamilyEquiv_vertex {a b : ConnectedAffineSplitEtaleIndex X}
    {K : SSet.{u}} (h : K ⟶ (a.obj ⟶[SSet.{u}] b.obj)) (x : K _⦋0⦌)
    (r : a ⟶ b) (hr : h.app (op ⦋0⦌) x = vertexEquiv a.obj b.obj r.hom) :
    atVertex ((connectedSplitSchemeDiagram X).obj a) x ≫ schemeFamilyEquiv X a b K h =
      (connectedSplitSchemeDiagram X).map r := by
  apply schemeFamilyEquiv_atVertex
  rw [atTensorVertex_const, Category.assoc, ← familyEquiv_parameter]
  have hpoint : (SSet.const x : Δ[0] ⟶ K) ≫ h = VerdierClasses.vertexMap r.hom := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact hr.trans (Equiv.apply_symm_apply _ _).symm
  rw [hpoint, VerdierClasses.familyEquiv_vertex, ← Category.assoc]
  rfl

/-- A genuine scheme cylinder over the base with the specified two endpoint refinements. -/
@[expose]
def SchemeRefinementHomotopy {a b : ConnectedAffineSplitEtaleIndex X} (r s : a ⟶ b) :=
  { H : copower ((connectedSplitSchemeDiagram X).obj a) Δ[1] ⟶
      (connectedSplitSchemeDiagram X).obj b //
    atVertex ((connectedSplitSchemeDiagram X).obj a)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) ≫ H = (connectedSplitSchemeDiagram X).map r ∧
    atVertex ((connectedSplitSchemeDiagram X).obj a)
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) ≫ H = (connectedSplitSchemeDiagram X).map s }

private theorem atEdgeVertex {M : SSet.{u}} (h : (Δ[1] : SSet.{u}) ⟶ M) (j : Fin 2) :
    h.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ j)) = M.δ j (SSet.yonedaEquiv h) := by
  rw [← SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]

/-- Edges of the original mapping complex are exactly actual scheme homotopies of refinements. -/
theorem nonempty_schemeRefinementHomotopy_iff {a b : ConnectedAffineSplitEtaleIndex X}
    (r s : a ⟶ b) :
    Nonempty (SchemeRefinementHomotopy X r s) ↔
      Nonempty ((a.obj ⟶[SSet.{u}] b.obj).Edge
        (vertexEquiv a.obj b.obj r.hom) (vertexEquiv a.obj b.obj s.hom)) := by
  constructor
  · rintro ⟨H⟩
    let h := (schemeFamilyEquiv X a b Δ[1]).symm H.val
    have hh : schemeFamilyEquiv X a b Δ[1] h = H.val := Equiv.apply_symm_apply _ _
    have endpoint (j : Fin 2) (f : a ⟶ b)
        (hf : atVertex ((connectedSplitSchemeDiagram X).obj a)
          (SSet.yonedaEquiv (stdSimplex.δ j)) ≫ H.val = (connectedSplitSchemeDiagram X).map f) :
        (a.obj ⟶[SSet.{u}] b.obj).δ j (SSet.yonedaEquiv h) = vertexEquiv a.obj b.obj f.hom := by
      let x := h.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ j))
      let f' : a ⟶ b := ObjectProperty.homMk ((vertexEquiv a.obj b.obj).symm x)
      have hx : x = vertexEquiv a.obj b.obj f'.hom := (Equiv.apply_symm_apply _ _).symm
      have he := schemeFamilyEquiv_vertex X h _ f' hx
      rw [hh, hf] at he
      have hff : f = f' := (connectedSplitSchemeDiagramFullyFaithful X).map_injective he
      rw [← atEdgeVertex, hff]
      exact hx
    exact ⟨Edge.mk (SSet.yonedaEquiv h) (endpoint 1 r H.property.1) (endpoint 0 s H.property.2)⟩
  · rintro ⟨e⟩
    let h := SSet.yonedaEquiv.symm e.edge
    have hh : SSet.yonedaEquiv h = e.edge := Equiv.apply_symm_apply _ _
    exact ⟨⟨schemeFamilyEquiv X a b Δ[1] h,
      schemeFamilyEquiv_vertex X h _ r (by rw [atEdgeVertex, hh]; exact e.src_eq),
      schemeFamilyEquiv_vertex X h _ s (by rw [atEdgeVertex, hh]; exact e.tgt_eq)⟩⟩

open VerdierClasses

/-- The original ordinary component index identifies exactly the equivalence relation
generated by actual simplicial scheme homotopies on connected affine refinements. -/
theorem componentMap_eq_iff_schemeHomotopies {a b : ConnectedAffineSplitEtaleIndex X}
    (r s : a ⟶ b) :
    componentMap r.hom = componentMap s.hom ↔
      Relation.EqvGen (fun f g : a ⟶ b ↦ Nonempty (SchemeRefinementHomotopy X f g)) r s := by
  change SSet.π₀.mk (vertexEquiv a.obj b.obj r.hom) = SSet.π₀.mk (vertexEquiv a.obj b.obj s.hom) ↔ _
  rw [SSet.π₀.mk_eq_mk_iff]
  let back (x : (a.obj ⟶[SSet.{u}] b.obj) _⦋0⦌) : a ⟶ b :=
    ObjectProperty.homMk ((vertexEquiv a.obj b.obj).symm x)
  have hb (x) : vertexEquiv a.obj b.obj (back x).hom = x := Equiv.apply_symm_apply _ _
  have hb' (f : a ⟶ b) : back (vertexEquiv a.obj b.obj f.hom) = f := by
    apply ObjectProperty.hom_ext
    exact Equiv.symm_apply_apply _ _
  constructor
  · intro h
    have step {x y} (hxy : Relation.EqvGen (SSet.π₀Rel (X := a.obj ⟶[SSet.{u}] b.obj)) x y) :
        Relation.EqvGen (fun f g : a ⟶ b ↦ Nonempty (SchemeRefinementHomotopy X f g))
          (back x) (back y) := by
      induction hxy with
      | rel x y hp =>
        apply Relation.EqvGen.rel
        apply (nonempty_schemeRefinementHomotopy_iff X _ _).2
        rw [hb, hb]
        exact hp
      | refl x => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₀ ih₁ => exact .trans _ _ _ ih₀ ih₁
    simpa only [hb'] using step h
  · intro h
    induction h with
    | rel f g hp => exact .rel _ _ ((nonempty_schemeRefinementHomotopy_iff X f g).1 hp)
    | refl f => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₀ ih₁ => exact .trans _ _ _ ih₀ ih₁

end HigherToposTheory.EtaleSchemeComponents
