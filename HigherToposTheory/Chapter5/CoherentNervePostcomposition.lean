module

public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all LeanFormalizations.Quasicategories.EnrichedEquivalence

/-!
# Postcomposition on the nerve of an enriched category

The comparison in the geometric localization intertwines composition by a
specified edge with composition by its actual enriched point. It uses the
coherent counit on each Hom, so it also applies after a map out of the
coherent nerve, such as evaluation into a functor quasicategory.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap realizedHomMap vertex vertex_map)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe u v

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "N" => simplicialNerveFunctor
local notation "R" => coherentRealization
local notation "V" => coherentRealizationObjectsIso
local notation "vtx" => coherentNerveVertexEquiv
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

variable {C : SmallSimplicialCategory.{u}}

private abbrev counitHom {x y : ((N).obj C) _⦋0⦌} :
    (vertex R V x ⟶[SSet.{u}] vertex R V y) ⟶ (vtx C x ⟶[SSet.{u}] vtx C y) :=
  homMap (coherentRealizationAdjunction.counit.app C)
    (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm

/-- The comparison from the actual right mapping space of the coherent nerve
to the original enriched Hom, in the geometric localization. -/
def coherentNerveRightMappingToHom (x y : ((N).obj C) _⦋0⦌) :
    (Q).obj (RM x y) ⟶ (Q).obj (vtx C x ⟶[SSet.{u}] vtx C y) := by
  let p := coherentRightMappingProjection.app (RM x y)
  letI : IsIso ((Q).map p) := Localization.inverts Q simplicialGeometricWeakEquivalences p
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  exact inv ((Q).map p) ≫
    (Q).map (rightMappingRealization.map (rightMappingSpaceIso x y).inv) ≫
    (Q).map (coherentNerveRightMappingComposite x y)

private abbrev comparisonBeforeProjection (x y : ((N).obj C) _⦋0⦌) :=
  rightMappingRealization.map (rightMappingSpaceIso x y).inv ≫ coherentNerveRightMappingComposite x y

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem coherentNerveRightMappingToHom_projection (x y : ((N).obj C) _⦋0⦌) :
    (Q).map (coherentRightMappingProjection.app (RM x y)) ≫
      coherentNerveRightMappingToHom x y = (Q).map (comparisonBeforeProjection x y) := by
  rw [coherentNerveRightMappingToHom, IsIso.hom_inv_id_assoc, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A change of enriched category acts on the actual Hom objects in the
localization, even when only the individual Hom being compared is Kan. -/
@[reassoc]
theorem coherentNerveRightMappingToHom_naturality {D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (x y : ((N).obj C) _⦋0⦌) :
    (Q).map (RMMap ((N).map F) x y) ≫
      coherentNerveRightMappingToHom (((N).map F).app _ x) (((N).map F).app _ y) =
    coherentNerveRightMappingToHom x y ≫ (Q).map
      (homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm) := by
  let m := RMMap ((N).map F) x y
  let x' := ((N).map F).app (op ⦋0⦌) x
  let y' := ((N).map F).app (op ⦋0⦌) y
  let p := coherentRightMappingProjection.app (RM x y)
  let p' := coherentRightMappingProjection.app (RM x' y')
  let f := homMap F (coherentNerveVertexEquiv_naturality F x).symm
    (coherentNerveVertexEquiv_naturality F y).symm
  let : IsIso ((Q).map p) := Localization.inverts Q simplicialGeometricWeakEquivalences p
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  have hNat : p ≫ m = rightMappingRealization.map m ≫ p' :=
    (coherentRightMappingProjection.naturality m).symm
  have hComp : rightMappingRealization.map m ≫ comparisonBeforeProjection x' y' =
      comparisonBeforeProjection x y ≫ f := by
    apply (coherentRightMappingAdjunction.homEquiv _ _).injective
    have eqTranspose (z w : ((N).obj C) _⦋0⦌) :
        coherentRightMappingAdjunction.homEquiv _ _ (comparisonBeforeProjection z w) =
          ((rightMappingSpaceIso z w).inv ≫ (coherentNerveRightMappingIso z w).hom) := by
      rw [comparisonBeforeProjection, coherentRightMappingAdjunction.homEquiv_naturality_left,
        coherentNerveRightMappingIso_hom]
    have eqTranspose' :
        coherentRightMappingAdjunction.homEquiv _ _ (comparisonBeforeProjection x' y') =
          (rightMappingSpaceIso x' y').inv ≫ (coherentNerveRightMappingIso x' y').hom := by
      rw [comparisonBeforeProjection, coherentRightMappingAdjunction.homEquiv_naturality_left,
        coherentNerveRightMappingIso_hom]
    rw [coherentRightMappingAdjunction.homEquiv_naturality_left m (comparisonBeforeProjection x' y'),
      coherentRightMappingAdjunction.homEquiv_naturality_right (comparisonBeforeProjection x y) f,
      eqTranspose x y, eqTranspose']
    have hm : (rightMappingSpaceIso x y).hom ≫ m =
        rightMappingSpaceMap ((N).map F) x y ≫ (rightMappingSpaceIso x' y').hom :=
      (rightMappingSpaceIso_naturality ((N).map F) x y).symm
    apply (cancel_epi (rightMappingSpaceIso x y).hom).1
    rw [← Category.assoc, hm, Category.assoc, Iso.hom_inv_id_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact coherentNerveRightMappingIso_naturality x y F
  apply (cancel_epi ((Q).map p)).1
  change (Q).map p ≫ (Q).map m ≫ _ = (Q).map p ≫ coherentNerveRightMappingToHom x y ≫ _
  rw [coherentNerveRightMappingToHom_projection_assoc, ← Functor.map_comp_assoc, hNat,
    Functor.map_comp, Category.assoc, coherentNerveRightMappingToHom_projection,
    ← Functor.map_comp, ← Functor.map_comp, hComp]

/-- The comparison is invertible for each original Kan Hom. -/
theorem isIso_coherentNerveRightMappingToHom
    (x y : ((N).obj C) _⦋0⦌) [(vtx C x ⟶[SSet.{u}] vtx C y).KanComplex] :
    IsIso (coherentNerveRightMappingToHom x y) := by
  unfold coherentNerveRightMappingToHom
  have : IsIso ((Q).map (coherentNerveRightMappingComposite x y)) :=
    Localization.inverts Q simplicialGeometricWeakEquivalences _
      (coherentNerveRightMappingComposite_geometricWeakEquivalence x y)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveRightMappingToHom_eq_homotopy [((N).obj C).Quasicategory]
    (x y : ((N).obj C) _⦋0⦌) :
    coherentNerveRightMappingToHom x y =
      (rightMappingSpaceHomotopyIso x y).hom ≫ (Q).map counitHom := by
  let p := coherentRightMappingProjection.app (RM x y)
  let : IsIso ((Q).map p) := Localization.inverts Q simplicialGeometricWeakEquivalences p
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  apply (cancel_epi ((Q).map p)).1
  rw [coherentNerveRightMappingToHom, IsIso.hom_inv_id_assoc, ← Category.assoc ((Q).map p),
    rightMappingSpaceHomotopyIso_fac, rightMappingSpaceHomotopyComparison, Functor.map_comp,
    Category.assoc, ← Functor.map_comp, coherentNerveRightMappingComposite_eq_homMap,
    Functor.map_comp, Functor.map_comp]

private def intervalObject (i : Fin 2) : cosimplicialThickening.{u}.obj ⦋1⦌ :=
  SimplicialThickening.mk (ULift.up i)

private theorem stdInterval_vertex (i : Fin 2) :
    ((coherentRealizationStdSimplexIso.{u}.app ⦋1⦌).hom).obj
        (vertex R V (stdSimplex.obj₀Equiv.symm i)) = intervalObject i := by
  let t := (coherentRealizationStdSimplexIso.{u}.app ⦋1⦌).hom.obj
    (vertex R V (stdSimplex.obj₀Equiv.symm i))
  have hv := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
    (vertex R V (stdSimplex.obj₀Equiv.symm i))
  change ((V).hom.app (Δ[1] : SSet.{u})) (((V).inv.app (Δ[1] : SSet.{u})) _) =
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ t.as.down) at hv
  have he := Equiv.apply_symm_apply ((V).app (Δ[1] : SSet.{u})).toEquiv
    (stdSimplex.obj₀Equiv.symm i)
  change ((V).hom.app (Δ[1] : SSet.{u})) (((V).inv.app (Δ[1] : SSet.{u})) _) = _ at he
  rw [he] at hv
  apply congrArg (fun j : Fin 2 ↦ SimplicialThickening.mk (ULift.up j))
  exact congrArg stdSimplex.obj₀Equiv hv.symm

private theorem edge_endpoint {x y : ((N).obj C) _⦋0⦌} (e : Edge x y) :
    (yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      (yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y :=
  ⟨edgeYoneda_source e, edgeYoneda_target e⟩

private def markedNerveEdge {x y : ((N).obj C) _⦋0⦌} (e : Edge x y) :
    CoherentNerveEdge (vtx C x) (vtx C y) :=
  ⟨yonedaEquiv.symm e.edge, by
      rw [show stdSimplex.map (SimplexCategory.δ 1) = stdSimplex.δ (1 : Fin 2) from rfl,
        show stdSimplex.map (SimplexCategory.δ 0) = stdSimplex.δ (0 : Fin 2) from rfl,
        e.δ_one_yonedaEquiv_symm, e.δ_zero_yonedaEquiv_symm,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨rfl, rfl⟩⟩

/-- The original point of the enriched Hom, read from the actual edge. -/
def coherentNerveEdgePoint {x y : ((N).obj C) _⦋0⦌} (e : Edge x y) :
    𝟙_ SSet.{u} ⟶ (vtx C x ⟶[SSet.{u}] vtx C y) :=
  (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ (markedNerveEdge e))

/-- Regard a point of the original enriched Hom as a coherent nerve edge. -/
def coherentNerveSimplicialEdgeOfPoint {x y : ((N).obj C) _⦋0⦌}
    (p : 𝟙_ SSet.{u} ⟶ (vtx C x ⟶[SSet.{u}] vtx C y)) : Edge x y := by
  let f := coherentNerveEdgeOfPoint p
  refine ⟨SSet.yonedaEquiv f.val, ?_, ?_⟩
  · change ((N).obj C).map ((SimplexCategory.δ (1 : Fin 2)).op)
        (SSet.yonedaEquiv f.val) = x
    rw [SSet.yonedaEquiv_naturality]
    exact (vtx C).injective f.property.1
  · change ((N).obj C).map ((SimplexCategory.δ (0 : Fin 2)).op)
        (SSet.yonedaEquiv f.val) = y
    rw [SSet.yonedaEquiv_naturality]
    exact (vtx C).injective f.property.2

/-- Reading the edge of a point recovers the supplied enriched point. -/
@[simp]
theorem coherentNerveEdgePoint_ofPoint {x y : ((N).obj C) _⦋0⦌}
    (p : 𝟙_ SSet.{u} ⟶ (vtx C x ⟶[SSet.{u}] vtx C y)) :
    coherentNerveEdgePoint (coherentNerveSimplicialEdgeOfPoint p) = p := by
  let f := coherentNerveEdgeOfPoint p
  simp only [coherentNerveEdgePoint]
  apply (SSet.unitHomEquiv _).injective
  rw [Equiv.apply_symm_apply]
  rw [← show coherentNerveEdgeEquiv (vtx C x) (vtx C y) f = SSet.unitHomEquiv _ p from
    by dsimp only [f]; rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]]
  exact congrArg (coherentNerveEdgeEquiv (vtx C x) (vtx C y))
    (Subtype.ext (yonedaEquiv.symm_apply_apply f.val))

/-- The enriched point determines the original coherent nerve edge. -/
theorem coherentNerveEdgePoint_injective {x y : ((N).obj C) _⦋0⦌} :
    Function.Injective (coherentNerveEdgePoint (x := x) (y := y)) := by
  intro e e' h
  have he : markedNerveEdge e = markedNerveEdge e' :=
    (coherentNerveEdgeEquiv _ _).injective ((SSet.unitHomEquiv _).symm.injective h)
  apply Edge.ext
  exact yonedaEquiv.symm.injective (congrArg Subtype.val he)

set_option backward.isDefEq.respectTransparency false in
/-- Mapping a nerve edge applies the enriched functor to its original point. -/
theorem coherentNerveEdgePoint_naturality {D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {x y : ((N).obj C) _⦋0⦌} (e : Edge x y) :
    coherentNerveEdgePoint (e.map ((N).map F)) =
      coherentNerveEdgePoint e ≫ homMap F
        (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm := by
  let f := markedNerveEdge e
  let x' := ((N).map F).app (op ⦋0⦌) x
  let y' := ((N).map F).app (op ⦋0⦌) y
  let hx : vtx D x' = F.obj (vtx C x) := coherentNerveVertexEquiv_naturality F x
  let hy : vtx D y' = F.obj (vtx C y) := coherentNerveVertexEquiv_naturality F y
  suffices h : ∀ {a b : D} (ha : F.obj (vtx C x) = a) (hb : F.obj (vtx C y) = b)
      (g : CoherentNerveEdge a b), g.val = (f.map F).val →
        (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv a b g) =
          coherentNerveEdgePoint e ≫ homMap F ha hb by
    apply h hx.symm hy.symm
    change SSet.yonedaEquiv.symm (e.map ((N).map F)).edge =
      SSet.yonedaEquiv.symm e.edge ≫ (N).map F
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  intro a b ha hb g hg
  subst a b
  have hgf : g = f.map F := Subtype.ext hg
  rw [hgf, coherentNerveEdgeEquiv_naturality]
  apply (SSet.unitHomEquiv _).injective
  rw [Equiv.apply_symm_apply]
  simp only [homMap, eqToHom_refl, Category.comp_id]
  have hcomp : ∀ {K L : SSet.{u}} (p : 𝟙_ SSet.{u} ⟶ K) (k : K ⟶ L),
      SSet.unitHomEquiv L (p ≫ k) = k.app (op ⦋0⦌) (SSet.unitHomEquiv K p) := fun _ _ ↦ rfl
  rw [hcomp]
  dsimp only [coherentNerveEdgePoint]
  rw [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem edgePoint_counit {x y : ((N).obj C) _⦋0⦌} (e : Edge x y) :
    homotopyEnrichmentEdge e ≫ (Q).map (counitHom (x := x) (y := y)) =
      Functor.LaxMonoidal.ε Q ≫ (Q).map (coherentNerveEdgePoint e) := by
  let f := yonedaEquiv.symm e.edge
  let σ := (coherentRealizationStdSimplexIso.{u}.app ⦋1⦌).hom
  let p := coherentIntervalPathIso.{u}.hom
  let i₀ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let i₁ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  let j := (coherentRealizationStdSimplexIso.{u}.app ⦋1⦌).inv
  have hj (i : Fin 2) : j.obj (intervalObject i) = vertex R V (stdSimplex.obj₀Equiv.symm i) := by
    rw [← stdInterval_vertex]
    exact congrArg (fun k : (R).obj (Δ[1] : SSet.{u}) ⟶ (R).obj (Δ[1] : SSet.{u}) ↦
      k.obj (vertex R V (stdSimplex.obj₀Equiv.symm i)))
      (coherentRealizationStdSimplexIso.app ⦋1⦌).hom_inv_id
  let l := p ≫ homMap j (hj 0) (hj 1)
  have hterminal : hIntervalPoint = Functor.LaxMonoidal.ε Q ≫ (Q).map l :=
    (isTerminalLocalizedObj Q simplicialGeometricWeakEquivalences
      (isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide))).hom_ext _ _
  unfold homotopyEnrichmentEdge hEdgePoint hMap
  rw [hterminal]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 1
  apply congrArg (Q).map
  dsimp only [coherentNerveEdgePoint]
  rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
  let ε := coherentRealizationAdjunction.counit.app C
  have he : (coherentRealizationAdjunction.homEquiv _ _ ε) = 𝟙 _ :=
    (coherentRealizationAdjunction.homEquiv _ _).symm.injective (by
      rw [Equiv.symm_apply_apply, coherentRealizationAdjunction.homEquiv_counit,
        (R).map_id, Category.id_comp]
      rfl)
  have h : j ≫ (R).map f ≫ ε = yonedaEquiv f := by
    have g := coherentRealizationAdjunction_generator ε f
    rw [he] at g
    exact g.symm
  have hx : ((R).map f).obj (vertex R V i₀) = vertex R V x :=
    (vertex_map R V f i₀).trans (congrArg (vertex R V) (edge_endpoint e).1)
  have hy : ((R).map f).obj (vertex R V i₁) = vertex R V y :=
    (vertex_map R V f i₁).trans (congrArg (vertex R V) (edge_endpoint e).2)
  change (p ≫ homMap j (hj 0) (hj 1)) ≫ homMap ((R).map f) hx hy ≫ counitHom = _
  simp only [Category.assoc]
  congr 1
  have haux := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
    (show (R).map f ≫ ε = (R).map f ≫ ε from rfl) hx hy
    (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm
    ((congrArg ε.obj hx).trans (coherentNerveVertexEquiv_apply x).symm) ((congrArg ε.obj hy).trans (coherentNerveVertexEquiv_apply y).symm)
  rw [haux]
  exact LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp h (hj 0) (hj 1)
    ((congrArg ε.obj hx).trans (coherentNerveVertexEquiv_apply x).symm) ((congrArg ε.obj hy).trans (coherentNerveVertexEquiv_apply y).symm) _ _


private theorem localized_enrichedHomPostcompose (a : C) {b c : C}
    (p : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    homotopyHomPostcompose (C := simplicialGeometricHomotopyEnrichment C) a
      (Functor.LaxMonoidal.ε Q ≫ (Q).map p) =
      (Q).map (enrichedHomPostcompose a p) := by
  let X := a ⟶[SSet.{u}] b
  let Y := b ⟶[SSet.{u}] c
  rw [enrichedHomPostcompose_formula]
  change (ρ_ ((Q).obj X)).inv ≫ (Q).obj X ◁ (Functor.LaxMonoidal.ε Q ≫ (Q).map p) ≫
    Functor.LaxMonoidal.μ Q X Y ≫ (Q).map (eComp SSet.{u} a b c) =
      (Q).map ((ρ_ X).inv ≫ X ◁ p ≫ eComp SSet.{u} a b c)
  rw [whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc]
  simp only [Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The actual choice of postcomposition on right mapping spaces commutes in
the geometric localization with native enriched postcomposition. -/
@[reassoc]
theorem coherentNerveRightMappingToHom_postcompose [((N).obj C).Quasicategory]
    (x : ((N).obj C) _⦋0⦌) {y z : ((N).obj C) _⦋0⦌} (e : Edge y z) :
    (Q).map (rightMappingSpacePostcompose x e) ≫ coherentNerveRightMappingToHom x z =
      coherentNerveRightMappingToHom x y ≫
        (Q).map (enrichedHomPostcompose (vtx C x) (coherentNerveEdgePoint e)) := by
  let F := simplicialGeometricHomotopyFunctor (coherentRealizationAdjunction.counit.app C)
  have hx : F.obj (vertex R V x) = vtx C x := (coherentNerveVertexEquiv_apply x).symm
  have hy : F.obj (vertex R V y) = vtx C y := (coherentNerveVertexEquiv_apply y).symm
  have hz : F.obj (vertex R V z) = vtx C z := (coherentNerveVertexEquiv_apply z).symm
  have h (a b : ((N).obj C) _⦋0⦌) :
      (Q).map (counitHom (x := a) (y := b)) =
        F.map (vertex R V a) (vertex R V b) ≫ eqToHom (congrArg₂
          (fun l r : simplicialGeometricHomotopyEnrichment C ↦ l ⟶[H] r)
          (coherentNerveVertexEquiv_apply a).symm (coherentNerveVertexEquiv_apply b).symm) := by
    change (Q).map ((coherentRealizationAdjunction.counit.app C).map (vertex R V a) (vertex R V b) ≫
      eqToHom (congrArg₂ (fun l r : C ↦ l ⟶[SSet.{u}] r)
        (coherentNerveVertexEquiv_apply a).symm (coherentNerveVertexEquiv_apply b).symm)) = _
    rw [Functor.map_comp, eqToHom_map, simplicialGeometricHomotopyFunctor_map]
  have hn := normalizedHomPostcompose_naturality F hx hy hz (homotopyEnrichmentEdge e)
  rw [← h x z, ← h x y, Category.assoc (homotopyEnrichmentEdge e), ← h y z,
    edgePoint_counit, localized_enrichedHomPostcompose] at hn
  simp only [coherentNerveRightMappingToHom_eq_homotopy, Category.assoc,
    rightMappingSpaceHomotopyIso_postcompose_assoc, hn]


private theorem geometric_postcompose_naturality
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : Edge y z) :
    (Q).map (RMMap f x y) ≫ (Q).map (rightMappingSpacePostcompose (f.app _ x) (e.map f)) =
      (Q).map (rightMappingSpacePostcompose x e) ≫ (Q).map (RMMap f x z) := by
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  let F := Localization.lift Q (Localization.inverts Q simplicialGeometricWeakEquivalences) K
  let η := Localization.fac Q (Localization.inverts Q simplicialGeometricWeakEquivalences) K
  let a := RMMap f x y
  let b := rightMappingSpacePostcompose (f.app _ x) (e.map f)
  let c := rightMappingSpacePostcompose x e
  let d := RMMap f x z
  have h : K.map (a ≫ b) = K.map (c ≫ d) := by
    simp only [Functor.map_comp]
    exact rightMappingSpacePostcompose_naturality_in_homotopyCategory f x e
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply (cancel_epi (η.hom.app _)).1
  rw [← η.hom.naturality (a ≫ b), ← η.hom.naturality (c ≫ d)]
  exact congrArg (fun k ↦ F.map k ≫ η.hom.app _) h

section Evaluation

variable {T : SSet.{u}} (f : (N).obj C ⟶ T)

/-- The Hom comparison for an evaluation of a coherent nerve. The target
vertices are the actual images under the given evaluation map. -/
def evaluatedEnrichedHom (x y : ((N).obj C) _⦋0⦌)
    (h : IsIso (coherentNerveRightMappingToHom x y)) :
    (Q).obj (vtx C x ⟶[SSet.{u}] vtx C y) ⟶
      (Q).obj (RM (f.app _ x) (f.app _ y)) :=
  inv (coherentNerveRightMappingToHom x y) ≫ (Q).map (RMMap f x y)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison after evaluation restricts along the original enriched
functor, acting by its actual Hom map. -/
@[reassoc]
theorem evaluatedEnrichedHom_naturality {B : SmallSimplicialCategory.{u}} (F : B ⟶ C)
    (x y : ((N).obj B) _⦋0⦌)
    (h : IsIso (coherentNerveRightMappingToHom x y))
    (h' : IsIso (coherentNerveRightMappingToHom (((N).map F).app _ x) (((N).map F).app _ y))) :
    (Q).map (homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm) ≫
      evaluatedEnrichedHom f (((N).map F).app _ x) (((N).map F).app _ y) h' =
    evaluatedEnrichedHom ((N).map F ≫ f) x y h := by
  apply (cancel_epi (coherentNerveRightMappingToHom x y)).1
  simp only [evaluatedEnrichedHom, IsIso.hom_inv_id_assoc]
  rw [← coherentNerveRightMappingToHom_naturality_assoc,
    IsIso.hom_inv_id_assoc, ← Functor.map_comp, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated edge is precisely the edge in the postcomposition square.
The two vertical arrows are fixed by the original edge and its enriched point. -/
@[reassoc]
theorem evaluatedEnrichedHom_postcompose [((N).obj C).Quasicategory] [T.Quasicategory]
    (x : ((N).obj C) _⦋0⦌) {y z : ((N).obj C) _⦋0⦌}
    (e : Edge y z) (hy : IsIso (coherentNerveRightMappingToHom x y))
    (hz : IsIso (coherentNerveRightMappingToHom x z)) :
    evaluatedEnrichedHom f x y hy ≫ (Q).map (rightMappingSpacePostcompose (f.app _ x) (e.map f)) =
      (Q).map (enrichedHomPostcompose (vtx C x) (coherentNerveEdgePoint e)) ≫
        evaluatedEnrichedHom f x z hz := by
  apply (cancel_epi (coherentNerveRightMappingToHom x y)).1
  simp only [evaluatedEnrichedHom, Category.assoc, IsIso.hom_inv_id_assoc,
    geometric_postcompose_naturality f x e, ← coherentNerveRightMappingToHom_postcompose_assoc]

private theorem transportedEnrichedHomPostcompose {B : SmallSimplicialCategory.{u}}
    (F : B ⟶ C) (x y z : B) {x' y' z' : C}
    (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z')
    (p : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    enrichedHomPostcompose x p ≫ homMap F hx hz =
      homMap F hx hy ≫ enrichedHomPostcompose x' (p ≫ homMap F hy hz) := by
  subst x' y' z'
  simpa only [homMap, eqToHom_refl, Category.comp_id] using
    (enrichedHomPostcompose_commSq F x p).w

set_option backward.isDefEq.respectTransparency false in
/-- A locally Kan source for the three forward Homs suffices for the
postcomposition comparison. The evaluated nerve may have other Homs. -/
theorem evaluatedEnrichedHom_postcompose_of_restriction {B : SmallSimplicialCategory.{u}}
    [((N).obj B).Quasicategory] [T.Quasicategory] (F : B ⟶ C)
    (x : ((N).obj B) _⦋0⦌) {y z : ((N).obj B) _⦋0⦌} (e : Edge y z)
    (hy : IsIso (coherentNerveRightMappingToHom x y))
    (hz : IsIso (coherentNerveRightMappingToHom x z))
    (hy' : IsIso (coherentNerveRightMappingToHom (((N).map F).app _ x) (((N).map F).app _ y)))
    (hz' : IsIso (coherentNerveRightMappingToHom (((N).map F).app _ x) (((N).map F).app _ z)))
    (hₘ : IsIso (homMap F (coherentNerveVertexEquiv_naturality F x).symm
      (coherentNerveVertexEquiv_naturality F y).symm)) :
    evaluatedEnrichedHom f (((N).map F).app _ x) (((N).map F).app _ y) hy' ≫
        (Q).map (rightMappingSpacePostcompose (((N).map F ≫ f).app _ x) ((e.map ((N).map F)).map f)) =
      (Q).map (enrichedHomPostcompose (vtx C (((N).map F).app _ x))
        (coherentNerveEdgePoint (e.map ((N).map F)))) ≫
      evaluatedEnrichedHom f (((N).map F).app _ x) (((N).map F).app _ z) hz' := by
  let hx₀ := (coherentNerveVertexEquiv_naturality F x).symm
  let hy₀ := (coherentNerveVertexEquiv_naturality F y).symm
  let hz₀ := (coherentNerveVertexEquiv_naturality F z).symm
  let m := homMap F hx₀ hy₀
  let : IsIso ((Q).map m) := (Q).map_isIso m
  apply (cancel_epi ((Q).map m)).1
  rw [evaluatedEnrichedHom_naturality_assoc f F x y hy hy']
  have hEdge : (e.map ((N).map F)).map f = e.map ((N).map F ≫ f) := rfl
  rw [hEdge, evaluatedEnrichedHom_postcompose _ _ _ hy hz, ← evaluatedEnrichedHom_naturality f F x z hz hz']
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, coherentNerveEdgePoint_naturality]
  congr 2
  exact transportedEnrichedHomPostcompose F _ _ _ hx₀ hy₀ hz₀ _

/-- Pairwise full faithfulness gives an invertible horizontal comparison. -/
theorem isIso_evaluatedEnrichedHom (x y : ((N).obj C) _⦋0⦌)
    (h : IsIso (coherentNerveRightMappingToHom x y))
    (hf : simplicialGeometricWeakEquivalences (RMMap f x y)) :
    IsIso (evaluatedEnrichedHom f x y h) := by
  have := Localization.inverts Q simplicialGeometricWeakEquivalences _ hf
  unfold evaluatedEnrichedHom
  infer_instance

private theorem geometric_of_isIso_localized {X Y : SSet.{u}} (g : X ⟶ Y)
    (h : IsIso ((Q).map g)) : simplicialGeometricWeakEquivalences g := by
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  let η := Localization.fac K (Localization.inverts K simplicialGeometricWeakEquivalences) Q
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).2
  let := h
  have := NatIso.isIso_map_iff η g
  apply this.1
  change IsIso ((Localization.lift K (Localization.inverts K simplicialGeometricWeakEquivalences) Q).map
    ((Q).map g))
  infer_instance

/-- Actual postcomposition along an equivalence edge is invertible in
the geometric localization, with inverse given by the reverse edge. -/
theorem isIso_geometric_rightMappingSpacePostcompose {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} {e : Edge y z} (i : e.InvStruct) :
    IsIso ((Q).map (rightMappingSpacePostcompose x e)) := by
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  let g := rightMappingSpacePostcompose x e
  let h := rightMappingSpacePostcompose x i.inv
  have hg : K.map g ≫ K.map h = 𝟙 _ :=
    (rightMappingSpacePostcompose_comp_in_homotopyCategory x i.homInvId).trans
      (rightMappingSpacePostcompose_id_in_homotopyCategory x y)
  have hh : K.map h ≫ K.map g = 𝟙 _ :=
    (rightMappingSpacePostcompose_comp_in_homotopyCategory x i.invHomId).trans
      (rightMappingSpacePostcompose_id_in_homotopyCategory x z)
  let : IsIso (K.map g) := ⟨⟨K.map h, hg, hh⟩⟩
  exact Localization.inverts Q simplicialGeometricWeakEquivalences g
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).2 inferInstance)

/-- On the two specified mapping spaces the geometric-equivalence test on
coherent postcomposition agrees with the test on the actual enriched Hom
map. The hypothesis is the mapping-space part of the diagram comparison at
the two pairs of endpoints. -/
theorem evaluatedEnrichedHom_postcompose_geometric_iff [((N).obj C).Quasicategory] [T.Quasicategory]
    (x : ((N).obj C) _⦋0⦌) {y z : ((N).obj C) _⦋0⦌}
    (p : 𝟙_ SSet.{u} ⟶ (vtx C y ⟶[SSet.{u}] vtx C z))
    (hy : IsIso (coherentNerveRightMappingToHom x y))
    (hz : IsIso (coherentNerveRightMappingToHom x z))
    (hfy : simplicialGeometricWeakEquivalences (RMMap f x y))
    (hfz : simplicialGeometricWeakEquivalences (RMMap f x z)) :
    simplicialGeometricWeakEquivalences
        (rightMappingSpacePostcompose (f.app _ x) ((coherentNerveSimplicialEdgeOfPoint p).map f)) ↔
      simplicialGeometricWeakEquivalences (enrichedHomPostcompose (vtx C x) p) := by
  let e := coherentNerveSimplicialEdgeOfPoint p
  let a := rightMappingSpacePostcompose (f.app _ x) (e.map f)
  let b := enrichedHomPostcompose (vtx C x) p
  have hcomm := evaluatedEnrichedHom_postcompose f x e hy hz
  rw [show coherentNerveEdgePoint e = p from coherentNerveEdgePoint_ofPoint p] at hcomm
  have := isIso_evaluatedEnrichedHom f x y hy hfy
  have := isIso_evaluatedEnrichedHom f x z hz hfz
  have h : IsIso ((Q).map a) ↔ IsIso ((Q).map b) := by
    rw [← isIso_comp_left_iff (evaluatedEnrichedHom f x y hy) ((Q).map a), hcomm,
      isIso_comp_right_iff]
  exact ⟨fun ha ↦ geometric_of_isIso_localized b (h.1 (Localization.inverts Q _ _ ha)),
    fun hb ↦ geometric_of_isIso_localized a (h.2 (Localization.inverts Q _ _ hb))⟩


end Evaluation

set_option backward.isDefEq.respectTransparency false in
/-- The transport used to compare object and Hom universes carries
postcomposition by the original point to the lift of the original map. -/
theorem enrichedHomPostcompose_ulift {A : Type (max u v)} [EnrichedCategory SSet.{u} A]
    (a : A) {b c : A} (p : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    enrichedHomPostcompose (C := simplicialEnrichmentULift.{u,v} A) a
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{v,u}) ≫ (SSet.uliftFunctor.{v,u}).map p) =
      (SSet.uliftFunctor.{v,u}).map
        (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a) (ForgetEnrichment.homOf SSet.{u} p)) := by
  let L := SSet.uliftFunctor.{v,u}
  let X := a ⟶[SSet.{u}] b
  let Y := b ⟶[SSet.{u}] c
  rw [enrichedHomPostcompose_formula]
  change (ρ_ (L.obj X)).inv ≫ L.obj X ◁ (Functor.LaxMonoidal.ε L ≫ L.map p) ≫
      Functor.LaxMonoidal.μ L X Y ≫ L.map (eComp SSet.{u} a b c) =
    L.map ((ρ_ X).inv ≫ X ◁ p ≫ eComp SSet.{u} a b c)
  rw [whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc]
  simp only [Functor.map_comp]

end

end HigherToposTheory
