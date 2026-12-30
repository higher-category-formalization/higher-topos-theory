module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter6.LocalModelStructure.TopologicalLifting
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Presentable.Finite

import all HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# Local equivalences form a perfect morphism class

Establishes the structural properties of the class `(W)` of local equivalences of
[HTT Proposition 6.5.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=683)
on an arbitrary small Grothendieck site `(C, J)`:

1. Invariance under pointwise geometric weak equivalences (`isLocalEquivalence_iff_of_diagramWeakEquivSquare`).
2. Identification with local strict simplicial boundary lifts (`HasLocalSimplicialLifts J p`) on
   pointwise Kan fibrations between pointwise Kan complexes.
3. Inclusion of pointwise geometric weak equivalences (`diagramWeakEquivalences_le_localEquivalences`).
4. Two-out-of-three (`localEquivalences_hasTwoOutOfThreeProperty`).
5. Stability under small filtered colimits (`localEquivalences_isStableUnderFilteredColimits`).
6. Accessibility in `Arrow (Cᵒᵖ ⥤ SSet.{u})` (`isAccessibleSubcategory_localEquivalences`) and
   hence perfection (`isPerfectMorphismClass_localEquivalences`, HTT Definition A.2.6.12).
-/

public section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory CartesianMonoidalCategory
  MorphismProperty HomotopicalAlgebra Opposite SSet ConcreteCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial TopCat SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-! ### Section 1: Pointwise weak-equivalence invariance and simplicial lifting characterization -/

/-- Local equivalence is invariant under commutative squares whose horizontal maps are pointwise
geometric weak equivalences. -/
theorem isLocalEquivalence_iff_of_diagramWeakEquivSquare {F G F' G' : Cᵒᵖ ⥤ SSet.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {a : F ⟶ F'} {b : G ⟶ G'} (w : f ≫ b = a ≫ f')
    (ha : ∀ c, simplicialGeometricWeakEquivalences (a.app c))
    (hb : ∀ c, simplicialGeometricWeakEquivalences (b.app c)) :
    IsLocalEquivalence J f ↔ IsLocalEquivalence J f' := by
  rw [isLocalEquivalence_iff_simplex_sieve, isLocalEquivalence_iff_simplex_sieve]
  constructor
  · intro hf c n u' v' hsq'
    let X := TopCat.toSSet.obj |F.obj (op c)|
    let Y := TopCat.toSSet.obj |G.obj (op c)|
    let X' := TopCat.toSSet.obj |F'.obj (op c)|
    let Y' := TopCat.toSSet.obj |G'.obj (op c)|
    let : X.KanComplex := singularSet_kanComplex _
    let : Y.KanComplex := singularSet_kanComplex _
    let : X'.KanComplex := singularSet_kanComplex _
    let : Y'.KanComplex := singularSet_kanComplex _
    have hw_c : TopCat.toSSet.map (toTop.map (f.app (op c))) ≫
        TopCat.toSSet.map (toTop.map (b.app (op c))) =
        TopCat.toSSet.map (toTop.map (a.app (op c))) ≫
          TopCat.toSSet.map (toTop.map (f'.app (op c))) := by
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, ← toTop.map_comp, ← toTop.map_comp]
      exact congrArg (fun φ ↦ TopCat.toSSet.map (toTop.map φ)) (NatTrans.congr_app w (op c))
    have hsq'_sing : (SSet.boundary n).ι ≫ sSetTopAdj.homEquiv _ _ v' =
        sSetTopAdj.homEquiv _ _ u' ≫ TopCat.toSSet.map (toTop.map (f'.app (op c))) := by
      rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_right]
      exact congrArg (sSetTopAdj.homEquiv _ _) hsq'
    obtain ⟨u_s, v_s, v₁, L, H_X, H_Y, hv, hL₀, hL₁, hLside, hX₀, hX₁, hY₀, hY₁, hHYside⟩ :=
      exists_pullbackSquare_of_weakEquivSquare hw_c
        ((singular_map_weakEquivalence_iff _).2 (ha (op c)))
        ((singular_map_weakEquivalence_iff _).2 (hb (op c)))
        (sSetTopAdj.homEquiv _ _ u') (sSetTopAdj.homEquiv _ _ v') hsq'_sing
    let u : |(∂Δ[n] : SSet.{u})| ⟶ |F.obj (op c)| := (sSetTopAdj.homEquiv _ _).symm u_s
    let v : |(Δ[n] : SSet.{u})| ⟶ |G.obj (op c)| := (sSetTopAdj.homEquiv _ _).symm v_s
    have hsq : toTop.map (SSet.boundary n).ι ≫ v = u ≫ toTop.map (f.app (op c)) := by
      apply (sSetTopAdj.homEquiv _ _).injective
      rw [sSetTopAdj.homEquiv_naturality_left, sSetTopAdj.homEquiv_naturality_right,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, hv]
    refine J.superset_covering ?_ (hf c n u v hsq)
    intro d g hg
    change HasTopologicalSimplexRelLift (toTop.map (f'.app (op d)))
      (u' ≫ toTop.map (F'.map g.op)) (v' ≫ toTop.map (G'.map g.op))
    have hsq_d : toTop.map (SSet.boundary n).ι ≫ (v ≫ toTop.map (G.map g.op)) =
        (u ≫ toTop.map (F.map g.op)) ≫ toTop.map (f.app (op d)) := by
      rw [← Category.assoc, hsq, Category.assoc, ← toTop.map_comp, ← f.naturality g.op,
        toTop.map_comp, Category.assoc]
    have hg' := (hasTopologicalSimplexRelLift_iff_of_weakEquivSquare
      (NatTrans.congr_app w (op d)) (ha (op d)) (hb (op d)) hsq_d).1 hg
    rw [hasTopologicalSimplexRelLift_iff_simplicialRelLift] at hg' ⊢
    let : (TopCat.toSSet.obj |F'.obj (op d)|).KanComplex := singularSet_kanComplex _
    let : (TopCat.toSSet.obj |G'.obj (op d)|).KanComplex := singularSet_kanComplex _
    let sgF' := TopCat.toSSet.map (toTop.map (F'.map g.op))
    let sgG' := TopCat.toSSet.map (toTop.map (G'.map g.op))
    have hnat_f' : TopCat.toSSet.map (toTop.map (f'.app (op c))) ≫ sgG' =
        sgF' ≫ TopCat.toSSet.map (toTop.map (f'.app (op d))) := by
      dsimp only [sgF', sgG']
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, ← toTop.map_comp, ← toTop.map_comp,
        f'.naturality g.op]
    have hu_adj : sSetTopAdj.homEquiv _ _ ((u ≫ toTop.map (F.map g.op)) ≫ toTop.map (a.app (op d))) =
        (u_s ≫ TopCat.toSSet.map (toTop.map (a.app (op c)))) ≫ sgF' := by
      rw [sSetTopAdj.homEquiv_naturality_right, sSetTopAdj.homEquiv_naturality_right,
        Equiv.apply_symm_apply, Category.assoc, Category.assoc]
      congr 1
      dsimp only [sgF']
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, ← toTop.map_comp, ← toTop.map_comp,
        a.naturality g.op]
    have hv_adj : sSetTopAdj.homEquiv _ _ ((v ≫ toTop.map (G.map g.op)) ≫ toTop.map (b.app (op d))) =
        (v_s ≫ TopCat.toSSet.map (toTop.map (b.app (op c)))) ≫ sgG' := by
      rw [sSetTopAdj.homEquiv_naturality_right, sSetTopAdj.homEquiv_naturality_right,
        Equiv.apply_symm_apply, Category.assoc, Category.assoc]
      congr 1
      dsimp only [sgG']
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, ← toTop.map_comp, ← toTop.map_comp,
        b.naturality g.op]
    rw [hu_adj, hv_adj] at hg'
    have hstep1 : HasSimplicialRelLift (TopCat.toSSet.map (toTop.map (f'.app (op d))))
        ((u_s ≫ TopCat.toSSet.map (toTop.map (a.app (op c)))) ≫ sgF') (v₁ ≫ sgG') :=
      hasSimplicialRelLift_of_squareHomotopy (TopCat.toSSet.map (toTop.map (f'.app (op d)))) false
        (snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ (u_s ≫ TopCat.toSSet.map (toTop.map (a.app (op c)))) ≫ sgF')
        (L ≫ sgG')
        (by rw [RealizedPrism.face_snd_assoc])
        (by rw [RealizedPrism.face_snd_assoc])
        (by rw [← Category.assoc, hL₀])
        (by change (RealizedPrism.face Δ[n] true ≫ L) ≫ sgG' = _; rw [hL₁])
        (by
          rw [← Category.assoc, hLside, Category.assoc, Category.assoc, Category.assoc, hnat_f']
          simp only [Category.assoc])
        hg'
    have hstep2 := hasSimplicialRelLift_of_squareHomotopy
      (TopCat.toSSet.map (toTop.map (f'.app (op d)))) false
      (H_X ≫ sgF') (H_Y ≫ sgG')
      (by rw [← Category.assoc, hX₀])
      (by change (RealizedPrism.face ∂Δ[n].toSSet true ≫ H_X) ≫ sgF' = _; rw [hX₁])
      (by rw [← Category.assoc, hY₀])
      (by change (RealizedPrism.face Δ[n] true ≫ H_Y) ≫ sgG' = _; rw [hY₁])
      (by rw [← Category.assoc, hHYside, Category.assoc, hnat_f', ← Category.assoc])
      hstep1
    simpa only [sSetTopAdj.homEquiv_naturality_right, sgF', sgG'] using hstep2
  · intro hf' c n u v hsq
    have hsq' : toTop.map (SSet.boundary n).ι ≫ (v ≫ toTop.map (b.app (op c))) =
        (u ≫ toTop.map (a.app (op c))) ≫ toTop.map (f'.app (op c)) := by
      rw [← Category.assoc, hsq, Category.assoc, ← toTop.map_comp,
        show f.app (op c) ≫ b.app (op c) = a.app (op c) ≫ f'.app (op c) from
          NatTrans.congr_app w (op c), toTop.map_comp, Category.assoc]
    refine J.superset_covering ?_ (hf' c n (u ≫ toTop.map (a.app (op c)))
      (v ≫ toTop.map (b.app (op c))) hsq')
    intro d g hg
    change HasTopologicalSimplexRelLift (toTop.map (f.app (op d)))
      (u ≫ toTop.map (F.map g.op)) (v ≫ toTop.map (G.map g.op))
    have hsq_d : toTop.map (SSet.boundary n).ι ≫ (v ≫ toTop.map (G.map g.op)) =
        (u ≫ toTop.map (F.map g.op)) ≫ toTop.map (f.app (op d)) := by
      rw [← Category.assoc, hsq, Category.assoc, ← toTop.map_comp, ← f.naturality g.op,
        toTop.map_comp, Category.assoc]
    rw [hasTopologicalSimplexRelLift_iff_of_weakEquivSquare (NatTrans.congr_app w (op d))
      (ha (op d)) (hb (op d)) hsq_d]
    have ha_nat : (u ≫ toTop.map (F.map g.op)) ≫ toTop.map (a.app (op d)) =
        (u ≫ toTop.map (a.app (op c))) ≫ toTop.map (F'.map g.op) := by
      rw [Category.assoc, Category.assoc, ← toTop.map_comp, ← toTop.map_comp, a.naturality g.op]
    have hb_nat : (v ≫ toTop.map (G.map g.op)) ≫ toTop.map (b.app (op d)) =
        (v ≫ toTop.map (b.app (op c))) ≫ toTop.map (G'.map g.op) := by
      rw [Category.assoc, Category.assoc, ← toTop.map_comp, ← toTop.map_comp, b.naturality g.op]
    rw [ha_nat, hb_nat]
    exact hg

/-- For a pointwise Kan fibration between pointwise Kan complexes, `IsLocalEquivalence J p`
is equivalent to local strict simplicial boundary lifting `HasLocalSimplicialLifts J p`. -/
theorem isLocalEquivalence_iff_hasLocalSimplicialLifts {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B)
    (hE : ∀ c, (E.obj c).KanComplex) (hB : ∀ c, (B.obj c).KanComplex)
    (hp : ∀ c, Fibration (p.app c)) :
    IsLocalEquivalence J p ↔ HasLocalSimplicialLifts J p := by
  rw [isLocalEquivalence_iff_simplex_sieve]
  constructor
  · intro h c n u v hsq
    have hsq_top : toTop.map (SSet.boundary n).ι ≫ toTop.map v =
        toTop.map u ≫ toTop.map (p.app (op c)) := by
      rw [← toTop.map_comp, ← toTop.map_comp, hsq]
    refine J.superset_covering ?_ (h c n (toTop.map u) (toTop.map v) hsq_top)
    intro d g hg
    let : (E.obj (op d)).KanComplex := hE (op d)
    let : (B.obj (op d)).KanComplex := hB (op d)
    let : Fibration (p.app (op d)) := hp (op d)
    have hsq_d : (SSet.boundary n).ι ≫ (v ≫ B.map g.op) = (u ≫ E.map g.op) ≫ p.app (op d) := by
      rw [← Category.assoc, hsq, Category.assoc, ← p.naturality g.op, Category.assoc]
    change HasStrictLift (p.app (op d)) (u ≫ E.map g.op) (v ≫ B.map g.op)
    rw [← hasTopologicalSimplexRelLift_iff_strictLift_of_fibration (p.app (op d)) hsq_d,
      toTop.map_comp, toTop.map_comp]
    exact hg
  · intro h c n u' v' hsq'
    let : (E.obj (op c)).KanComplex := hE (op c)
    let : (B.obj (op c)).KanComplex := hB (op c)
    let : ((toTop ⋙ TopCat.toSSet).obj (E.obj (op c))).KanComplex := singularSet_kanComplex _
    let : ((toTop ⋙ TopCat.toSSet).obj (B.obj (op c))).KanComplex := singularSet_kanComplex _
    have hw_c : p.app (op c) ≫ sSetTopAdj.unit.app (B.obj (op c)) =
        sSetTopAdj.unit.app (E.obj (op c)) ≫ TopCat.toSSet.map (toTop.map (p.app (op c))) :=
      sSetTopAdj.unit.naturality (p.app (op c))
    have hsq'_sing : (SSet.boundary n).ι ≫ sSetTopAdj.homEquiv _ _ v' =
        sSetTopAdj.homEquiv _ _ u' ≫ TopCat.toSSet.map (toTop.map (p.app (op c))) := by
      rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_right]
      exact congrArg (sSetTopAdj.homEquiv _ _) hsq'
    obtain ⟨u, v, v₁, L, H_X, H_Y, hv, hL₀, hL₁, hLside, hX₀, hX₁, hY₀, hY₁, hHYside⟩ :=
      @exists_pullbackSquare_of_weakEquivSquare (E.obj (op c)) (B.obj (op c))
        ((toTop ⋙ TopCat.toSSet).obj (E.obj (op c))) ((toTop ⋙ TopCat.toSSet).obj (B.obj (op c)))
        (hE (op c)) (hB (op c)) (singularSet_kanComplex _) (singularSet_kanComplex _)
        (p.app (op c)) (TopCat.toSSet.map (toTop.map (p.app (op c))))
        (sSetTopAdj.unit.app (E.obj (op c))) (sSetTopAdj.unit.app (B.obj (op c)))
        hw_c (simplicialGeometricWeakEquivalences_unit (E.obj (op c)))
        (simplicialGeometricWeakEquivalences_unit (B.obj (op c)))
        n (sSetTopAdj.homEquiv _ _ u') (sSetTopAdj.homEquiv _ _ v') hsq'_sing
    refine J.superset_covering ?_ (h c n u v hv)
    intro d g hg
    change HasTopologicalSimplexRelLift (toTop.map (p.app (op d)))
      (u' ≫ toTop.map (E.map g.op)) (v' ≫ toTop.map (B.map g.op))
    rw [hasTopologicalSimplexRelLift_iff_simplicialRelLift]
    let : (E.obj (op d)).KanComplex := hE (op d)
    let : (B.obj (op d)).KanComplex := hB (op d)
    let : Fibration (p.app (op d)) := hp (op d)
    let : (TopCat.toSSet.obj |E.obj (op d)|).KanComplex := singularSet_kanComplex _
    let : (TopCat.toSSet.obj |B.obj (op d)|).KanComplex := singularSet_kanComplex _
    let sgE := TopCat.toSSet.map (toTop.map (E.map g.op))
    let sgB := TopCat.toSSet.map (toTop.map (B.map g.op))
    have hnat_p : TopCat.toSSet.map (toTop.map (p.app (op c))) ≫ sgB =
        sgE ≫ TopCat.toSSet.map (toTop.map (p.app (op d))) := by
      dsimp only [sgE, sgB]
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, ← toTop.map_comp, ← toTop.map_comp,
        p.naturality g.op]
    have hsq_d : (SSet.boundary n).ι ≫ (v ≫ B.map g.op) = (u ≫ E.map g.op) ≫ p.app (op d) := by
      rw [← Category.assoc, hv, Category.assoc, ← p.naturality g.op, Category.assoc]
    have hg_top := (hasTopologicalSimplexRelLift_iff_strictLift_of_fibration (p.app (op d)) hsq_d).2 hg
    rw [hasTopologicalSimplexRelLift_iff_simplicialRelLift] at hg_top
    have hu_unit : sSetTopAdj.homEquiv _ _ (toTop.map (u ≫ E.map g.op)) =
        (u ≫ sSetTopAdj.unit.app (E.obj (op c))) ≫ sgE := by
      rw [Adjunction.homEquiv_unit]
      have h1 := (sSetTopAdj.unit.naturality (u ≫ E.map g.op)).symm
      refine h1.trans ?_
      rw [Category.assoc]
      exact congrArg (u ≫ ·) (sSetTopAdj.unit.naturality (E.map g.op))
    have hv_unit : sSetTopAdj.homEquiv _ _ (toTop.map (v ≫ B.map g.op)) =
        (v ≫ sSetTopAdj.unit.app (B.obj (op c))) ≫ sgB := by
      rw [Adjunction.homEquiv_unit]
      have h1 := (sSetTopAdj.unit.naturality (v ≫ B.map g.op)).symm
      refine h1.trans ?_
      rw [Category.assoc]
      exact congrArg (v ≫ ·) (sSetTopAdj.unit.naturality (B.map g.op))
    rw [hu_unit, hv_unit] at hg_top
    have hstep1 : HasSimplicialRelLift (TopCat.toSSet.map (toTop.map (p.app (op d))))
        ((u ≫ sSetTopAdj.unit.app (E.obj (op c))) ≫ sgE) (v₁ ≫ sgB) :=
      hasSimplicialRelLift_of_squareHomotopy (TopCat.toSSet.map (toTop.map (p.app (op d)))) false
        (snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ (u ≫ sSetTopAdj.unit.app (E.obj (op c))) ≫ sgE)
        (L ≫ sgB)
        (by rw [RealizedPrism.face_snd_assoc])
        (by rw [RealizedPrism.face_snd_assoc])
        (by rw [← Category.assoc, hL₀])
        (by change (RealizedPrism.face Δ[n] true ≫ L) ≫ sgB = _; rw [hL₁])
        (by
          rw [← Category.assoc, hLside, Category.assoc, Category.assoc, Category.assoc, hnat_p]
          simp only [Category.assoc])
        hg_top
    have hstep2 := hasSimplicialRelLift_of_squareHomotopy
      (TopCat.toSSet.map (toTop.map (p.app (op d)))) false
      (H_X ≫ sgE) (H_Y ≫ sgB)
      (by rw [← Category.assoc, hX₀])
      (by change (RealizedPrism.face ∂Δ[n].toSSet true ≫ H_X) ≫ sgE = _; rw [hX₁])
      (by rw [← Category.assoc, hY₀])
      (by change (RealizedPrism.face Δ[n] true ≫ H_Y) ≫ sgB = _; rw [hY₁])
      (by rw [← Category.assoc, hHYside, Category.assoc, hnat_p, ← Category.assoc])
      hstep1
    simpa only [sSetTopAdj.homEquiv_naturality_right, sgE, sgB] using hstep2

/-- Every pointwise geometric weak equivalence is a local equivalence. -/
theorem diagramWeakEquivalences_le_localEquivalences :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    diagramWeakEquivalences Cᵒᵖ SSet.{u} ≤ localEquivalences J := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  intro F G f hf
  have hfg : ∀ c, simplicialGeometricWeakEquivalences (f.app c) := fun c ↦ hf c
  have hsq : f ≫ 𝟙 G = f ≫ 𝟙 G := rfl
  refine (isLocalEquivalence_iff_of_diagramWeakEquivSquare J hsq hfg
    (fun c ↦ isWeakHomotopyEquivalence_of_isIso (toTop.map (𝟙 (G.obj c))))).2 ?_
  rw [isLocalEquivalence_iff_simplex_sieve]
  intro c n u v hsq'
  have htop : simplexRelLiftSieve (𝟙 G) u v = ⊤ := by
    ext d g
    simp only [Sieve.top_apply, iff_true]
    change HasTopologicalSimplexRelLift (toTop.map (𝟙 (G.obj (op d)))) _ _
    refine ⟨v ≫ toTop.map (G.map g.op), ?_, ?_⟩
    · rw [← Category.assoc, hsq']
      change (u ≫ toTop.map (𝟙 (G.obj (op c)))) ≫ _ = _
      rw [toTop.map_id, Category.comp_id]
    · rw [toTop.map_id, Category.comp_id]
      exact ContinuousMap.HomotopicRel.refl _
  rw [htop]
  exact J.top_mem c

/-- Every isomorphism of simplicial presheaves is a local equivalence. -/
theorem isomorphisms_le_localEquivalences :
    isomorphisms (Cᵒᵖ ⥤ SSet.{u}) ≤ localEquivalences J := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  refine le_trans ?_ (diagramWeakEquivalences_le_localEquivalences J)
  intro F G f hf c
  let : IsIso f := hf
  exact isWeakHomotopyEquivalence_of_isIso (toTop.map (f.app c))

/-! ### Section 2: Functorial Kan-fibration replacement preserving filtered colimits -/

section FunctorialReplacement

attribute [local instance] Cardinal.fact_isRegular_aleph0

abbrev kanHorns := SSet.modelCategoryQuillen.J.{u}

theorem kanHornSourcePresentable (a : kanHorns.{u}.toSet) :
    IsFinitelyPresentable.{u} a.val.left := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u} (Λ[n + 1, i] : SSet.{u}))

theorem kanHornTargetPresentable (a : kanHorns.{u}.toSet) :
    IsFinitelyPresentable.{u} a.val.right := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u} (Δ[n + 1] : SSet.{u}))

abbrev kanFact :=
  smallObjectFactorization kanHorns.{u} Cardinal.aleph0.{u} kanHornSourcePresentable

def preKanArrowFunctor : Arrow SSet.{u} ⥤ Arrow SSet.{u} where
  obj f := Arrow.mk (f.hom ≫ filteredColimitKanReplacementUnit.app f.right)
  map m := Arrow.homMk m.left (filteredColimitKanReplacement.map m.right) (by
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.assoc]
    rw [← filteredColimitKanReplacementUnit.naturality m.right, ← Category.assoc, Arrow.w m,
      Category.assoc]
    rfl)
  map_id f := Arrow.hom_ext _ _ rfl (filteredColimitKanReplacement.map_id f.right)
  map_comp m₁ m₂ := Arrow.hom_ext _ _ rfl (filteredColimitKanReplacement.map_comp m₁.right m₂.right)

def kanRightFactor : Arrow SSet.{u} ⥤ Arrow SSet.{u} where
  obj f := Arrow.mk (kanFact.p.app f)
  map m := Arrow.homMk (kanFact.Z.map m) m.right (kanFact.p.naturality m)
  map_id f := Arrow.hom_ext _ _ (kanFact.Z.map_id f) rfl
  map_comp m₁ m₂ := Arrow.hom_ext _ _ (kanFact.Z.map_comp m₁ m₂) rfl

instance : PreservesFilteredColimitsOfSize.{u, u} preKanArrowFunctor.{u} where
  preserves_filtered_colimits K _ _ := by
    let : PreservesColimitsOfShape K filteredColimitKanReplacement.{u} :=
      preservesColimitsOfShape_filteredColimitKanReplacement
    refine ⟨fun {_} ↦ ⟨fun {c} h ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact show IsColimit ((Arrow.leftFunc : Arrow SSet.{u} ⥤ SSet.{u}).mapCocone c) from
        isColimitOfPreserves Arrow.leftFunc h
    · exact isColimitOfPreserves (Arrow.rightFunc ⋙ filteredColimitKanReplacement.{u}) h

instance : PreservesFilteredColimitsOfSize.{u, u} kanRightFactor.{u} where
  preserves_filtered_colimits K _ _ := by
    let : IsCardinalFiltered K Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff K).2 inferInstance
    let : (smallObjectFactorizationFunctor kanHorns.{u} Cardinal.aleph0.{u}
        kanHornSourcePresentable).IsCardinalAccessible Cardinal.aleph0.{u} :=
      isCardinalAccessible_smallObjectFactorizationFunctor _ _ _ kanHornTargetPresentable
    let : PreservesColimitsOfShape K (smallObjectFactorizationFunctor kanHorns.{u}
        Cardinal.aleph0.{u} kanHornSourcePresentable) :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible _ Cardinal.aleph0.{u} K
    let : PreservesColimitsOfShape K kanFact.{u}.Z := by
      change PreservesColimitsOfShape K
        (smallObjectFactorizationFunctor kanHorns.{u} Cardinal.aleph0.{u}
          kanHornSourcePresentable ⋙ (evaluation _ _).obj (1 : Fin 3))
      infer_instance
    refine ⟨fun {_} ↦ ⟨fun {c} h ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves kanFact.Z h
    · exact show IsColimit ((Arrow.rightFunc : Arrow SSet.{u} ⥤ SSet.{u}).mapCocone c) from
        isColimitOfPreserves Arrow.rightFunc h

/-- Functorial replacement of an arrow `f : X ⟶ Y` in `SSet.{u}` by a Kan fibration between Kan
complexes: first replace `Y` by `filteredColimitKanReplacement.obj Y`, then apply the small
object horn factorization to `f ≫ η_Y`. Preserves filtered colimits. -/
def kanFibrationArrowFunctor : Arrow SSet.{u} ⥤ Arrow SSet.{u} :=
  preKanArrowFunctor.{u} ⋙ kanRightFactor.{u}

instance : PreservesFilteredColimitsOfSize.{u, u} kanFibrationArrowFunctor.{u} :=
  inferInstanceAs (PreservesFilteredColimitsOfSize.{u, u} (preKanArrowFunctor.{u} ⋙ kanRightFactor.{u}))

/-- Natural transformation from an arrow `f` to its Kan-fibration replacement
`kanFibrationArrowFunctor.obj f`. -/
def toKanFibrationArrow : 𝟭 (Arrow SSet.{u}) ⟶ kanFibrationArrowFunctor.{u} where
  app f := Arrow.homMk (kanFact.i.app (preKanArrowFunctor.obj f))
    (filteredColimitKanReplacementUnit.app f.right)
    (kanFact.fac_app (f := preKanArrowFunctor.obj f))
  naturality _ _ m := Arrow.hom_ext _ _
    (kanFact.i.naturality (preKanArrowFunctor.map m))
    (filteredColimitKanReplacementUnit.naturality m.right)

theorem fibration_kanFibrationArrowFunctor (f : Arrow SSet.{u}) :
    Fibration (kanFibrationArrowFunctor.obj f).hom :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 (kanFact.hp (preKanArrowFunctor.obj f))

theorem kanComplex_kanFibrationArrowFunctor_right (f : Arrow SSet.{u}) :
    (kanFibrationArrowFunctor.obj f).right.KanComplex :=
  kanComplex_filteredColimitKanReplacement f.right

theorem kanComplex_kanFibrationArrowFunctor_left (f : Arrow SSet.{u}) :
    (kanFibrationArrowFunctor.obj f).left.KanComplex := by
  let : (kanFibrationArrowFunctor.obj f).right.KanComplex :=
    kanComplex_kanFibrationArrowFunctor_right f
  let : Fibration (kanFibrationArrowFunctor.obj f).hom := fibration_kanFibrationArrowFunctor f
  exact isFibrant_of_fibration (kanFibrationArrowFunctor.obj f).hom

theorem anodyne_toKanFibrationArrow_left (f : Arrow SSet.{u}) :
    anodyneExtensions (toKanFibrationArrow.app f).left := by
  rw [anodyneExtensions_eq_llp_rlp]
  exact weakSaturation_le_llp_rlp kanHorns.{u} _ (kanFact.hi (preKanArrowFunctor.obj f))

theorem anodyne_toKanFibrationArrow_right (f : Arrow SSet.{u}) :
    anodyneExtensions (toKanFibrationArrow.app f).right :=
  anodyneExtensions_filteredColimitKanReplacementUnit f.right

/-- The arrow category `Arrow (Cᵒᵖ ⥤ SSet.{u})` embeds into `Cᵒᵖ ⥤ Arrow SSet.{u}`. -/
def arrowPresheafToFunctor (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) : Cᵒᵖ ⥤ Arrow SSet.{u} where
  obj c := Arrow.mk (f.hom.app c)
  map g := Arrow.homMk (f.left.map g) (f.right.map g) (f.hom.naturality g)
  map_id c := Arrow.hom_ext _ _ (f.left.map_id c) (f.right.map_id c)
  map_comp g₁ g₂ := Arrow.hom_ext _ _ (f.left.map_comp g₁ g₂) (f.right.map_comp g₁ g₂)

/-- Pointwise Kan-fibration replacement functor on `Arrow (Cᵒᵖ ⥤ SSet.{u})`. -/
def presheafKanFibrationFunctor :
    Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ Arrow (Cᵒᵖ ⥤ SSet.{u}) where
  obj f :=
    let D := arrowPresheafToFunctor f ⋙ kanFibrationArrowFunctor.{u}
    Arrow.mk
      ({ app := fun c ↦ (D.obj c).hom
         naturality := fun _ _ g ↦ Arrow.w (D.map g) } :
        D ⋙ Arrow.leftFunc ⟶ D ⋙ Arrow.rightFunc)
  map {f g} m :=
    let mc (c : Cᵒᵖ) : (arrowPresheafToFunctor f).obj c ⟶ (arrowPresheafToFunctor g).obj c :=
      Arrow.homMk (m.left.app c) (m.right.app c) (NatTrans.congr_app (Arrow.w m) c)
    Arrow.homMk
      { app := fun c ↦ (kanFibrationArrowFunctor.map (mc c)).left
        naturality := fun c₁ c₂ h ↦ by
          have hsq : (arrowPresheafToFunctor f).map h ≫ mc c₂ =
              mc c₁ ≫ (arrowPresheafToFunctor g).map h := by
            apply Arrow.hom_ext
            · exact m.left.naturality h
            · exact m.right.naturality h
          have h1 := congrArg (fun φ ↦ (kanFibrationArrowFunctor.map φ).left) hsq
          have hc1 := kanFibrationArrowFunctor.map_comp ((arrowPresheafToFunctor f).map h) (mc c₂)
          have hc2 := kanFibrationArrowFunctor.map_comp (mc c₁) ((arrowPresheafToFunctor g).map h)
          rw [hc1, hc2] at h1
          exact h1 }
      { app := fun c ↦ (kanFibrationArrowFunctor.map (mc c)).right
        naturality := fun c₁ c₂ h ↦ by
          have hsq : (arrowPresheafToFunctor f).map h ≫ mc c₂ =
              mc c₁ ≫ (arrowPresheafToFunctor g).map h := by
            apply Arrow.hom_ext
            · exact m.left.naturality h
            · exact m.right.naturality h
          have h1 := congrArg (fun φ ↦ (kanFibrationArrowFunctor.map φ).right) hsq
          have hc1 := kanFibrationArrowFunctor.map_comp ((arrowPresheafToFunctor f).map h) (mc c₂)
          have hc2 := kanFibrationArrowFunctor.map_comp (mc c₁) ((arrowPresheafToFunctor g).map h)
          rw [hc1, hc2] at h1
          exact h1 }
      (NatTrans.ext (funext fun c ↦ Arrow.w (kanFibrationArrowFunctor.map (mc c))))
  map_id f := by
    apply Arrow.hom_ext <;> (apply NatTrans.ext; funext c)
    · exact congrArg Arrow.Hom.left (kanFibrationArrowFunctor.map_id (Arrow.mk (f.hom.app c)))
    · exact congrArg Arrow.Hom.right (kanFibrationArrowFunctor.map_id (Arrow.mk (f.hom.app c)))
  map_comp {f g h} m₁ m₂ := by
    apply Arrow.hom_ext <;> (apply NatTrans.ext; funext c)
    · exact congrArg Arrow.Hom.left (kanFibrationArrowFunctor.map_comp
        (Arrow.homMk (f := Arrow.mk (f.hom.app c)) (g := Arrow.mk (g.hom.app c))
          (m₁.left.app c) (m₁.right.app c) (NatTrans.congr_app (Arrow.w m₁) c))
        (Arrow.homMk (f := Arrow.mk (g.hom.app c)) (g := Arrow.mk (h.hom.app c))
          (m₂.left.app c) (m₂.right.app c) (NatTrans.congr_app (Arrow.w m₂) c)))
    · exact congrArg Arrow.Hom.right (kanFibrationArrowFunctor.map_comp
        (Arrow.homMk (f := Arrow.mk (f.hom.app c)) (g := Arrow.mk (g.hom.app c))
          (m₁.left.app c) (m₁.right.app c) (NatTrans.congr_app (Arrow.w m₁) c))
        (Arrow.homMk (f := Arrow.mk (g.hom.app c)) (g := Arrow.mk (h.hom.app c))
          (m₂.left.app c) (m₂.right.app c) (NatTrans.congr_app (Arrow.w m₂) c)))

/-- Natural pointwise weak equivalence from `f` to `presheafKanFibrationFunctor.obj f`. -/
def toPresheafKanFibration (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) :
    f ⟶ (presheafKanFibrationFunctor (C := C)).obj f :=
  Arrow.homMk
    { app := fun c ↦ (toKanFibrationArrow.app (Arrow.mk (f.hom.app c))).left
      naturality := fun _ _ g ↦ congrArg Arrow.Hom.left
        (toKanFibrationArrow.naturality ((arrowPresheafToFunctor f).map g)) }
    { app := fun c ↦ (toKanFibrationArrow.app (Arrow.mk (f.hom.app c))).right
      naturality := fun _ _ g ↦ congrArg Arrow.Hom.right
        (toKanFibrationArrow.naturality ((arrowPresheafToFunctor f).map g)) }
    (NatTrans.ext (funext fun c ↦ Arrow.w (toKanFibrationArrow.app (Arrow.mk (f.hom.app c)))))

/-- `presheafKanFibrationFunctor` detects local equivalences via `HasLocalSimplicialLifts`. -/
theorem isLocalEquivalence_iff_hasLocalSimplicialLifts_replacement (f : Arrow (Cᵒᵖ ⥤ SSet.{u})) :
    IsLocalEquivalence J f.hom ↔
      HasLocalSimplicialLifts J ((presheafKanFibrationFunctor (C := C)).obj f).hom := by
  let m := toPresheafKanFibration f
  have h1 := isLocalEquivalence_iff_of_diagramWeakEquivSquare J (Arrow.w m).symm
    (fun c ↦ (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyne_toKanFibrationArrow_left (Arrow.mk (f.hom.app c))) |>.2)
    (fun c ↦ (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyne_toKanFibrationArrow_right (Arrow.mk (f.hom.app c))) |>.2)
  exact h1.trans (isLocalEquivalence_iff_hasLocalSimplicialLifts J _
    (fun c ↦ kanComplex_kanFibrationArrowFunctor_left (Arrow.mk (f.hom.app c)))
    (fun c ↦ kanComplex_kanFibrationArrowFunctor_right (Arrow.mk (f.hom.app c)))
    (fun c ↦ fibration_kanFibrationArrowFunctor (Arrow.mk (f.hom.app c))))

/-- Evaluation at an object `c : Cᵒᵖ` intertwines `presheafKanFibrationFunctor` with
`kanFibrationArrowFunctor`. -/
def presheafKanFibrationEvalIso (c : Cᵒᵖ) :
    presheafKanFibrationFunctor (C := C) ⋙ ((evaluation Cᵒᵖ SSet.{u}).obj c).mapArrow ≅
      ((evaluation Cᵒᵖ SSet.{u}).obj c).mapArrow ⋙ kanFibrationArrowFunctor.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    apply Arrow.hom_ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm)

instance : PreservesFilteredColimitsOfSize.{u, u} (presheafKanFibrationFunctor (C := C)) where
  preserves_filtered_colimits K _ _ := by
    have hEval (x : Cᵒᵖ) : PreservesColimitsOfShape K (((evaluation Cᵒᵖ SSet.{u}).obj x).mapArrow) := by
      refine ⟨fun {D} ↦ ⟨fun {col} hcol ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
      · exact isColimitOfPreserves (Arrow.leftFunc ⋙ (evaluation Cᵒᵖ SSet.{u}).obj x) hcol
      · exact isColimitOfPreserves (Arrow.rightFunc ⋙ (evaluation Cᵒᵖ SSet.{u}).obj x) hcol
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · apply evaluationJointlyReflectsColimits
      intro x
      let E := ((evaluation Cᵒᵖ SSet.{u}).obj x).mapArrow
      let : PreservesColimitsOfShape K E := hEval x
      let : PreservesColimitsOfShape K (E ⋙ kanFibrationArrowFunctor.{u}) := inferInstance
      let : PreservesColimitsOfShape K (presheafKanFibrationFunctor (C := C) ⋙ E) :=
        preservesColimitsOfShape_of_natIso (presheafKanFibrationEvalIso x).symm
      exact isColimitOfPreserves Arrow.leftFunc
        (isColimitOfPreserves (presheafKanFibrationFunctor (C := C) ⋙ E) hc)
    · apply evaluationJointlyReflectsColimits
      intro x
      let E := ((evaluation Cᵒᵖ SSet.{u}).obj x).mapArrow
      let : PreservesColimitsOfShape K E := hEval x
      let : PreservesColimitsOfShape K (E ⋙ kanFibrationArrowFunctor.{u}) := inferInstance
      let : PreservesColimitsOfShape K (presheafKanFibrationFunctor (C := C) ⋙ E) :=
        preservesColimitsOfShape_of_natIso (presheafKanFibrationEvalIso x).symm
      exact isColimitOfPreserves Arrow.rightFunc
        (isColimitOfPreserves (presheafKanFibrationFunctor (C := C) ⋙ E) hc)

end FunctorialReplacement

/-! ### Section 3: Local lifting against finite monomorphisms and two-out-of-three -/

/-- General strict local lifting sieve for an arbitrary morphism `i : K ⟶ L` in `SSet.{u}`. -/
@[expose] def generalStrictLiftSieve {E D : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D) {K L : SSet.{u}}
    (i : K ⟶ L) {c : C} (u : K ⟶ E.obj (op c)) (v : L ⟶ D.obj (op c)) : Sieve c where
  arrows d g := ∃ l : L ⟶ E.obj (op d), i ≫ l = u ≫ E.map g.op ∧ l ≫ p.app (op d) = v ≫ D.map g.op
  downward_closed {d e} {g} hg h := by
    obtain ⟨l, hl₁, hl₂⟩ := hg
    refine ⟨l ≫ E.map h.op, ?_, ?_⟩
    · rw [← Category.assoc, hl₁, Category.assoc, ← E.map_comp]; rfl
    · rw [Category.assoc, p.naturality h.op, ← Category.assoc, hl₂, Category.assoc, ← D.map_comp]
      rfl

private theorem generalStrictLiftSieve_comp {E D : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D)
    {K M L : SSet.{u}} {i₁ : K ⟶ M} {i₂ : M ⟶ L}
    (h₁ : ∀ (c : C) (u : K ⟶ E.obj (op c)) (v : M ⟶ D.obj (op c)),
      i₁ ≫ v = u ≫ p.app (op c) → generalStrictLiftSieve p i₁ u v ∈ J c)
    (h₂ : ∀ (c : C) (u : M ⟶ E.obj (op c)) (v : L ⟶ D.obj (op c)),
      i₂ ≫ v = u ≫ p.app (op c) → generalStrictLiftSieve p i₂ u v ∈ J c)
    (c : C) (u : K ⟶ E.obj (op c)) (v : L ⟶ D.obj (op c))
    (hsq : (i₁ ≫ i₂) ≫ v = u ≫ p.app (op c)) :
    generalStrictLiftSieve p (i₁ ≫ i₂) u v ∈ J c := by
  have hS₁ := h₁ c u (i₂ ≫ v) (by rw [← Category.assoc]; exact hsq)
  refine J.transitive hS₁ _ ?_
  intro d g hg
  obtain ⟨l₁, hl₁₁, hl₁₂⟩ := hg
  have hS₂ := h₂ d l₁ (v ≫ D.map g.op) (by rw [hl₁₂, Category.assoc])
  refine J.superset_covering ?_ hS₂
  intro e h hh
  obtain ⟨l₂, hl₂₁, hl₂₂⟩ := hh
  refine ⟨l₂, ?_, ?_⟩
  · rw [Category.assoc, hl₂₁, ← Category.assoc, hl₁₁, Category.assoc, ← E.map_comp]; rfl
  · rw [hl₂₂, Category.assoc, ← D.map_comp]; rfl

private theorem generalStrictLiftSieve_pushout {E D : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D)
    {K L K' L' : SSet.{u}} {i : K ⟶ L} {i' : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'}
    (po : IsPushout i a b i')
    (hi : ∀ (c : C) (u : K ⟶ E.obj (op c)) (v : L ⟶ D.obj (op c)),
      i ≫ v = u ≫ p.app (op c) → generalStrictLiftSieve p i u v ∈ J c)
    (c : C) (u' : K' ⟶ E.obj (op c)) (v' : L' ⟶ D.obj (op c))
    (hsq : i' ≫ v' = u' ≫ p.app (op c)) :
    generalStrictLiftSieve p i' u' v' ∈ J c := by
  have hS := hi c (a ≫ u') (b ≫ v') (by
    rw [← Category.assoc, po.w, Category.assoc, hsq, Category.assoc])
  refine J.superset_covering ?_ hS
  intro d g hg
  obtain ⟨l, hl₁, hl₂⟩ := hg
  refine ⟨po.desc l (u' ≫ E.map g.op) (by simpa [Category.assoc] using hl₁), ?_, ?_⟩
  · exact po.inr_desc _ _ _
  · apply po.hom_ext
    · rw [po.inl_desc_assoc, hl₂, Category.assoc]
    · rw [po.inr_desc_assoc, Category.assoc, p.naturality g.op, ← Category.assoc, ← hsq,
        Category.assoc]

private theorem generalStrictLiftSieve_finite_coproduct_boundary {E D : Cᵒᵖ ⥤ SSet.{u}}
    (p : E ⟶ D) (hp : HasLocalSimplicialLifts J p) {α : Type u} [Finite α] (m : ℕ)
    (c : C) (u : (∐ fun _ : α ↦ (∂Δ[m] : SSet.{u})) ⟶ E.obj (op c))
    (v : (∐ fun _ : α ↦ (Δ[m] : SSet.{u})) ⟶ D.obj (op c))
    (hsq : Limits.Sigma.map (fun _ : α ↦ (SSet.boundary m).ι) ≫ v = u ≫ p.app (op c)) :
    generalStrictLiftSieve p (Limits.Sigma.map (fun _ : α ↦ (SSet.boundary m).ι)) u v ∈ J c := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsq_k (k : α) :
      (SSet.boundary m).ι ≫ (Sigma.ι (fun _ : α ↦ (Δ[m] : SSet.{u})) k ≫ v) =
        (Sigma.ι (fun _ : α ↦ (∂Δ[m] : SSet.{u})) k ≫ u) ≫ p.app (op c) := by
    rw [← Category.assoc, ← Limits.Sigma.ι_map (fun _ : α ↦ (SSet.boundary m).ι) k,
      Category.assoc, hsq, Category.assoc]
  have hmem : ∀ s : Finset α,
      (s.inf fun k ↦ strictLiftSieve p
        (Sigma.ι (fun _ : α ↦ (∂Δ[m] : SSet.{u})) k ≫ u)
        (Sigma.ι (fun _ : α ↦ (Δ[m] : SSet.{u})) k ≫ v)) ∈ J c := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.inf_empty]
      exact J.top_mem c
    | @insert k s _ ih =>
      rw [Finset.inf_insert]
      exact J.intersection_covering (hp c m _ _ (hsq_k k)) ih
  refine J.superset_covering ?_ (hmem Finset.univ)
  intro d g hg
  have hlift (k : α) : HasStrictLift (p.app (op d))
      ((Sigma.ι (fun _ : α ↦ (∂Δ[m] : SSet.{u})) k ≫ u) ≫ E.map g.op)
      ((Sigma.ι (fun _ : α ↦ (Δ[m] : SSet.{u})) k ≫ v) ≫ D.map g.op) :=
    (Finset.inf_le (f := fun k ↦ strictLiftSieve p
        (Sigma.ι (fun _ : α ↦ (∂Δ[m] : SSet.{u})) k ≫ u)
        (Sigma.ι (fun _ : α ↦ (Δ[m] : SSet.{u})) k ≫ v)) (Finset.mem_univ k)) g hg
  choose l hl₁ hl₂ using hlift
  refine ⟨Sigma.desc l, ?_, ?_⟩
  · apply Limits.Sigma.hom_ext; intro k
    rw [Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, hl₁ k, Category.assoc]
  · apply Limits.Sigma.hom_ext; intro k
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, hl₂ k, Category.assoc]

/-- Local strict simplicial boundary lifting implies local strict lifting against every
monomorphism `i : K ⟶ L` whose target `L` has bounded dimension and finitely many simplices in
each degree below that bound. -/
theorem HasLocalSimplicialLifts.hasLocalLifts_of_finite_mono {E D : Cᵒᵖ ⥤ SSet.{u}}
    {p : E ⟶ D} (hp : HasLocalSimplicialLifts J p) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    {dim : ℕ} [L.HasDimensionLT dim] (hfin : ∀ m < dim, Finite (L _⦋m⦌))
    (c : C) (u : K ⟶ E.obj (op c)) (v : L ⟶ D.obj (op c))
    (hsq : i ≫ v = u ≫ p.app (op c)) :
    generalStrictLiftSieve p i u v ∈ J c := by
  open SSet.relativeCellComplexOfMono in
  have hstep : ∀ d ≤ dim, ∀ (c : C)
      (u : (skeletonOfMono i 0 : SSet.{u}) ⟶ E.obj (op c))
      (v : (skeletonOfMono i d : SSet.{u}) ⟶ D.obj (op c)),
      Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le d)) ≫ v = u ≫ p.app (op c) →
      generalStrictLiftSieve p (Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le d)))
        u v ∈ J c := by
    intro d
    induction d with
    | zero =>
      intro _ c u v hsq0
      have htop : generalStrictLiftSieve p
          (Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le 0))) u v = ⊤ := by
        ext d g
        simp only [Sieve.top_apply, iff_true]
        refine ⟨u ≫ E.map g.op, by simp, ?_⟩
        rw [Category.assoc, p.naturality g.op, ← Category.assoc, ← hsq0, Subcomplex.homOfLE_refl,
          Category.id_comp]
      rw [htop]
      exact J.top_mem c
    | succ d ih =>
      intro hd c u v hsqd
      have hcomp : Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le (d + 1))) =
          Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le d)) ≫ r i d := rfl
      rw [hcomp] at hsqd ⊢
      refine generalStrictLiftSieve_comp J p (ih (Nat.le_of_succ_le hd)) ?_ c u v hsqd
      have hCellFin : Finite (Cell i d) := by
        have := hfin d hd
        exact Finite.of_injective (fun x : Cell i d ↦ x.simplex) fun x y hxy ↦ by
          cases x; cases y; congr
      intro c' u' v' hsq'
      exact generalStrictLiftSieve_pushout J p (isPushout i d).flip
        (fun c'' u'' v'' hsq'' ↦
          generalStrictLiftSieve_finite_coproduct_boundary J p hp d c'' u'' v'' hsq'')
        c' u' v' hsq'
  have htop : skeletonOfMono i dim = ⊤ := by
    apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ dim).2
    intro r hr x _
    rw [skeletonOfMono_obj_eq_top i hr]
    exact Set.mem_univ _
  have hzero : skeletonOfMono i 0 = Subcomplex.range i := skeletonOfMono_zero i
  let e₀ : K ≅ (skeletonOfMono i 0 : SSet.{u}) :=
    asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso hzero.symm
  let e₁ : (skeletonOfMono i dim : SSet.{u}) ≅ L :=
    Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso L
  let j₀ : (skeletonOfMono i 0 : SSet.{u}) ⟶ (skeletonOfMono i dim : SSet.{u}) :=
    Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le dim))
  have hfac : i = e₀.hom ≫ j₀ ≫ e₁.hom := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x; rfl
  have hS := hstep dim le_rfl c (e₀.inv ≫ u) (e₁.hom ≫ v) (by
    change j₀ ≫ e₁.hom ≫ v = (e₀.inv ≫ u) ≫ p.app (op c)
    calc j₀ ≫ e₁.hom ≫ v = e₀.inv ≫ (e₀.hom ≫ j₀ ≫ e₁.hom) ≫ v := by simp [Category.assoc]
      _ = e₀.inv ≫ i ≫ v := by rw [← hfac]
      _ = (e₀.inv ≫ u) ≫ p.app (op c) := by rw [hsq, Category.assoc])
  refine J.superset_covering ?_ hS
  intro d g hg
  obtain ⟨l, hl₁, hl₂⟩ := hg
  refine ⟨e₁.inv ≫ l, ?_, ?_⟩
  · calc i ≫ e₁.inv ≫ l = (e₀.hom ≫ j₀ ≫ e₁.hom) ≫ e₁.inv ≫ l := by rw [← hfac]
      _ = e₀.hom ≫ j₀ ≫ l := by simp [Category.assoc]
      _ = e₀.hom ≫ (e₀.inv ≫ u) ≫ E.map g.op := by rw [hl₁]
      _ = u ≫ E.map g.op := by simp [Category.assoc]
  · rw [Category.assoc, hl₂, ← Category.assoc, Iso.inv_hom_id_assoc]

private theorem hasLocalSimplicialLifts_comp {E B D : Cᵒᵖ ⥤ SSet.{u}}
    {f : E ⟶ B} {g : B ⟶ D} (hf : HasLocalSimplicialLifts J f)
    (hg : HasLocalSimplicialLifts J g) : HasLocalSimplicialLifts J (f ≫ g) := by
  intro c n u v hsq
  have hS := hg c n (u ≫ f.app (op c)) v (by simpa [Category.assoc] using hsq)
  refine J.transitive hS _ ?_
  intro d k hk
  obtain ⟨lB, hlB₁, hlB₂⟩ := hk
  have hT := hf d n (u ≫ E.map k.op) lB (by
    rw [hlB₁, Category.assoc, ← f.naturality k.op, Category.assoc])
  refine J.superset_covering ?_ hT
  intro e m hm
  obtain ⟨lE, hlE₁, hlE₂⟩ := hm
  refine ⟨lE, ?_, ?_⟩
  · rw [hlE₁, Category.assoc, ← E.map_comp]; rfl
  · change lE ≫ f.app (op e) ≫ g.app (op e) = _
    rw [← Category.assoc, hlE₂, Category.assoc, g.naturality m.op, ← Category.assoc, hlB₂,
      Category.assoc, ← D.map_comp]
    rfl

private theorem hasLocalSimplicialLifts_of_precomp {E B D : Cᵒᵖ ⥤ SSet.{u}}
    {f : E ⟶ B} {g : B ⟶ D} (hf : HasLocalSimplicialLifts J f)
    (hfg : HasLocalSimplicialLifts J (f ≫ g)) : HasLocalSimplicialLifts J g := by
  intro c n u v hsq
  have hfin : ∀ m < n, Finite ((∂Δ[n] : SSet.{u}) _⦋m⦌) := fun m _ ↦ inferInstance
  have hS := hf.hasLocalLifts_of_finite_mono J (initial.to (∂Δ[n] : SSet.{u})) (dim := n) hfin
    c (initial.to (E.obj (op c))) u (initialIsInitial.hom_ext _ _)
  refine J.transitive hS _ ?_
  intro d k hk
  obtain ⟨u_lift, -, hu_lift⟩ := hk
  have hT := hfg d n u_lift (v ≫ D.map k.op) (by
    change (SSet.boundary n).ι ≫ v ≫ D.map k.op = u_lift ≫ f.app (op d) ≫ g.app (op d)
    rw [← Category.assoc, hsq, Category.assoc, ← g.naturality k.op, ← Category.assoc, ← hu_lift,
      Category.assoc])
  refine J.superset_covering ?_ hT
  intro e m hm
  obtain ⟨lE, hlE₁, hlE₂⟩ := hm
  refine ⟨lE ≫ f.app (op e), ?_, ?_⟩
  · rw [← Category.assoc, hlE₁, Category.assoc, f.naturality m.op, ← Category.assoc, hu_lift,
      Category.assoc, ← B.map_comp]
    rfl
  · change lE ≫ (f ≫ g).app (op e) = _
    rw [hlE₂, Category.assoc, ← D.map_comp]
    rfl

private theorem hasLocalSimplicialLifts_of_postcomp {E B D : Cᵒᵖ ⥤ SSet.{u}}
    {f : E ⟶ B} {g : B ⟶ D} (hfFib : ∀ c, Fibration (f.app c))
    (hg : HasLocalSimplicialLifts J g) (hfg : HasLocalSimplicialLifts J (f ≫ g)) :
    HasLocalSimplicialLifts J f := by
  intro c n u v hsq
  have hS := hfg c n u (v ≫ g.app (op c)) (by
    change (SSet.boundary n).ι ≫ v ≫ g.app (op c) = u ≫ f.app (op c) ≫ g.app (op c)
    rw [← Category.assoc, hsq, Category.assoc])
  refine J.transitive hS _ ?_
  intro d k hk
  obtain ⟨l₀, hl₀₁, hl₀₂⟩ := hk
  let K : ((Δ[1] : SSet.{u}) ⊗ Δ[n]).Subcomplex := (boundary 1).unionProd (boundary n)
  let hpo := Subcomplex.unionProd.pushoutObjObj (boundary.{u} 1) (boundary.{u} n)
  let endsB : (∂Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ B.obj (op d) :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦
        if (stdSimplex.asOrderHom p.1.1) 0 = 0 then
          (l₀ ≫ f.app (op d)).app m p.2
        else
          (v ≫ B.map k.op).app m p.2
      naturality := fun {m₁ m₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨s, x⟩
        have hs : (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map θ s).1)) 0 =
            (stdSimplex.asOrderHom s.1) 0 := by
          rcases m₁ with ⟨⟨r₁⟩⟩; rcases m₂ with ⟨⟨r₂⟩⟩
          obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range s.1).1 s.property
          have h1 : s.1 (θ.unop.toOrderHom 0) ≠ i := fun h ↦ hi ⟨_, h⟩
          have h2 : s.1 0 ≠ i := fun h ↦ hi ⟨_, h⟩
          change s.1 (θ.unop.toOrderHom 0) = s.1 0
          fin_cases i <;> omega
        change (if (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map θ s).1)) 0 = 0 then _ else _) =
          (B.obj (op d)).map θ (if (stdSimplex.asOrderHom s.1) 0 = 0 then _ else _)
        rw [hs]
        split
        · exact ConcreteCategory.congr_hom ((l₀ ≫ f.app (op d)).naturality θ) x
        · exact ConcreteCategory.congr_hom ((v ≫ B.map k.op).naturality θ) x }
  let sideB : (Δ[1] : SSet.{u}) ⊗ ∂Δ[n] ⟶ B.obj (op d) :=
    snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ (u ≫ E.map k.op) ≫ f.app (op d)
  have hcompat : ((boundary 1).ι ▷ ∂Δ[n]) ≫ sideB = ((∂Δ[1] : SSet.{u}) ◁ (boundary n).ι) ≫ endsB := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨s, x⟩
    change ((u ≫ E.map k.op) ≫ f.app (op d)).app m x =
      if (stdSimplex.asOrderHom s.1) 0 = 0 then
        (l₀ ≫ f.app (op d)).app m ((boundary n).ι.app m x)
      else
        (v ≫ B.map k.op).app m ((boundary n).ι.app m x)
    split
    · have hl₀' : (boundary n).ι ≫ l₀ ≫ f.app (op d) = (u ≫ E.map k.op) ≫ f.app (op d) := by
        rw [← Category.assoc, hl₀₁]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀' m) x).symm
    · have hv' : (boundary n).ι ≫ v ≫ B.map k.op = (u ≫ E.map k.op) ≫ f.app (op d) := by
        rw [← Category.assoc, hsq, Category.assoc, ← f.naturality k.op, Category.assoc]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hv' m) x).symm
  let bndB : hpo.pt ⟶ B.obj (op d) := hpo.isPushout.desc sideB endsB hcompat
  let constD : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ D.obj (op d) :=
    snd (Δ[1] : SSet.{u}) Δ[n] ≫ (v ≫ B.map k.op) ≫ g.app (op d)
  have hsq_prism : hpo.ι ≫ constD = bndB ≫ g.app (op d) := by
    apply hpo.hom_ext
    · rw [← Category.assoc, hpo.inl_ι, hpo.isPushout.inl_desc_assoc]
      dsimp only [sideB, constD]
      change ((Δ[1] : SSet.{u}) ◁ (boundary n).ι) ≫ snd (Δ[1] : SSet.{u}) Δ[n] ≫ _ = _
      rw [whiskerLeft_snd_assoc]
      simp only [Category.assoc]
      apply congrArg (snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ ·)
      rw [← Category.assoc, ← Category.assoc, hsq, Category.assoc, Category.assoc,
        ← Category.assoc (f.app (op c)), ← f.naturality k.op]
      simp only [Category.assoc]
    · rw [← Category.assoc, hpo.inr_ι, hpo.isPushout.inr_desc_assoc]
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨s, x⟩
      change ((v ≫ B.map k.op) ≫ g.app (op d)).app m x =
        (g.app (op d)).app m (if (stdSimplex.asOrderHom s.1) 0 = 0 then
          (l₀ ≫ f.app (op d)).app m x else (v ≫ B.map k.op).app m x)
      split
      · have hfg_eq : (l₀ ≫ f.app (op d)) ≫ g.app (op d) = (v ≫ B.map k.op) ≫ g.app (op d) := by
          rw [Category.assoc]
          change l₀ ≫ (f ≫ g).app (op d) = _
          rw [hl₀₂, Category.assoc, ← g.naturality k.op, Category.assoc]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfg_eq m) x).symm
      · rfl
  let : (((curriedTensor SSet.{u}).obj Δ[1]).obj Δ[n]).HasDimensionLT (n + 2) := by
    change ((Δ[1] : SSet.{u}) ⊗ Δ[n]).HasDimensionLT (n + 2)
    rw [show n + 2 = 1 + n + 1 by omega]
    infer_instance
  have hfin : ∀ m < n + 2, Finite ((((curriedTensor SSet.{u}).obj Δ[1]).obj Δ[n]) _⦋m⦌) :=
    fun m _ ↦ inferInstanceAs (Finite (((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋m⦌))
  let : Mono hpo.ι := inferInstanceAs (Mono K.ι)
  have hT := hg.hasLocalLifts_of_finite_mono J hpo.ι (dim := n + 2) hfin d bndB constD hsq_prism
  refine J.superset_covering ?_ hT
  intro e m hm
  obtain ⟨H_B, hH_B, -⟩ := hm
  let : Fibration (f.app (op e)) := hfFib (op e)
  have hHB_side : ((Δ[1] : SSet.{u}) ◁ (boundary n).ι) ≫ H_B =
      (snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ (u ≫ E.map (m ≫ k).op)) ≫ f.app (op e) := by
    have h1 : hpo.inl ≫ hpo.ι ≫ H_B = hpo.inl ≫ bndB ≫ B.map m.op := congrArg (hpo.inl ≫ ·) hH_B
    rw [← Category.assoc, hpo.inl_ι, ← Category.assoc, hpo.isPushout.inl_desc] at h1
    refine h1.trans ?_
    dsimp only [sideB]
    rw [Category.assoc, Category.assoc, ← f.naturality m.op]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc]
    rfl
  have hHB_ends : ((boundary 1).ι ▷ Δ[n]) ≫ H_B = endsB ≫ B.map m.op := by
    have h1 : hpo.inr ≫ hpo.ι ≫ H_B = hpo.inr ≫ bndB ≫ B.map m.op := congrArg (hpo.inr ≫ ·) hH_B
    rw [← Category.assoc, hpo.inr_ι, ← Category.assoc, hpo.isPushout.inr_desc] at h1
    exact h1
  have hHB_face (right : Bool) : RealizedPrism.face (Δ[n] : SSet.{u}) right ≫ H_B =
      if right then v ≫ B.map (m ≫ k).op else (l₀ ≫ E.map m.op) ≫ f.app (op e) := by
    apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
    let ep : (∂Δ[1] : SSet.{u}).obj r := ⟨RealizedPrism.endpointSimplex right r, by
      rcases r with ⟨⟨q⟩⟩
      refine (mem_boundary_iff_notMem_range _).2 ⟨if right then 0 else 1, ?_⟩
      rintro ⟨j, hj⟩
      cases right <;> simp [RealizedPrism.endpointSimplex, stdSimplex.const] at hj⟩
    have hface : (RealizedPrism.face (Δ[n] : SSet.{u}) right).app r x =
        ((boundary 1).ι ▷ Δ[n]).app r (ep, x) := RealizedPrism.face_app right r x
    have h2 : H_B.app r (((boundary 1).ι ▷ Δ[n]).app r (ep, x)) =
        (endsB ≫ B.map m.op).app r (ep, x) :=
      congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ B.obj (op e) ↦ φ.app r (ep, x)) hHB_ends
    change H_B.app r ((RealizedPrism.face (Δ[n] : SSet.{u}) right).app r x) = _
    rw [hface]
    refine h2.trans ?_
    cases right
    · change (B.map m.op).app r (if (0 : Fin 2) = 0 then
          (l₀ ≫ f.app (op d)).app r x else (v ≫ B.map k.op).app r x) = _
      simp only [↓reduceIte]
      exact (congrArg (fun φ : Δ[n] ⟶ B.obj (op e) ↦ φ.app r x)
        (by rw [Category.assoc, ← f.naturality m.op, ← Category.assoc] :
          (l₀ ≫ f.app (op d)) ≫ B.map m.op = (l₀ ≫ E.map m.op) ≫ f.app (op e)))
    · change (B.map m.op).app r (if (1 : Fin 2) = 0 then
          (l₀ ≫ f.app (op d)).app r x else (v ≫ B.map k.op).app r x) = _
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by decide))]
      have hv_eq : (v ≫ B.map k.op) ≫ B.map m.op = v ≫ B.map (m ≫ k).op := by
        rw [Category.assoc, ← B.map_comp]; rfl
      exact congrArg (fun φ : Δ[n] ⟶ B.obj (op e) ↦ φ.app r x) hv_eq
  exact hasStrictLift_of_squareHomotopy_of_fibration (f.app (op e)) false
    (snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ u ≫ E.map (m ≫ k).op) H_B
    (by rw [RealizedPrism.face_snd_assoc]) (by rw [RealizedPrism.face_snd_assoc])
    (by simpa using hHB_face false) (by simpa using hHB_face true)
    hHB_side ⟨l₀ ≫ E.map m.op, by rw [← Category.assoc, hl₀₁, Category.assoc, ← E.map_comp]; rfl, rfl⟩

/-- **Two-out-of-three** for the class of local equivalences. -/
instance localEquivalences_hasTwoOutOfThreeProperty :
    (localEquivalences J).HasTwoOutOfThreeProperty := by
  have reduce : ∀ {F G H : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) (g : G ⟶ H),
      ∃ (F' G' H' : Cᵒᵖ ⥤ SSet.{u})
        (f' : F' ⟶ G') (g' : G' ⟶ H'),
        (∀ c, (F'.obj c).KanComplex) ∧ (∀ c, (G'.obj c).KanComplex) ∧
        (∀ c, (H'.obj c).KanComplex) ∧
        (∀ c, Fibration (f'.app c)) ∧ (∀ c, Fibration (g'.app c)) ∧
        (IsLocalEquivalence J f ↔ HasLocalSimplicialLifts J f') ∧
        (IsLocalEquivalence J g ↔ HasLocalSimplicialLifts J g') ∧
        (IsLocalEquivalence J (f ≫ g) ↔ HasLocalSimplicialLifts J (f' ≫ g')) := by
    intro F G H f g
    let R := filteredColimitKanReplacement.{u}
    let η := filteredColimitKanReplacementUnit.{u}
    let H' : Cᵒᵖ ⥤ SSet.{u} := H ⋙ R
    let G0 : Cᵒᵖ ⥤ SSet.{u} := G ⋙ R
    let F0 : Cᵒᵖ ⥤ SSet.{u} := F ⋙ R
    have hH' : ∀ c, (H'.obj c).KanComplex := fun c ↦ kanComplex_filteredColimitKanReplacement _
    have hG0 : ∀ c, (G0.obj c).KanComplex := fun c ↦ kanComplex_filteredColimitKanReplacement _
    have hF0 : ∀ c, (F0.obj c).KanComplex := fun c ↦ kanComplex_filteredColimitKanReplacement _
    obtain ⟨G', iG, g', hg_fac, hG'_spec⟩ :=
      exists_compatibleKanFibrationReplacement (Functor.whiskerRight g R) hG0 hH'
    obtain ⟨F', iF, f', hf_fac, hF'_spec⟩ :=
      exists_compatibleKanFibrationReplacement (Functor.whiskerRight f R ≫ iG) hF0
        (fun c ↦ (hG'_spec c).1)
    let aF : F ⟶ F' := Functor.whiskerLeft F η ≫ iF
    let aG : G ⟶ G' := Functor.whiskerLeft G η ≫ iG
    let aH : H ⟶ H' := Functor.whiskerLeft H η
    have haH_we : ∀ c, simplicialGeometricWeakEquivalences (aH.app c) := fun c ↦
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyneExtensions_filteredColimitKanReplacementUnit _) |>.2
    have haG_we : ∀ c, simplicialGeometricWeakEquivalences (aG.app c) := fun c ↦ by
      have h1 : simplicialGeometricWeakEquivalences (η.app (G.obj c)) :=
        (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
          (anodyneExtensions_filteredColimitKanReplacementUnit _) |>.2
      have h2 : simplicialGeometricWeakEquivalences (iG.app c) :=
        (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
          (hG'_spec c).2.1 |>.2
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 (by
        let := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h1
        let := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h2
        change IsIso (toKanHomotopyCategory.map (η.app (G.obj c) ≫ iG.app c))
        rw [Functor.map_comp]; infer_instance)
    have haF_we : ∀ c, simplicialGeometricWeakEquivalences (aF.app c) := fun c ↦ by
      have h1 : simplicialGeometricWeakEquivalences (η.app (F.obj c)) :=
        (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
          (anodyneExtensions_filteredColimitKanReplacementUnit _) |>.2
      have h2 : simplicialGeometricWeakEquivalences (iF.app c) :=
        (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
          (hF'_spec c).2.1 |>.2
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 (by
        let := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h1
        let := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h2
        change IsIso (toKanHomotopyCategory.map (η.app (F.obj c) ≫ iF.app c))
        rw [Functor.map_comp]; infer_instance)
    have wf : f ≫ aG = aF ≫ f' := by
      dsimp only [aF, aG]
      rw [Category.assoc, hf_fac, ← Category.assoc, ← Category.assoc]
      congr 1
      apply NatTrans.ext; funext c
      exact η.naturality (f.app c)
    have wg : g ≫ aH = aG ≫ g' := by
      dsimp only [aG, aH]
      rw [Category.assoc, hg_fac]
      apply NatTrans.ext; funext c
      exact η.naturality (g.app c)
    have wfg : (f ≫ g) ≫ aH = aF ≫ (f' ≫ g') := by
      rw [Category.assoc, wg, ← Category.assoc, wf, Category.assoc]
    have hfg_fib : ∀ c, Fibration ((f' ≫ g').app c) := fun c ↦ by
      let := (hF'_spec c).2.2.2
      let := (hG'_spec c).2.2.2
      change Fibration (f'.app c ≫ g'.app c)
      infer_instance
    refine ⟨F', G', H', f', g', fun c ↦ (hF'_spec c).1, fun c ↦ (hG'_spec c).1, hH',
      fun c ↦ (hF'_spec c).2.2.2, fun c ↦ (hG'_spec c).2.2.2, ?_, ?_, ?_⟩
    · exact (isLocalEquivalence_iff_of_diagramWeakEquivSquare J wf haF_we haG_we).trans
        (isLocalEquivalence_iff_hasLocalSimplicialLifts J f' (fun c ↦ (hF'_spec c).1)
          (fun c ↦ (hG'_spec c).1) (fun c ↦ (hF'_spec c).2.2.2))
    · exact (isLocalEquivalence_iff_of_diagramWeakEquivSquare J wg haG_we haH_we).trans
        (isLocalEquivalence_iff_hasLocalSimplicialLifts J g' (fun c ↦ (hG'_spec c).1) hH'
          (fun c ↦ (hG'_spec c).2.2.2))
    · exact (isLocalEquivalence_iff_of_diagramWeakEquivSquare J wfg haF_we haH_we).trans
        (isLocalEquivalence_iff_hasLocalSimplicialLifts J (f' ≫ g') (fun c ↦ (hF'_spec c).1) hH'
          hfg_fib)
  refine
    { comp_mem := fun f g hf hg ↦ by
        obtain ⟨_, _, _, f', g', _, _, _, _, _, hf', hg', hfg'⟩ := reduce f g
        exact hfg'.2 (hasLocalSimplicialLifts_comp J (hf'.1 hf) (hg'.1 hg))
      of_precomp := fun f g hf hfg ↦ by
        obtain ⟨_, _, _, f', g', _, _, _, _, _, hf', hg', hfg'⟩ := reduce f g
        exact hg'.2 (hasLocalSimplicialLifts_of_precomp J (hf'.1 hf) (hfg'.1 hfg))
      of_postcomp := fun f g hg hfg ↦ by
        obtain ⟨_, _, _, f', g', _, _, _, hfFib, _, hf', hg', hfg'⟩ := reduce f g
        exact hf'.2 (hasLocalSimplicialLifts_of_postcomp J hfFib (hg'.1 hg) (hfg'.1 hfg)) }

/-! ### Section 4: Stability under small filtered colimits -/

/-- Local equivalences are closed under small filtered colimits in `Arrow (Cᵒᵖ ⥤ SSet.{u})`. -/
instance localEquivalences_isStableUnderFilteredColimits :
    (localEquivalences J).IsStableUnderFilteredColimits.{u, u} where
  isStableUnderColimitsOfShape K _ _ := by
    constructor
    intro X Y cX cY hX hY e he f hf
    let D : K ⥤ Arrow (Cᵒᵖ ⥤ SSet.{u}) :=
      { obj k := Arrow.mk (e.app k)
        map g := Arrow.homMk (X.map g) (Y.map g) (e.naturality g) }
    let cD : Cocone D := ⟨Arrow.mk f, { app k := Arrow.homMk (cX.ι.app k) (cY.ι.app k) (hf k) }⟩
    have hcD : IsColimit cD := Comma.fstSndJointlyReflectColimit hX hY
    let Φ := presheafKanFibrationFunctor (C := C)
    have hcΦ : IsColimit (Φ.mapCocone cD) := isColimitOfPreserves Φ hcD
    change IsLocalEquivalence J (Arrow.mk f).hom
    rw [isLocalEquivalence_iff_hasLocalSimplicialLifts_replacement J (Arrow.mk f)]
    intro c n u v hsq
    let evL := (Arrow.leftFunc : Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ _) ⋙ (evaluation Cᵒᵖ SSet.{u}).obj (op c)
    let evR := (Arrow.rightFunc : Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ _) ⋙ (evaluation Cᵒᵖ SSet.{u}).obj (op c)
    have hcolL : IsColimit (evL.mapCocone (Φ.mapCocone cD)) := isColimitOfPreserves evL hcΦ
    have hcolR : IsColimit (evR.mapCocone (Φ.mapCocone cD)) := isColimitOfPreserves evR hcΦ
    obtain ⟨k₁, u₁, hu₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcolL u
    obtain ⟨k₂, v₁, hv₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcolR v
    let k₃ := IsFiltered.max k₁ k₂
    let u₃ := u₁ ≫ ((D ⋙ Φ) ⋙ evL).map (IsFiltered.leftToMax k₁ k₂)
    let v₃ := v₁ ≫ ((D ⋙ Φ) ⋙ evR).map (IsFiltered.rightToMax k₁ k₂)
    have hu₃ : u₃ ≫ (evL.mapCocone (Φ.mapCocone cD)).ι.app k₃ = u := by
      dsimp only [u₃]; rw [Category.assoc, (evL.mapCocone (Φ.mapCocone cD)).w, hu₁]
    have hv₃ : v₃ ≫ (evR.mapCocone (Φ.mapCocone cD)).ι.app k₃ = v := by
      dsimp only [v₃]; rw [Category.assoc, (evR.mapCocone (Φ.mapCocone cD)).w, hv₁]
    have hcomp_eq : ((SSet.boundary n).ι ≫ v₃) ≫ (evR.mapCocone (Φ.mapCocone cD)).ι.app k₃ =
        (u₃ ≫ ((Φ.obj (D.obj k₃)).hom).app (op c)) ≫ (evR.mapCocone (Φ.mapCocone cD)).ι.app k₃ := by
      rw [Category.assoc, hv₃, hsq, ← hu₃, Category.assoc]
      have hw := NatTrans.congr_app (Arrow.w (Φ.map (cD.ι.app k₃))) (op c)
      rw [Category.assoc]
      exact congrArg (u₃ ≫ ·) hw
    obtain ⟨k, α, β, hαβ⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcolR
      ((SSet.boundary n).ι ≫ v₃) (u₃ ≫ ((Φ.obj (D.obj k₃)).hom).app (op c)) hcomp_eq
    let k' := IsFiltered.coeq α β
    let γ := IsFiltered.coeqHom α β
    have hαγ : α ≫ γ = β ≫ γ := IsFiltered.coeq_condition α β
    let u' := u₃ ≫ ((D ⋙ Φ) ⋙ evL).map (α ≫ γ)
    let v' := v₃ ≫ ((D ⋙ Φ) ⋙ evR).map (α ≫ γ)
    have hsq' : (SSet.boundary n).ι ≫ v' = u' ≫ ((Φ.obj (D.obj k')).hom).app (op c) := by
      dsimp only [u', v']
      rw [← Category.assoc, ((D ⋙ Φ) ⋙ evR).map_comp, ← Category.assoc, hαβ, hαγ,
        Category.assoc, ← ((D ⋙ Φ) ⋙ evR).map_comp, Category.assoc]
      have hnat : ((Φ.map (D.map (β ≫ γ))).left).app (op c) ≫ ((Φ.obj (D.obj k')).hom).app (op c) =
          ((Φ.obj (D.obj k₃)).hom).app (op c) ≫ ((Φ.map (D.map (β ≫ γ))).right).app (op c) :=
        NatTrans.congr_app (Arrow.w (Φ.map (D.map (β ≫ γ)))) (op c)
      exact (congrArg (u₃ ≫ ·) hnat.symm).trans (Category.assoc u₃ _ _).symm
    have hk' : HasLocalSimplicialLifts J (Φ.obj (D.obj k')).hom :=
      (isLocalEquivalence_iff_hasLocalSimplicialLifts_replacement J (D.obj k')).1 (he k')
    refine J.superset_covering ?_ (hk' c n u' v' hsq')
    intro d g hg
    obtain ⟨l, hl₁, hl₂⟩ := hg
    refine ⟨l ≫ (Φ.map (cD.ι.app k')).left.app (op d), ?_, ?_⟩
    · rw [← Category.assoc, hl₁, Category.assoc, (Φ.map (cD.ι.app k')).left.naturality g.op,
        ← Category.assoc]
      congr 1
      dsimp only [u']
      rw [Category.assoc]
      exact (congrArg (u₃ ≫ ·) ((evL.mapCocone (Φ.mapCocone cD)).w (α ≫ γ))).trans hu₃
    · have hw : ((Φ.map (cD.ι.app k')).left).app (op d) ≫
          ((presheafKanFibrationFunctor (C := C)).obj (Arrow.mk f)).hom.app (op d) =
          ((Φ.obj (D.obj k')).hom).app (op d) ≫ ((Φ.map (cD.ι.app k')).right).app (op d) :=
        NatTrans.congr_app (Arrow.w (Φ.map (cD.ι.app k'))) (op d)
      rw [Category.assoc, hw, ← Category.assoc, hl₂, Category.assoc,
        (Φ.map (cD.ι.app k')).right.naturality g.op, ← Category.assoc]
      congr 1
      dsimp only [v']
      rw [Category.assoc]
      exact (congrArg (v₃ ≫ ·) ((evR.mapCocone (Φ.mapCocone cD)).w (α ≫ γ))).trans hv₃

/-! ### Section 5: Accessibility and perfection of `localEquivalences J` -/

section Accessibility

attribute [local instance] Cardinal.fact_isRegular_aleph0

private abbrev AllMorphisms (C : Type u) [SmallCategory C] := Σ (d c : C), d ⟶ c

private abbrev localAccessibilityRank (C : Type u) [SmallCategory C] : Cardinal.{u} :=
  Order.succ (2 ^ max (Cardinal.aleph0.{u}) (Cardinal.mk (AllMorphisms C)))

private theorem fact_isRegular_localAccessibilityRank (C : Type u) [SmallCategory C] :
    Fact (localAccessibilityRank C).IsRegular :=
  ⟨Cardinal.isRegular_succ ((le_max_left _ _).trans (Cardinal.cantor _).le)⟩

private theorem aleph0_sharplyLT_localAccessibilityRank (C : Type u) [SmallCategory C] :
    letI := fact_isRegular_localAccessibilityRank C
    Cardinal.aleph0.{u}.SharplyLT (localAccessibilityRank C) := by
  let : Fact (localAccessibilityRank C).IsRegular := fact_isRegular_localAccessibilityRank C
  exact Cardinal.SharplyLT.succ_two_pow_of_le (le_max_left _ _) (le_max_left _ _)

private theorem hasCardinalLT_sieve_localAccessibilityRank {c : C} (S : Sieve c) :
    HasCardinalLT (Σ d : C, {g : d ⟶ c // S g}) (localAccessibilityRank C) := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  have hinj : Function.Injective (fun x : (Σ d : C, {g : d ⟶ c // S g}) ↦
      (⟨x.1, c, x.2.1⟩ : AllMorphisms C)) := by
    rintro ⟨d₁, ⟨g₁, _⟩⟩ ⟨d₂, ⟨g₂, _⟩⟩ h
    cases h
    rfl
  exact (Cardinal.mk_le_of_injective hinj).trans_lt
    ((le_max_right _ _).trans_lt ((Cardinal.cantor _).trans (Order.lt_succ _)))

private abbrev boundarySquare (n : ℕ) : Arrow SSet.{u} := Arrow.mk (SSet.boundary.{u} n).ι

private instance (n : ℕ) : IsFinitelyPresentable.{u} (boundarySquare.{u} n) :=
  Comma.isCardinalPresentable_mk (F₁ := 𝟭 SSet.{u}) (F₂ := 𝟭 SSet.{u})
    (X₁ := (∂Δ[n] : SSet.{u})) (X₂ := (Δ[n] : SSet.{u})) (SSet.boundary.{u} n).ι

/-- Functor sending an arrow `f` of simplicial presheaves to the set of boundary squares of its
Kan-fibration replacement at `(c, n)`. -/
private def boundarySquaresAt (c : C) (n : ℕ) : Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ Type u :=
  presheafKanFibrationFunctor (C := C) ⋙
    ((evaluation Cᵒᵖ SSet.{u}).obj (op c)).mapArrow ⋙
    coyoneda.obj (op (boundarySquare.{u} n))

/-- A covering sieve `S ∈ J c`, a boundary square `sq` for `Φ(a)` at `c`, and strict lifts for
every morphism in `S`. -/
private structure CoveredLift (c : C) (n : ℕ) (a : Arrow (Cᵒᵖ ⥤ SSet.{u})) where
  sieve : Sieve c
  mem : sieve ∈ J c
  sq : (boundarySquaresAt c n).obj a
  lift : ∀ (d : C) (g : d ⟶ c), sieve g →
    ((Δ[n] : SSet.{u}) ⟶ ((presheafKanFibrationFunctor (C := C)).obj a).left.obj (op d))
  fac_left : ∀ (d : C) (g : d ⟶ c) (hg : sieve g),
    (SSet.boundary n).ι ≫ lift d g hg =
      sq.left ≫ ((presheafKanFibrationFunctor (C := C)).obj a).left.map g.op
  fac_right : ∀ (d : C) (g : d ⟶ c) (hg : sieve g),
    lift d g hg ≫ ((presheafKanFibrationFunctor (C := C)).obj a).hom.app (op d) =
      sq.right ≫ ((presheafKanFibrationFunctor (C := C)).obj a).right.map g.op

private theorem CoveredLift.ext {J : GrothendieckTopology C} {c : C} {n : ℕ}
    {a : Arrow (Cᵒᵖ ⥤ SSet.{u})} {x y : CoveredLift J c n a}
    (hs : x.sieve = y.sieve) (hsq : x.sq = y.sq)
    (hl : ∀ (d : C) (g : d ⟶ c) (hx : x.sieve g) (hy : y.sieve g),
      x.lift d g hx = y.lift d g hy) : x = y := by
  cases x; cases y
  dsimp only at hs hsq hl
  subst hs; subst hsq
  congr
  funext d g h
  exact hl d g h h

/-- Functor sending an arrow `a` to `CoveredLift J c n a`. -/
private def coveredLiftsAt (c : C) (n : ℕ) : Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ Type u where
  obj a := CoveredLift J c n a
  map {a b} m := TypeCat.ofHom fun t ↦
    let pm := (presheafKanFibrationFunctor (C := C)).map m
    { sieve := t.sieve
      mem := t.mem
      sq := (boundarySquaresAt c n).map m t.sq
      lift := fun d g hg ↦ t.lift d g hg ≫ pm.left.app (op d)
      fac_left := fun d g hg ↦ by
        rw [← Category.assoc, t.fac_left d g hg, Category.assoc, pm.left.naturality g.op]; rfl
      fac_right := fun d g hg ↦ by
        have hw : (pm.left).app (op d) ≫ ((presheafKanFibrationFunctor (C := C)).obj b).hom.app (op d) =
            ((presheafKanFibrationFunctor (C := C)).obj a).hom.app (op d) ≫ (pm.right).app (op d) :=
          NatTrans.congr_app (Arrow.w pm) (op d)
        rw [Category.assoc, hw, ← Category.assoc, t.fac_right d g hg, Category.assoc,
          pm.right.naturality g.op]
        rfl }
  map_id a := by
    apply ConcreteCategory.hom_ext; intro t
    refine CoveredLift.ext rfl ?_ ?_
    · exact ConcreteCategory.congr_hom ((boundarySquaresAt c n).map_id a) t.sq
    · intro d g h _
      change t.lift d g h ≫ ((presheafKanFibrationFunctor (C := C)).map (𝟙 a)).left.app (op d) = _
      rw [(presheafKanFibrationFunctor (C := C)).map_id a]
      exact Category.comp_id _
  map_comp {a b d} m₁ m₂ := by
    apply ConcreteCategory.hom_ext; intro t
    refine CoveredLift.ext rfl ?_ ?_
    · exact ConcreteCategory.congr_hom ((boundarySquaresAt c n).map_comp m₁ m₂) t.sq
    · intro e g h _
      change t.lift e g h ≫ ((presheafKanFibrationFunctor (C := C)).map (m₁ ≫ m₂)).left.app (op e) = _
      rw [(presheafKanFibrationFunctor (C := C)).map_comp m₁ m₂]
      exact (Category.assoc (t.lift e g h) _ _).symm

/-- Projection forgetting the covering sieve and lifts. -/
private def coveredLiftsProj (c : C) (n : ℕ) :
    coveredLiftsAt J c n ⟶ boundarySquaresAt c n where
  app _ := TypeCat.ofHom fun t ↦ t.sq
  naturality _ _ _ := rfl

private theorem coveredLiftsProj_surjective_iff (a : Arrow (Cᵒᵖ ⥤ SSet.{u})) :
    (∀ i : C × ℕ, Function.Surjective ((coveredLiftsProj J i.1 i.2).app a)) ↔
      HasLocalSimplicialLifts J ((presheafKanFibrationFunctor (C := C)).obj a).hom := by
  constructor
  · intro h c n u v hsq
    obtain ⟨t, ht⟩ := h (c, n) (Arrow.homMk u v hsq.symm)
    have hsq_eq : t.sq = Arrow.homMk u v hsq.symm := ht
    refine J.superset_covering ?_ t.mem
    intro d g hg
    refine ⟨t.lift d g hg, ?_, ?_⟩
    · rw [t.fac_left d g hg, hsq_eq]; rfl
    · rw [t.fac_right d g hg, hsq_eq]; rfl
  · intro h ⟨c, n⟩ sq
    have hS := h c n sq.left sq.right (Arrow.w sq).symm
    refine ⟨{
      sieve := strictLiftSieve ((presheafKanFibrationFunctor (C := C)).obj a).hom sq.left sq.right
      mem := hS
      sq := sq
      lift := fun _ _ hg ↦ hg.choose
      fac_left := fun _ _ hg ↦ hg.choose_spec.1
      fac_right := fun _ _ hg ↦ hg.choose_spec.2 }, rfl⟩

private theorem boundarySquaresAt_isCardinalAccessible (c : C) (n : ℕ) :
    letI := fact_isRegular_localAccessibilityRank C
    (boundarySquaresAt (C := C) c n).IsCardinalAccessible (localAccessibilityRank C) := by
  let : Fact (localAccessibilityRank C).IsRegular := fact_isRegular_localAccessibilityRank C
  let : PreservesFilteredColimitsOfSize.{u, u} (coyoneda.obj (op (boundarySquare.{u} n))) :=
    (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := boundarySquare.{u} n)).1
      inferInstance
  let : PreservesFilteredColimitsOfSize.{u, u} (((evaluation Cᵒᵖ SSet.{u}).obj (op c)).mapArrow) := by
    refine ⟨fun K _ _ ↦ ⟨fun {D} ↦ ⟨fun {col} hcol ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩⟩
    · exact isColimitOfPreserves (Arrow.leftFunc ⋙ (evaluation Cᵒᵖ SSet.{u}).obj (op c)) hcol
    · exact isColimitOfPreserves (Arrow.rightFunc ⋙ (evaluation Cᵒᵖ SSet.{u}).obj (op c)) hcol
  let : PreservesFilteredColimitsOfSize.{u, u} (boundarySquaresAt (C := C) c n) := by
    dsimp only [boundarySquaresAt]; infer_instance
  refine ⟨fun K _ _ ↦ ?_⟩
  let : IsFiltered K := isFiltered_of_isCardinalFiltered K (localAccessibilityRank C)
  infer_instance

private theorem boundarySquaresAt_map_left {a b : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : a ⟶ b)
    (c : C) (n : ℕ) (sq : (boundarySquaresAt c n).obj a) :
    ((boundarySquaresAt c n).map m sq).left =
      sq.left ≫ ((presheafKanFibrationFunctor (C := C)).map m).left.app (op c) := rfl

private theorem boundarySquaresAt_map_right {a b : Arrow (Cᵒᵖ ⥤ SSet.{u})} (m : a ⟶ b)
    (c : C) (n : ℕ) (sq : (boundarySquaresAt c n).obj a) :
    ((boundarySquaresAt c n).map m sq).right =
      sq.right ≫ ((presheafKanFibrationFunctor (C := C)).map m).right.app (op c) := rfl

private theorem coveredLiftsAt_isCardinalAccessible (c : C) (n : ℕ) :
    letI := fact_isRegular_localAccessibilityRank C
    (coveredLiftsAt J c n).IsCardinalAccessible (localAccessibilityRank C) := by
  let ρ := localAccessibilityRank C
  let : Fact ρ.IsRegular := fact_isRegular_localAccessibilityRank C
  refine ⟨fun K _ _ ↦ ⟨fun {D} ↦ ⟨fun {col} hcol ↦ ⟨?_⟩⟩⟩⟩
  let : IsFiltered K := isFiltered_of_isCardinalFiltered K ρ
  let Φ := presheafKanFibrationFunctor (C := C)
  have hcolΦ : IsColimit (Φ.mapCocone col) := isColimitOfPreserves Φ hcol
  let evL (d : C) := (Arrow.leftFunc : Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ _) ⋙
    (evaluation Cᵒᵖ SSet.{u}).obj (op d)
  let evR (d : C) := (Arrow.rightFunc : Arrow (Cᵒᵖ ⥤ SSet.{u}) ⥤ _) ⋙
    (evaluation Cᵒᵖ SSet.{u}).obj (op d)
  have hcolL (d : C) : IsColimit ((evL d).mapCocone (Φ.mapCocone col)) :=
    isColimitOfPreserves (evL d) hcolΦ
  have hcolR (d : C) : IsColimit ((evR d).mapCocone (Φ.mapCocone col)) :=
    isColimitOfPreserves (evR d) hcolΦ
  have hcolSq : IsColimit ((boundarySquaresAt c n).mapCocone col) := by
    let : (boundarySquaresAt (C := C) c n).IsCardinalAccessible ρ :=
      boundarySquaresAt_isCardinalAccessible c n
    let : PreservesColimitsOfShape K (boundarySquaresAt (C := C) c n) :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible _ ρ K
    exact isColimitOfPreserves (boundarySquaresAt c n) hcol
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro t
    obtain ⟨k₀, sq₀, hsq₀⟩ := Types.jointly_surjective_of_isColimit hcolSq t.sq
    let X := Σ d : C, {g : d ⟶ c // t.sieve g}
    have hex (x : X) :
        ∃ (kx : K) (e₀ : k₀ ⟶ kx)
          (lx : (Δ[n] : SSet.{u}) ⟶ (Φ.obj (D.obj kx)).left.obj (op x.1)),
          lx ≫ (Φ.map (col.ι.app kx)).left.app (op x.1) = t.lift x.1 x.2.1 x.2.2 ∧
          (SSet.boundary n).ι ≫ lx =
            ((boundarySquaresAt c n).map (D.map e₀) sq₀).left ≫
              (Φ.obj (D.obj kx)).left.map x.2.1.op ∧
          lx ≫ (Φ.obj (D.obj kx)).hom.app (op x.1) =
            ((boundarySquaresAt c n).map (D.map e₀) sq₀).right ≫
              (Φ.obj (D.obj kx)).right.map x.2.1.op := by
      obtain ⟨k₁, l₁, hl₁⟩ :=
        IsFinitelyPresentable.exists_hom_of_isColimit (hcolL x.1) (t.lift x.1 x.2.1 x.2.2)
      let k₂ := IsFiltered.max k₀ k₁
      let e₀₂ : k₀ ⟶ k₂ := IsFiltered.leftToMax k₀ k₁
      let e₁₂ : k₁ ⟶ k₂ := IsFiltered.rightToMax k₀ k₁
      let l₂ := l₁ ≫ (Φ.map (D.map e₁₂)).left.app (op x.1)
      have hl₂ : l₂ ≫ (Φ.map (col.ι.app k₂)).left.app (op x.1) = t.lift x.1 x.2.1 x.2.2 := by
        dsimp only [l₂]
        rw [Category.assoc]
        exact (congrArg (l₁ ≫ ·) (((evL x.1).mapCocone (Φ.mapCocone col)).w e₁₂)).trans hl₁
      let sq₂ := (boundarySquaresAt c n).map (D.map e₀₂) sq₀
      have hsq₂ : (boundarySquaresAt c n).map (col.ι.app k₂) sq₂ = t.sq := by
        dsimp only [sq₂]
        rw [← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, col.w e₀₂]
        exact hsq₀
      have hup_eq : ((SSet.boundary n).ι ≫ l₂) ≫ (Φ.map (col.ι.app k₂)).left.app (op x.1) =
          (sq₂.left ≫ (Φ.obj (D.obj k₂)).left.map x.2.1.op) ≫
            (Φ.map (col.ι.app k₂)).left.app (op x.1) := by
        rw [Category.assoc, hl₂, t.fac_left x.1 x.2.1 x.2.2, Category.assoc,
          (Φ.map (col.ι.app k₂)).left.naturality x.2.1.op, ← Category.assoc]
        exact congrArg (· ≫ _) (congrArg Arrow.Hom.left hsq₂).symm
      obtain ⟨k₃, α₁, β₁, hαβ₁⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (hcolL x.1)
        ((SSet.boundary n).ι ≫ l₂) (sq₂.left ≫ (Φ.obj (D.obj k₂)).left.map x.2.1.op) hup_eq
      let k₃' := IsFiltered.coeq α₁ β₁
      let γ₁ : k₃ ⟶ k₃' := IsFiltered.coeqHom α₁ β₁
      have hγ₁ : α₁ ≫ γ₁ = β₁ ≫ γ₁ := IsFiltered.coeq_condition α₁ β₁
      let e₂₃ : k₂ ⟶ k₃' := α₁ ≫ γ₁
      let l₃ := l₂ ≫ (Φ.map (D.map e₂₃)).left.app (op x.1)
      let sq₃ := (boundarySquaresAt c n).map (D.map e₂₃) sq₂
      have hl₃ : l₃ ≫ (Φ.map (col.ι.app k₃')).left.app (op x.1) = t.lift x.1 x.2.1 x.2.2 := by
        dsimp only [l₃]
        rw [Category.assoc]
        exact (congrArg (l₂ ≫ ·) (((evL x.1).mapCocone (Φ.mapCocone col)).w e₂₃)).trans hl₂
      have hsq₃ : (boundarySquaresAt c n).map (col.ι.app k₃') sq₃ = t.sq := by
        dsimp only [sq₃]
        rw [← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, col.w e₂₃]
        exact hsq₂
      have hup₃ : (SSet.boundary n).ι ≫ l₃ = sq₃.left ≫ (Φ.obj (D.obj k₃')).left.map x.2.1.op := by
        let F := (D ⋙ Φ) ⋙ evL x.1
        have hstep : (SSet.boundary n).ι ≫ l₃ =
            (sq₂.left ≫ (Φ.obj (D.obj k₂)).left.map x.2.1.op) ≫ F.map e₂₃ :=
          calc (SSet.boundary n).ι ≫ l₃
              = ((SSet.boundary n).ι ≫ l₂) ≫ F.map (α₁ ≫ γ₁) := (Category.assoc _ _ _).symm
            _ = (((SSet.boundary n).ι ≫ l₂) ≫ F.map α₁) ≫ F.map γ₁ := by
                  rw [F.map_comp, ← Category.assoc]
            _ = ((sq₂.left ≫ (Φ.obj (D.obj k₂)).left.map x.2.1.op) ≫ F.map β₁) ≫ F.map γ₁ :=
                  congrArg (· ≫ F.map γ₁) hαβ₁
            _ = (sq₂.left ≫ (Φ.obj (D.obj k₂)).left.map x.2.1.op) ≫ F.map (β₁ ≫ γ₁) := by
                  rw [Category.assoc, ← F.map_comp]
            _ = (sq₂.left ≫ (Φ.obj (D.obj k₂)).left.map x.2.1.op) ≫ F.map e₂₃ := by
                  rw [← hγ₁]
        refine hstep.trans ?_
        change (sq₂.left ≫ (Φ.obj (D.obj k₂)).left.map x.2.1.op) ≫
            ((Φ.map (D.map e₂₃)).left).app (op x.1) = _
        rw [Category.assoc, (Φ.map (D.map e₂₃)).left.naturality x.2.1.op, ← Category.assoc]
        exact congrArg (· ≫ _) (boundarySquaresAt_map_left (D.map e₂₃) c n sq₂).symm
      have hlo_eq : (l₃ ≫ (Φ.obj (D.obj k₃')).hom.app (op x.1)) ≫
            (Φ.map (col.ι.app k₃')).right.app (op x.1) =
          (sq₃.right ≫ (Φ.obj (D.obj k₃')).right.map x.2.1.op) ≫
            (Φ.map (col.ι.app k₃')).right.app (op x.1) := by
        have hw : ((Φ.map (col.ι.app k₃')).left).app (op x.1) ≫ (Φ.obj col.pt).hom.app (op x.1) =
            (Φ.obj (D.obj k₃')).hom.app (op x.1) ≫ ((Φ.map (col.ι.app k₃')).right).app (op x.1) :=
          NatTrans.congr_app (Arrow.w (Φ.map (col.ι.app k₃'))) (op x.1)
        rw [Category.assoc, ← hw, ← Category.assoc, hl₃, t.fac_right x.1 x.2.1 x.2.2,
          Category.assoc, (Φ.map (col.ι.app k₃')).right.naturality x.2.1.op, ← Category.assoc]
        exact congrArg (· ≫ _) (congrArg Arrow.Hom.right hsq₃).symm
      obtain ⟨k₄, α₂, β₂, hαβ₂⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (hcolR x.1)
        (l₃ ≫ (Φ.obj (D.obj k₃')).hom.app (op x.1))
        (sq₃.right ≫ (Φ.obj (D.obj k₃')).right.map x.2.1.op) hlo_eq
      let k₄' := IsFiltered.coeq α₂ β₂
      let γ₂ : k₄ ⟶ k₄' := IsFiltered.coeqHom α₂ β₂
      have hγ₂ : α₂ ≫ γ₂ = β₂ ≫ γ₂ := IsFiltered.coeq_condition α₂ β₂
      let e₃₄ : k₃' ⟶ k₄' := α₂ ≫ γ₂
      refine ⟨k₄', e₀₂ ≫ e₂₃ ≫ e₃₄, l₃ ≫ (Φ.map (D.map e₃₄)).left.app (op x.1), ?_, ?_, ?_⟩
      · rw [Category.assoc]
        exact (congrArg (l₃ ≫ ·) (((evL x.1).mapCocone (Φ.mapCocone col)).w e₃₄)).trans hl₃
      · rw [← Category.assoc, hup₃, Category.assoc,
          (Φ.map (D.map e₃₄)).left.naturality x.2.1.op, ← Category.assoc]
        congr 1
        have hm : (boundarySquaresAt c n).map (D.map e₃₄) sq₃ =
            (boundarySquaresAt c n).map (D.map (e₀₂ ≫ e₂₃ ≫ e₃₄)) sq₀ := by
          dsimp only [sq₃, sq₂]
          rw [← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, ← D.map_comp,
            ← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, ← D.map_comp,
            Category.assoc]
        rw [← boundarySquaresAt_map_left, hm]
      · have hw : ((Φ.map (D.map e₃₄)).left).app (op x.1) ≫ (Φ.obj (D.obj k₄')).hom.app (op x.1) =
            (Φ.obj (D.obj k₃')).hom.app (op x.1) ≫ ((Φ.map (D.map e₃₄)).right).app (op x.1) :=
          NatTrans.congr_app (Arrow.w (Φ.map (D.map e₃₄))) (op x.1)
        rw [Category.assoc, hw, ← Category.assoc]
        let F := (D ⋙ Φ) ⋙ evR x.1
        have hstep : (l₃ ≫ (Φ.obj (D.obj k₃')).hom.app (op x.1)) ≫ F.map e₃₄ =
            (sq₃.right ≫ (Φ.obj (D.obj k₃')).right.map x.2.1.op) ≫ F.map e₃₄ :=
          calc (l₃ ≫ (Φ.obj (D.obj k₃')).hom.app (op x.1)) ≫ F.map (α₂ ≫ γ₂)
              = ((l₃ ≫ (Φ.obj (D.obj k₃')).hom.app (op x.1)) ≫ F.map α₂) ≫ F.map γ₂ := by
                  rw [F.map_comp, ← Category.assoc]
            _ = ((sq₃.right ≫ (Φ.obj (D.obj k₃')).right.map x.2.1.op) ≫ F.map β₂) ≫ F.map γ₂ :=
                  congrArg (· ≫ F.map γ₂) hαβ₂
            _ = (sq₃.right ≫ (Φ.obj (D.obj k₃')).right.map x.2.1.op) ≫ F.map (β₂ ≫ γ₂) := by
                  rw [Category.assoc, ← F.map_comp]
            _ = (sq₃.right ≫ (Φ.obj (D.obj k₃')).right.map x.2.1.op) ≫ F.map e₃₄ := by
                  rw [← hγ₂]
        refine hstep.trans ?_
        change (sq₃.right ≫ (Φ.obj (D.obj k₃')).right.map x.2.1.op) ≫
            ((Φ.map (D.map e₃₄)).right).app (op x.1) = _
        rw [Category.assoc, (Φ.map (D.map e₃₄)).right.naturality x.2.1.op, ← Category.assoc]
        congr 1
        have hm : (boundarySquaresAt c n).map (D.map e₃₄) sq₃ =
            (boundarySquaresAt c n).map (D.map (e₀₂ ≫ e₂₃ ≫ e₃₄)) sq₀ := by
          dsimp only [sq₃, sq₂]
          rw [← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, ← D.map_comp,
            ← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, ← D.map_comp,
            Category.assoc]
        rw [← boundarySquaresAt_map_right, hm]
    choose kx e₀ lx hlx hupx hlox using hex
    have hX : HasCardinalLT X ρ := hasCardinalLT_sieve_localAccessibilityRank t.sieve
    have hOpt : HasCardinalLT (Option X) ρ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt] at hX ⊢
      rw [Cardinal.mk_option]
      exact Cardinal.add_lt_of_lt (Fact.out : ρ.IsRegular).aleph0_le hX
        (Cardinal.one_lt_aleph0.trans_le (Fact.out : ρ.IsRegular).aleph0_le)
    let kTop := IsCardinalFiltered.max (Option.elim' k₀ kx) hOpt
    let toTop₀ : k₀ ⟶ kTop := IsCardinalFiltered.toMax (Option.elim' k₀ kx) hOpt none
    let toTopx (x : X) : kx x ⟶ kTop := IsCardinalFiltered.toMax (Option.elim' k₀ kx) hOpt (some x)
    let fPair : Option X → (k₀ ⟶ kTop) := Option.elim' toTop₀ (fun x ↦ e₀ x ≫ toTopx x)
    let k := IsCardinalFiltered.coeq fPair hOpt
    let γ : kTop ⟶ k := IsCardinalFiltered.coeqHom fPair hOpt
    have hγ_eq (x : X) : (e₀ x ≫ toTopx x) ≫ γ = toTop₀ ≫ γ :=
      (IsCardinalFiltered.coeq_condition fPair hOpt (some x)).trans
        (IsCardinalFiltered.coeq_condition fPair hOpt none).symm
    let sqk := (boundarySquaresAt c n).map (D.map (toTop₀ ≫ γ)) sq₀
    let lk (x : X) : (Δ[n] : SSet.{u}) ⟶ (Φ.obj (D.obj k)).left.obj (op x.1) :=
      lx x ≫ (Φ.map (D.map (toTopx x ≫ γ))).left.app (op x.1)
    refine ⟨k, {
      sieve := t.sieve
      mem := t.mem
      sq := sqk
      lift := fun d g hg ↦ lk ⟨d, ⟨g, hg⟩⟩
      fac_left := fun d g hg ↦ by
        let x : X := ⟨d, ⟨g, hg⟩⟩
        change (SSet.boundary n).ι ≫ lk x = _
        dsimp only [lk, sqk]
        rw [← Category.assoc, hupx x, Category.assoc,
          (Φ.map (D.map (toTopx x ≫ γ))).left.naturality x.2.1.op, ← Category.assoc]
        congr 1
        have hm : (boundarySquaresAt c n).map (D.map (toTopx x ≫ γ))
            ((boundarySquaresAt c n).map (D.map (e₀ x)) sq₀) =
            (boundarySquaresAt c n).map (D.map (toTop₀ ≫ γ)) sq₀ := by
          rw [← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, ← D.map_comp,
            ← Category.assoc, hγ_eq x]
        exact congrArg Arrow.Hom.left hm
      fac_right := fun d g hg ↦ by
        let x : X := ⟨d, ⟨g, hg⟩⟩
        change lk x ≫ _ = _
        dsimp only [lk, sqk]
        have hw : ((Φ.map (D.map (toTopx x ≫ γ))).left).app (op x.1) ≫ (Φ.obj (D.obj k)).hom.app (op x.1) =
            (Φ.obj (D.obj (kx x))).hom.app (op x.1) ≫ ((Φ.map (D.map (toTopx x ≫ γ))).right).app (op x.1) :=
          NatTrans.congr_app (Arrow.w (Φ.map (D.map (toTopx x ≫ γ)))) (op x.1)
        rw [Category.assoc, hw, ← Category.assoc, hlox x, Category.assoc,
          (Φ.map (D.map (toTopx x ≫ γ))).right.naturality x.2.1.op, ← Category.assoc]
        congr 1
        have hm : (boundarySquaresAt c n).map (D.map (toTopx x ≫ γ))
            ((boundarySquaresAt c n).map (D.map (e₀ x)) sq₀) =
            (boundarySquaresAt c n).map (D.map (toTop₀ ≫ γ)) sq₀ := by
          rw [← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, ← D.map_comp,
            ← Category.assoc, hγ_eq x]
        exact congrArg Arrow.Hom.right hm }, ?_⟩
    refine CoveredLift.ext rfl ?_ ?_
    · change t.sq = (boundarySquaresAt c n).map (col.ι.app k) sqk
      dsimp only [sqk]
      rw [← ConcreteCategory.comp_apply, ← (boundarySquaresAt c n).map_comp, col.w (toTop₀ ≫ γ)]
      exact hsq₀.symm
    · intro d g hg _
      let x : X := ⟨d, ⟨g, hg⟩⟩
      change t.lift d g hg = lk x ≫ (Φ.map (col.ι.app k)).left.app (op d)
      dsimp only [lk]
      rw [Category.assoc]
      exact ((congrArg (lx x ≫ ·)
        (((evL d).mapCocone (Φ.mapCocone col)).w (toTopx x ≫ γ))).trans (hlx x)).symm
  · intro k₀ t₁ t₂ ht
    have hS : t₁.sieve = t₂.sieve := congrArg (fun z : CoveredLift J c n col.pt ↦ z.sieve) ht
    have hsq_eq : (boundarySquaresAt c n).map (col.ι.app k₀) t₁.sq =
        (boundarySquaresAt c n).map (col.ι.app k₀) t₂.sq :=
      congrArg (fun z : CoveredLift J c n col.pt ↦ z.sq) ht
    obtain ⟨kSq, fSq, hfSq⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcolSq t₁.sq t₂.sq).1 hsq_eq
    have hl_col (d : C) (g : d ⟶ c) (h₁ : t₁.sieve g) (h₂ : t₂.sieve g) :
        t₁.lift d g h₁ ≫ (Φ.map (col.ι.app k₀)).left.app (op d) =
          t₂.lift d g h₂ ≫ (Φ.map (col.ι.app k₀)).left.app (op d) := by
      have hfn : ∀ (x y : CoveredLift J c n col.pt), x = y →
          ∀ (hx : x.sieve g) (hy : y.sieve g), x.lift d g hx = y.lift d g hy := by
        rintro x _ rfl hx _
        rfl
      exact hfn _ _ ht h₁ h₂
    let X := Σ d : C, {g : d ⟶ c // t₁.sieve g}
    have hex_eq (x : X) :
        ∃ (kx : K) (fx : k₀ ⟶ kx),
          t₁.lift x.1 x.2.1 x.2.2 ≫ (Φ.map (D.map fx)).left.app (op x.1) =
            t₂.lift x.1 x.2.1 (hS ▸ x.2.2) ≫ (Φ.map (D.map fx)).left.app (op x.1) := by
      obtain ⟨k₁, α, β, hαβ⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (hcolL x.1)
        (t₁.lift x.1 x.2.1 x.2.2) (t₂.lift x.1 x.2.1 (hS ▸ x.2.2))
        (hl_col x.1 x.2.1 x.2.2 (hS ▸ x.2.2))
      let k₂ := IsFiltered.coeq α β
      let γ := IsFiltered.coeqHom α β
      let F := (D ⋙ Φ) ⋙ evL x.1
      refine ⟨k₂, α ≫ γ, ?_⟩
      exact calc t₁.lift x.1 x.2.1 x.2.2 ≫ F.map (α ≫ γ)
          = (t₁.lift x.1 x.2.1 x.2.2 ≫ F.map α) ≫ F.map γ := by rw [F.map_comp, ← Category.assoc]
        _ = (t₂.lift x.1 x.2.1 (hS ▸ x.2.2) ≫ F.map β) ≫ F.map γ := congrArg (· ≫ F.map γ) hαβ
        _ = t₂.lift x.1 x.2.1 (hS ▸ x.2.2) ≫ F.map (β ≫ γ) := by rw [Category.assoc, ← F.map_comp]
        _ = t₂.lift x.1 x.2.1 (hS ▸ x.2.2) ≫ F.map (α ≫ γ) := by rw [IsFiltered.coeq_condition α β]
    choose kx fx hfx using hex_eq
    have hX : HasCardinalLT X ρ := hasCardinalLT_sieve_localAccessibilityRank t₁.sieve
    have hOpt : HasCardinalLT (Option X) ρ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt] at hX ⊢
      rw [Cardinal.mk_option]
      exact Cardinal.add_lt_of_lt (Fact.out : ρ.IsRegular).aleph0_le hX
        (Cardinal.one_lt_aleph0.trans_le (Fact.out : ρ.IsRegular).aleph0_le)
    let kTop := IsCardinalFiltered.max (Option.elim' kSq kx) hOpt
    let toSq : kSq ⟶ kTop := IsCardinalFiltered.toMax (Option.elim' kSq kx) hOpt none
    let toX (x : X) : kx x ⟶ kTop := IsCardinalFiltered.toMax (Option.elim' kSq kx) hOpt (some x)
    let fPair : Option X → (k₀ ⟶ kTop) := Option.elim' (fSq ≫ toSq) (fun x ↦ fx x ≫ toX x)
    let k := IsCardinalFiltered.coeq fPair hOpt
    let γ : kTop ⟶ k := IsCardinalFiltered.coeqHom fPair hOpt
    let f : k₀ ⟶ k := (fSq ≫ toSq) ≫ γ
    have hf_eq (x : X) : (fx x ≫ toX x) ≫ γ = f :=
      (IsCardinalFiltered.coeq_condition fPair hOpt (some x)).trans
        (IsCardinalFiltered.coeq_condition fPair hOpt none).symm
    refine ⟨k, f, ?_⟩
    refine CoveredLift.ext hS ?_ ?_
    · change (boundarySquaresAt c n).map (D.map f) t₁.sq =
        (boundarySquaresAt c n).map (D.map f) t₂.sq
      dsimp only [f]
      rw [Category.assoc, D.map_comp, (boundarySquaresAt c n).map_comp,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact congrArg ((boundarySquaresAt c n).map (D.map (toSq ≫ γ))) hfSq
    · intro d g h₁ h₂
      let x : X := ⟨d, ⟨g, h₁⟩⟩
      change t₁.lift d g h₁ ≫ ((D ⋙ Φ) ⋙ evL d).map f =
        t₂.lift d g h₂ ≫ ((D ⋙ Φ) ⋙ evL d).map f
      rw [← hf_eq x, Category.assoc, ((D ⋙ Φ) ⋙ evL d).map_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ ((D ⋙ Φ) ⋙ evL d).map (toX x ≫ γ)) (hfx x)

/-- The class of local equivalences is an accessible full subcategory of
`Arrow (Cᵒᵖ ⥤ SSet.{u})`. -/
theorem isAccessibleSubcategory_localEquivalences :
    IsAccessibleSubcategory.{u} (fun a : Arrow (Cᵒᵖ ⥤ SSet.{u}) ↦ localEquivalences J a.hom) := by
  let ρ := localAccessibilityRank C
  let : Fact ρ.IsRegular := fact_isRegular_localAccessibilityRank C
  let : IsCardinalAccessibleCategory (Arrow (Cᵒᵖ ⥤ SSet.{u})) ρ :=
    (aleph0_sharplyLT_localAccessibilityRank C).isCardinalAccessibleCategory _
  let I := C × ULift.{u} ℕ
  let F (i : I) := coveredLiftsAt J i.1 i.2.down
  let G (i : I) := boundarySquaresAt (C := C) i.1 i.2.down
  let α (i : I) : F i ⟶ G i := coveredLiftsProj J i.1 i.2.down
  let (i : I) : (F i).IsCardinalAccessible ρ := coveredLiftsAt_isCardinalAccessible J i.1 i.2.down
  let (i : I) : (G i).IsCardinalAccessible ρ := boundarySquaresAt_isCardinalAccessible i.1 i.2.down
  have heq : (fun a : Arrow (Cᵒᵖ ⥤ SSet.{u}) ↦ localEquivalences J a.hom) =
      (fun a : Arrow (Cᵒᵖ ⥤ SSet.{u}) ↦ ∀ i : I, Function.Surjective ((α i).app a)) := by
    funext a
    apply propext
    rw [localEquivalences, isLocalEquivalence_iff_hasLocalSimplicialLifts_replacement J a,
      ← coveredLiftsProj_surjective_iff J a]
    exact ⟨fun h i ↦ h (i.1, i.2.down), fun h ⟨c, n⟩ ↦ h (c, ULift.up n)⟩
  rw [heq]
  exact isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity (ρ := ρ) F G α

/-- **Perfection of local equivalences**: the class `(W)` of local equivalences of HTT Proposition
6.5.2.1 is a perfect class of morphisms in `Cᵒᵖ ⥤ SSet.{u}` (HTT Definition A.2.6.12). -/
theorem isPerfectMorphismClass_localEquivalences :
    IsPerfectMorphismClass.{u} (localEquivalences J) :=
  IsPerfectMorphismClass.of_accessible
    (isomorphisms_le_localEquivalences J)
    (localEquivalences_hasTwoOutOfThreeProperty J)
    (localEquivalences_isStableUnderFilteredColimits J)
    (isAccessibleSubcategory_localEquivalences J)

end Accessibility

end

end HigherToposTheory.LocalModelStructure
