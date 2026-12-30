module

public import HigherToposTheory.Chapter6.RealizationConnectivity
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Monomorphism reduction for the realization connectivity lemma

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697).
A projective factorization of the original transformation gives a rowwise
monomorphism followed by a rowwise trivial Kan fibration. The latter remains
a geometric weak equivalence on the original weighted realization.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

noncomputable section

local instance realizationReductionKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory
local instance realizationReductionKanModelStudyDiagrams : ModelCategory SmallDiagram.{u} := projectiveKanQuillenModelCategory _

local instance realizationReductionKanModelTwoOutOfThree : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- The weighted realization uses the actual composite transformation. -/
theorem realizationMap_comp {F G H : Diagram.{u}} (q : F ⟶ G) (r : G ⟶ H) :
    realizationMap (q ≫ r) = realizationMap q ≫ realizationMap r := by
  apply (cancel_mono (realizationIso H).hom).1
  rw [realizationIso_natural, Category.assoc, realizationIso_natural,
    ← Category.assoc, realizationIso_natural, Functor.map_comp, Category.assoc]

private theorem realizationMap_weak_of_smallDiagonal {F G : Diagram.{u}} (q : F ⟶ G)
    (hd' : simplicialGeometricWeakEquivalences (smallDiagonal.map (reindex.functor.map q))) :
    simplicialGeometricWeakEquivalences (realizationMap q) := by
  let e := reindex.{u}
  let s := e.unitIso.hom.app F
  let t := e.unitIso.hom.app G
  have hn : diagonal.map q ≫ diagonal.map t = diagonal.map s ≫
      smallDiagonal.map (e.functor.map q) := by
    have h : q ≫ t = s ≫ e.inverse.map (e.functor.map q) := e.unitIso.hom.naturality q
    calc
      _ = diagonal.map (q ≫ t) := (diagonal.map_comp q t).symm
      _ = diagonal.map (s ≫ e.inverse.map (e.functor.map q)) := congrArg diagonal.map h
      _ = _ := diagonal.map_comp _ _
  have hd : simplicialGeometricWeakEquivalences (diagonal.map q) := by
    refine simplicialGeometricWeakEquivalences.of_postcomp _ (diagonal.map t)
      (simplicialGeometricWeakEquivalences.of_isIso _) ?_
    rw [hn]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) hd'
  refine simplicialGeometricWeakEquivalences.of_postcomp _ (realizationIso G).hom
    (simplicialGeometricWeakEquivalences.of_isIso _) ?_
  rw [realizationIso_natural]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) hd

/-- A rowwise trivial Kan fibration induces a geometric weak equivalence of
the actual weighted realizations. -/
theorem realizationMap_weak_of_trivialKanFibrations {F G : Diagram.{u}} (q : F ⟶ G)
    (hq : ∀ d, trivialKanFibrations (q.app d)) :
    simplicialGeometricWeakEquivalences (realizationMap q) := by
  apply realizationMap_weak_of_smallDiagonal q
  apply smallDiagonal_weak_of_trivialFibration
  apply (projective_trivialFibration_iff _).2
  intro d
  rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
  exact hq (AsSmall.down.obj d)

/-- A rowwise weak equivalence induces a weak equivalence of the original
weighted realizations. Projective factorization reduces this to the actual
trivial fibration result and the mounted left Quillen comparison. -/
theorem realizationMap_weak_of_pointwise {F G : Diagram.{u}} (q : F ⟶ G)
    (hq : ∀ d, simplicialGeometricWeakEquivalences (q.app d)) :
    simplicialGeometricWeakEquivalences (realizationMap q) := by
  apply realizationMap_weak_of_smallDiagonal q
  let r := reindex.functor.map q
  let f := factorizationData (cofibrations SmallDiagram.{u}) (trivialFibrations SmallDiagram.{u}) r
  have hr : WeakEquivalence r := by
    apply (weakEquivalence_iff _).2
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact fun d ↦ hq (AsSmall.down.obj d)
  have hw : WeakEquivalence f.i := by
    let : WeakEquivalence f.p := ((mem_trivialFibrations_iff _).1 f.hp).2
    exact weakEquivalence_of_postcomp_of_fac f.fac
  have hi : trivialCofibrations SmallDiagram.{u} f.i :=
    (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 f.hi, hw⟩
  have hi' : simplicialGeometricWeakEquivalences (smallDiagonal.map f.i) :=
    (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1
      (smallDiagonal_quillen.map_trivialCofibration f.i hi)).2
  change simplicialGeometricWeakEquivalences (smallDiagonal.map r)
  rw [← f.fac, Functor.map_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi'
    (smallDiagonal_weak_of_trivialFibration f.p f.hp)

/-- The arbitrary original transformation factors through a rowwise
monomorphism with the same low-degree weak equivalence hypothesis. The
second factor is a geometric weak equivalence on weighted realizations. -/
theorem exists_mono_factorization {F G : Diagram.{u}} (q : F ⟶ G) (n : ℕ)
    (hq : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌))) :
    ∃ (T : Diagram.{u}) (i : F ⟶ T) (p : T ⟶ G),
      i ≫ p = q ∧ (∀ d, Mono (i.app d)) ∧
      (∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (i.app (op ⦋d⦌))) ∧
      (∀ d, trivialKanFibrations (p.app d)) ∧
      simplicialGeometricWeakEquivalences (realizationMap p) := by
  let e := reindex.{u}
  let f := factorizationData (cofibrations SmallDiagram.{u}) (trivialFibrations SmallDiagram.{u}) (e.functor.map q)
  let i := e.unitIso.hom.app F ≫ e.inverse.map f.i
  let p := e.inverse.map f.p ≫ e.unitIso.inv.app G
  have hfac : i ≫ p = q := by
    change (e.unitIso.hom.app F ≫ e.inverse.map f.i) ≫
      e.inverse.map f.p ≫ e.unitIso.inv.app G = q
    have h : q ≫ e.unitIso.hom.app G = e.unitIso.hom.app F ≫ e.inverse.map (e.functor.map q) :=
      e.unitIso.hom.naturality q
    rw [Category.assoc, ← Functor.map_comp_assoc, f.fac, ← Category.assoc, ← h,
      Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id q
  have hi : projectiveCofibrations SmallIndex.{u} SSet.{u} f.i :=
    (congrArg (fun P : MorphismProperty SmallDiagram.{u} ↦ P f.i)
      (projectiveKanQuillenModelCategory_cofibrations SmallIndex.{u})).mp f.hi
  have hi' := projectiveCofibrations_le_injectiveCofibrations f.i hi
  have hmono (d : SimplexCategoryᵒᵖ) : Mono (i.app d) := by
    change Mono ((e.unitIso.hom.app F).app d ≫ f.i.app (AsSmall.up.obj d))
    let : Cofibration (f.i.app (AsSmall.up.obj d)) :=
      (injectiveCofibrations_iff _).1 hi' (AsSmall.up.obj d)
    have hm : Mono (f.i.app (AsSmall.up.obj d)) :=
      (modelCategoryQuillen.cofibration_iff _).1 inferInstance
    let k := ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj d).mapIso (e.unitIso.app F)
    have hk : Mono k.hom := inferInstance
    exact @mono_comp SSet.{u} _ _ _ _ k.hom hk _ hm
  have hp (d : SimplexCategoryᵒᵖ) : trivialKanFibrations (p.app d) := by
    have hr := (projective_trivialFibration_iff f.p).1 f.hp (AsSmall.up.obj d)
    rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms] at hr
    change trivialKanFibrations (f.p.app (AsSmall.up.obj d) ≫ (e.unitIso.inv.app G).app d)
    let hi : IsIso ((e.unitIso.inv.app G).app d) :=
      (((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj d).mapIso (e.unitIso.app G).symm).isIso_hom
    exact trivialKanFibrations.comp_mem _ _ hr
      (MorphismProperty.isomorphisms_le_of_containsIdentities trivialKanFibrations _ hi)
  refine ⟨_, i, p, hfac, hmono, ?_, hp, realizationMap_weak_of_trivialKanFibrations p hp⟩
  intro d hd
  apply simplicialGeometricWeakEquivalences.of_postcomp _ (p.app (op ⦋d⦌))
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations (hp _))
  rw [← NatTrans.comp_app, hfac]
  exact hq d hd

end

end HigherToposTheory.RealizationConnectivity
