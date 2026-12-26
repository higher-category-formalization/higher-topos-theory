module

public import HigherToposTheory.Chapter1.SingularCompactOpenComparison
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import HigherToposTheory.Chapter1.WeakContractibility

import all HigherToposTheory.Chapter1.SingularCompactOpenComparison
import all HigherToposTheory.Chapter1.CGGeometricRealization
import all HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Pointed compact-open mapping spaces and simplicial evaluation fibers

The based mapping space between topological spaces is the subspace of
the compact-open mapping space defined by one evaluation equation. For a
realized simplicial source, the singular complex of this subspace is the
strict fiber of the internal mapping space over the specified target vertex.
This compares the mapping spaces used in Miller's Theorem A and Lemma 9.1
for the finite classifying spaces in HTT Warning 7.2.2.31.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory hiding lift
open scoped Simplicial

namespace HigherToposTheory.PointedCompactOpen

universe u

set_option backward.isDefEq.respectTransparency false

local instance : simplicialGeometricWeakEquivalences.{u}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

variable {X Y : TopCat.{u}}

/-- Evaluation at a specified point with the ordinary compact-open topology. -/
def evaluate (x : X) : TopCat.of C(X, Y) ⟶ Y :=
  TopCat.ofHom ⟨fun f => f x, continuous_eval_const x⟩

/-- Based continuous maps, with the subspace topology from the compact-open space. -/
def basedMaps (x : X) (y : Y) : TopCat.{u} := TopCat.of {f : C(X, Y) // f x = y}

/-- Forget the condition on the basepoint. -/
def inclusion (x : X) (y : Y) : basedMaps x y ⟶ TopCat.of C(X, Y) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The literal based mapping space is the pullback along the point of the target. -/
theorem basedMaps_isPullback (x : X) (y : Y) :
    IsPullback (inclusion x y) (TopCat.const (Y := TopCat.of PUnit.{u + 1}) PUnit.unit)
      (evaluate x) (TopCat.const y) := by
  have hw : inclusion x y ≫ evaluate x =
      TopCat.const (Y := TopCat.of PUnit.{u + 1}) PUnit.unit ≫ TopCat.const y := by
    apply TopCat.ext
    intro f
    exact f.property
  let l (s : PullbackCone (evaluate x) (TopCat.const (X := TopCat.of PUnit.{u+1}) y)) :
      s.pt ⟶ basedMaps x y :=
    TopCat.ofHom ⟨fun z => ⟨s.fst z, ConcreteCategory.congr_hom s.condition z⟩,
      s.fst.hom.continuous.subtype_mk _⟩
  apply IsPullback.of_isLimit' ⟨hw⟩
  refine PullbackCone.IsLimit.mk _ l (fun _ => ?_) (fun _ => ?_) (fun _ m hm _ => ?_)
  · rfl
  · apply TopCat.ext
    intro z
    exact Subsingleton.elim _ _
  · apply TopCat.ext
    intro z
    exact Subtype.ext (ConcreteCategory.congr_hom hm z)

/-- The restriction of precomposition to based compact-open mapping spaces. -/
def basedPrecomp {Z : TopCat.{u}} (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) (z : Z) :
    basedMaps y z ⟶ basedMaps x z := by
  let g : C(Y, Z) → C(X, Z) := fun k => k.comp f.hom
  have hg (k : basedMaps y z) : g k.val x = z :=
    (congrArg k.val h).trans k.property
  have hc : Continuous (fun k : basedMaps y z => g k.val) :=
    (ContinuousMap.compRightContinuousMap Z f.hom).continuous.comp continuous_subtype_val
  exact TopCat.ofHom ⟨fun k => ⟨g k.val, hg k⟩, hc.subtype_mk hg⟩

/-- Precomposition by an isomorphism of sources preserving the chosen
points identifies the two actual based mapping subspaces. -/
def basedMapsSourceIso (e : X ≅ Y) (x : X) {Z : TopCat.{u}} (z : Z) :
    basedMaps (e.hom x) z ≅ basedMaps x z where
  hom := basedPrecomp e.hom x _ rfl z
  inv := basedPrecomp e.inv _ x (ConcreteCategory.congr_hom e.hom_inv_id x) z
  hom_inv_id := by
    apply TopCat.ext
    intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    exact congrArg f.val (ConcreteCategory.congr_hom e.inv_hom_id y)
  inv_hom_id := by
    apply TopCat.ext
    intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    exact congrArg f.val (ConcreteCategory.congr_hom e.hom_inv_id y)

variable (B : SSet.{u}) (K : CompactlyGeneratedWeakHausdorff.{u})

/-- The compact-open comparison after restricting along the actual singular unit. -/
def realizedMapping : TopCat.toSSet.obj (TopCat.of C(toTop.obj B, cgForgetToTop.obj K)) ⟶
    (ihom B).obj (TopCat.toSSet.obj (cgForgetToTop.obj K)) :=
  singularCompactOpenComparison (cgGeometricRealization.obj B) K ≫
    (pre (sSetTopAdj.unit.app B)).app _

/-- On a realization this comparison is the adjoint exponential isomorphism. -/
theorem realizedMapping_isIso : IsIso (realizedMapping B K) := by
  let X := cgGeometricRealization.obj B
  let e := cgSingularIso.app X
  let j := cgSingularIso.app K
  let : IsIso (enrichedExpComparison cgSingular X K ≫
      (pre (cgGeometricRealizationAdjunction.unit.app B)).app (cgSingular.obj K)) :=
    isIso_enrichedExpComparison_adjoint cgGeometricRealizationAdjunction B K
  have h : realizedMapping B K = (cgFunctionCompactOpenSingularIso X K).inv ≫
      (enrichedExpComparison cgSingular X K ≫
        (pre (cgGeometricRealizationAdjunction.unit.app B)).app (cgSingular.obj K)) ≫
        (ihom B).map j.hom := by
    unfold realizedMapping singularCompactOpenComparison
    simp only [Category.assoc]
    have hn := (pre (sSetTopAdj.unit.app B)).naturality j.hom
    change (ihom (TopCat.toSSet.obj (cgForgetToTop.obj X))).map j.hom ≫
      (pre (sSetTopAdj.unit.app B)).app (TopCat.toSSet.obj (cgForgetToTop.obj K)) =
      (pre (sSetTopAdj.unit.app B)).app (cgSingular.obj K) ≫ (ihom B).map j.hom at hn
    have hp : (pre e.inv).app (cgSingular.obj K) ≫
        (pre (sSetTopAdj.unit.app B)).app (cgSingular.obj K) =
        (pre (cgGeometricRealizationAdjunction.unit.app B)).app (cgSingular.obj K) := by
      rw [← NatTrans.comp_app, ← pre_map, ← cgGeometricRealization_unit_toSSet]
      change (pre (cgGeometricRealizationAdjunction.unit.app B ≫ e.hom ≫ e.inv)).app _ = _
      rw [e.hom_inv_id]
      exact congrArg (fun f => (pre f).app (cgSingular.obj K))
        (Category.comp_id (cgGeometricRealizationAdjunction.unit.app B))
    exact congrArg (fun t => (cgFunctionCompactOpenSingularIso X K).inv ≫
      enrichedExpComparison cgSingular X K ≫ t)
      ((congrArg (fun t => (pre e.inv).app (cgSingular.obj K) ≫ t) hn).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom B).map j.hom) hp)))
  rw [h]
  infer_instance

/-- The realization comparison respects all simplicial reindexing maps. -/
theorem realizedMapping_pre {A : SSet.{u}} (f : A ⟶ B) :
    TopCat.toSSet.map (compactOpenPrecomp (cgGeometricRealization.map f) K) ≫
      realizedMapping A K = realizedMapping B K ≫ (pre f).app _ := by
  unfold realizedMapping
  rw [← Category.assoc, singularCompactOpenComparison_pre, Category.assoc,
    ← NatTrans.comp_app, ← pre_map, Category.assoc, ← NatTrans.comp_app, ← pre_map]
  change _ ≫ (pre (sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map f))).app _ = _
  have ht := sSetTopAdj.unit.naturality f
  change f ≫ sSetTopAdj.unit.app B = sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map f) at ht
  rw [← ht]

/-- A continuous constant family gives the actual constant family of simplicial maps. -/
theorem realizedMapping_constant :
    TopCat.toSSet.map (compactOpenConstant (cgGeometricRealization.obj B) K) ≫
      realizedMapping B K = curry (snd B (TopCat.toSSet.obj (cgForgetToTop.obj K))) := by
  rw [realizedMapping, ← Category.assoc, singularCompactOpenComparison_constant,
    curry_pre_app, whiskerRight_snd]
  rfl

/-- The point of the realization specified by a vertex of the source. -/
def realizedVertex (b : B _⦋0⦌) : toTop.obj B :=
  toTop.map (SSet.yonedaEquiv.symm b) default

private theorem pre_eval {A : SSet.{u}} (f : A ⟶ B) (a : A _⦋0⦌) (T : SSet.{u}) :
    (pre f).app T ≫ evalAtVertex a T = evalAtVertex (f.app _ a) T := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc,
    ← Category.id_comp (evalAtVertex (f.app _ a) T), comp_evalAtVertex, uncurry_id_eq_ev]
  apply congrArg (· ≫ (ihom.ev B).app T)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, lift_fst]
  · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]

private theorem realizedVertex_precomp (b : B _⦋0⦌) :
    compactOpenPrecomp (cgGeometricRealization.map (SSet.yonedaEquiv.symm b)) K =
      evaluate (realizedVertex B b) ≫ compactOpenConstant (cgGeometricRealization.obj Δ[0]) K := by
  apply TopCat.ext
  intro f
  apply ContinuousMap.ext
  intro t
  change f (toTop.map (SSet.yonedaEquiv.symm b) t) = f (toTop.map (SSet.yonedaEquiv.symm b) default)
  exact congrArg (fun z => f (toTop.map (SSet.yonedaEquiv.symm b) z))
    (Subsingleton.elim (α := toTop.obj (Δ[0] : SSet.{u})) t default)

/-- The mapping comparison intertwines evaluation at the actual vertex with
evaluation at its realization, as a map of simplicial sets. -/
theorem realizedMapping_evaluation (b : B _⦋0⦌) :
    realizedMapping B K ≫ evalAtVertex b (TopCat.toSSet.obj (cgForgetToTop.obj K)) =
      TopCat.toSSet.map (evaluate (realizedVertex B b)) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let f := SSet.yonedaEquiv.symm b
  have hv : f.app (op ⦋0⦌) v = b := by
    change (SSet.yonedaEquiv.symm b).app (op ⦋0⦌) v = b
    rw [SSet.yonedaEquiv_symm_zero]
    change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    exact ConcreteCategory.congr_hom (B.map_id _) b
  have h := realizedMapping_pre B K f
  rw [realizedVertex_precomp, Functor.map_comp, Category.assoc, realizedMapping_constant] at h
  have hv' : curry (snd (Δ[0] : SSet.{u}) (TopCat.toSSet.obj (cgForgetToTop.obj K))) ≫
      evalAtVertex v _ = 𝟙 _ := by
    rw [comp_evalAtVertex, uncurry_curry, lift_snd]
  calc
    _ = (realizedMapping B K ≫ (pre f).app _) ≫ evalAtVertex v _ := by
      rw [Category.assoc, pre_eval, hv]
    _ = _ := by rw [← h, Category.assoc, hv', Category.comp_id]

/-- The ordinary singular complex of a point is terminal. -/
def singularPointTerminal : IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit.{u+1})) :=
  IsTerminal.ofUniqueHom (fun _ => SSet.const (TopCat.toSSetObj₀Equiv.symm PUnit.unit)) (by
    intro A g
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ d).injective
    exact Subsingleton.elim _ _)

/-- The point comparison, in the direction used to transport the based pullback. -/
def singularPointIso : TopCat.toSSet.obj (TopCat.of PUnit.{u+1}) ≅ (Δ[0] : SSet.{u}) :=
  singularPointTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀

private theorem singularPoint_const (y : Y) :
    TopCat.toSSet.map (TopCat.const (X := TopCat.of PUnit.{u+1}) y) =
      singularPointIso.hom ≫ SSet.const (TopCat.toSSetObj₀Equiv.symm y) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change _ = (SSet.const (TopCat.toSSetObj₀Equiv.symm y) : (Δ[0] : SSet.{u}) ⟶ _).app d
    (singularPointIso.hom.app d x)
  apply (TopCat.toSSetObjEquiv Y d).injective
  apply ContinuousMap.ext
  intro t
  rfl

/-- The pointed simplicial mapping space, taken as the actual strict
pullback of evaluation on the internal mapping space. -/
abbrev pointedMappingFiber (b : B _⦋0⦌) (y : (cgForgetToTop.obj K)) :=
  pullback (evalAtVertex b (TopCat.toSSet.obj (cgForgetToTop.obj K)))
    (SSet.const (TopCat.toSSetObj₀Equiv.symm y) : (Δ[0] : SSet.{u}) ⟶ _)

/-- The based evaluation square remains a pullback under singular realization
comparison, with the specified vertex and ordinary basepoint unchanged. -/
theorem realizedMapping_isPullback (b : B _⦋0⦌) (y : cgForgetToTop.obj K) :
    IsPullback (TopCat.toSSet.map (inclusion (realizedVertex B b) y) ≫ realizedMapping B K)
      (stdSimplex.isTerminalObj₀.from _)
      (evalAtVertex b (TopCat.toSSet.obj (cgForgetToTop.obj K)))
      (SSet.const (TopCat.toSSetObj₀Equiv.symm y)) := by
  let : TopCat.toSSet.IsRightAdjoint := ⟨_, ⟨sSetTopAdj⟩⟩
  let : IsIso (realizedMapping B K) := realizedMapping_isIso B K
  have h := (basedMaps_isPullback (realizedVertex B b) y).map TopCat.toSSet
  apply h.of_iso (Iso.refl _) (asIso (realizedMapping B K)) singularPointIso (Iso.refl _)
  · exact (Category.id_comp _).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact (Category.comp_id _).trans (realizedMapping_evaluation B K b).symm
  · exact (Category.comp_id _).trans (singularPoint_const y)

/-- The actual singular complex of based compact-open maps is isomorphic to
the pointed simplicial mapping space with the same source and target points. -/
def basedMappingIso (b : B _⦋0⦌) (y : cgForgetToTop.obj K) :
    TopCat.toSSet.obj (basedMaps (realizedVertex B b) y) ≅ pointedMappingFiber B K b y :=
  (realizedMapping_isPullback B K b y).isoPullback

theorem basedMappingIso_fst (b : B _⦋0⦌) (y : cgForgetToTop.obj K) :
    (basedMappingIso B K b y).hom ≫ pullback.fst _ _ =
      TopCat.toSSet.map (inclusion (realizedVertex B b) y) ≫ realizedMapping B K :=
  (realizedMapping_isPullback B K b y).isoPullback_hom_fst

/-- Weak contractibility of the ordinary space is detected by the singular
complex, using the literal map to a point. -/
theorem singular_weaklyContractible_iff (T : TopCat.{u}) :
    IsWeaklyContractible (TopCat.toSSet.obj T) ↔
      IsWeakHomotopyEquivalence (TopCat.const (X := T) (Y := TopCat.of PUnit.{u+1}) PUnit.unit).hom := by
  let f := TopCat.const (X := T) (Y := TopCat.of PUnit.{u+1}) PUnit.unit
  rw [← singular_map_weakEquivalence_iff f, IsWeaklyContractible,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
      (TopCat.toSSet.map f ≫ singularPointIso.hom)]
  exact simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _

/-- Weak contractibility of the actual based mapping space is detected on
the strict simplicial fiber. -/
theorem pointedMappingFiber_weaklyContractible_iff (b : B _⦋0⦌) (y : cgForgetToTop.obj K) :
    IsWeaklyContractible (pointedMappingFiber B K b y) ↔
      IsWeakHomotopyEquivalence
        (TopCat.const (X := basedMaps (realizedVertex B b) y)
          (Y := TopCat.of PUnit.{u+1}) PUnit.unit).hom :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso (basedMappingIso B K b y).hom)).symm.trans
      (singular_weaklyContractible_iff _)

/-- The comparison also applies to a specific topological model of the
realization, using its actual image of the chosen vertex. -/
def basedMappingIsoOfRealization {Z : TopCat.{u}} (e : toTop.obj B ≅ Z)
    (b : B _⦋0⦌) (y : cgForgetToTop.obj K) :
    TopCat.toSSet.obj (basedMaps (e.hom (realizedVertex B b)) y) ≅ pointedMappingFiber B K b y :=
  TopCat.toSSet.mapIso (basedMapsSourceIso e (realizedVertex B b) y) ≪≫ basedMappingIso B K b y

end HigherToposTheory.PointedCompactOpen
