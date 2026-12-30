module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
public import HigherToposTheory.Chapter1.EnrichedExponentialComparison
public import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
public import HigherToposTheory.Chapter1.GeometricKanComparison

import all HigherToposTheory.Chapter1.CompactlyGeneratedExponentials

/-!
# Singular compact-open mapping spaces

Compact generation does not change maps from an actual standard simplex.
Consequently the ordinary singular complex of a compact-open mapping space
identifies with the compactly generated singular function space. The native
cartesian closed exponential comparison then gives a map to the internal
simplicial mapping space, weakly invertible for realized sources.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet Topology Convexity
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

local instance : simplicialGeometricWeakEquivalences.{u}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- The identity of continuous maps from the CG function space to the native
compact-open mapping space, continuous by compact generation. -/
def cgFunctionToCompactOpen (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    cgForgetToTop.obj ((ihom X).obj Y) ⟶ TopCat.of C(X.obj, Y.obj) :=
  @TopCat.ofHom _ _ (cgFunctionSpace X Y).obj.toTop.str ContinuousMap.compactOpen
    (@ContinuousMap.mk _ _ (cgFunctionSpace X Y).obj.toTop.str ContinuousMap.compactOpen
      (cgFunction X Y)
      (@continuous_le_dom _ _ (cgFunction X Y) ContinuousMap.compactOpen
        (cgFunctionSpace X Y).obj.toTop.str ContinuousMap.compactOpen
        (@compactGeneration_refines _ ContinuousMap.compactOpen)
        (@continuous_id _ ContinuousMap.compactOpen)))

/-- On the actual standard simplex, every continuous family in the compact-open
topology is continuous into its compact generation. -/
theorem cgFunctionToCompactOpen_singular_isIso (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    IsIso (TopCat.toSSet.map (cgFunctionToCompactOpen X Y)) := by
  suffices ∀ k, IsIso ((TopCat.toSSet.map (cgFunctionToCompactOpen X Y)).app k) by
    let _ := this
    exact NatIso.isIso_of_isIso_app _
  intro k
  rcases k with ⟨⟨k⟩⟩
  apply (isIso_iff_bijective _).2
  let T := StdSimplex ℝ (Fin (k + 1))
  let M := TopCat.of C(X.obj, Y.obj)
  let N := cgForgetToTop.obj (cgFunctionSpace X Y)
  let : T2Space T := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : CompactSpace T := inferInstance
  have h (a : (TopCat.toSSet.obj N) _⦋k⦌) (t : T) :
      M.toSSetObjEquiv _ ((TopCat.toSSet.map (cgFunctionToCompactOpen X Y)).app _ a) t =
        cgFunction X Y (N.toSSetObjEquiv _ a t) := rfl
  constructor
  · intro a b he
    apply (N.toSSetObjEquiv _).injective
    ext t
    have hh := congrArg (fun z => M.toSSetObjEquiv (op ⦋k⦌) z t) he
    exact hh
  · intro a
    let f : C(T, C(X.obj, Y.obj)) := M.toSSetObjEquiv _ a
    let f' : C(ULift.{u} T, C(X.obj, Y.obj)) := f.comp ⟨ULift.down, continuous_uliftDown⟩
    have hf' := continuous_into_compactGeneration f'
    let g : C(T, N) := @ContinuousMap.mk T N _ N.str f
      (@Continuous.comp T (ULift.{u} T) N _ _ N.str ULift.up f' hf' continuous_uliftUp)
    refine ⟨(N.toSSetObjEquiv _).symm g, ?_⟩
    apply (M.toSSetObjEquiv _).injective
    ext t
    rw [h, Equiv.apply_symm_apply]
    rfl

/-- Compact generation of the compact-open topology has the same native
singular simplicial set, through the actual identity of continuous maps. -/
def cgFunctionCompactOpenSingularIso (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    cgSingular.obj ((ihom X).obj Y) ≅ TopCat.toSSet.obj (TopCat.of C(X.obj, Y.obj)) :=
  letI := cgFunctionToCompactOpen_singular_isIso X Y
  cgSingularIso.app ((ihom X).obj Y) ≪≫ asIso (TopCat.toSSet.map (cgFunctionToCompactOpen X Y))

/-- The native comparison from ordinary singular compact-open mapping spaces to
internal simplicial mapping spaces. -/
def singularCompactOpenComparison (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    TopCat.toSSet.obj (TopCat.of C(X.obj, Y.obj)) ⟶
      (ihom (TopCat.toSSet.obj (cgForgetToTop.obj X))).obj
        (TopCat.toSSet.obj (cgForgetToTop.obj Y)) :=
  (cgFunctionCompactOpenSingularIso X Y).inv ≫
    enrichedExpComparison cgSingular X Y ≫
    (pre (cgSingularIso.inv.app X)).app (cgSingular.obj Y) ≫
    (ihom (TopCat.toSSet.obj (cgForgetToTop.obj X))).map (cgSingularIso.hom.app Y)

/-- The existing product-preserving realization–singular adjunction implies
weak invertibility of the enriched comparison out of a realization. -/
theorem cgRealized_enrichedExpComparison_weak (A : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    simplicialGeometricWeakEquivalences
      (enrichedExpComparison cgSingular (cgGeometricRealization.obj A) Y) := by
  let _ := isIso_enrichedExpComparison_adjoint cgGeometricRealizationAdjunction A Y
  let i := cgSingularIso.app Y
  have hi : Fibration i.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  let : (cgSingular.obj Y).KanComplex := @isFibrant_of_fibration _ _ _ _ _ _ _ i.hom hi
    (singularSet_kanComplex (cgForgetToTop.obj Y))
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _
    (simplicialGeometricWeakEquivalences_pre_app _ (cgGeometricRealization_unit_weakEquivalence A))
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The canonical enriched comparison is natural under precomposition. -/
@[reassoc] theorem cgEnrichedExpComparison_pre {X X' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X' ⟶ X) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    enrichedExpComparison cgSingular X Y ≫ (pre (cgSingular.map f)).app (cgSingular.obj Y) =
      cgSingular.map ((pre f).app Y) ≫ enrichedExpComparison cgSingular X' Y :=
  NatTrans.congr_app (expComparison_whiskerLeft cgSingular f) Y

/-- The enriched comparison is weakly invertible whenever the source is
isomorphic to an actual compactly generated realization. -/
theorem cgEnrichedExpComparison_weak_of_realized {A : SSet.{u}} {X : CompactlyGeneratedWeakHausdorff.{u}}
    (e : cgGeometricRealization.obj A ≅ X) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    simplicialGeometricWeakEquivalences (enrichedExpComparison cgSingular X Y) := by
  have hleft : IsIso ((pre e.hom).app Y) := by
    have : IsIso (pre e.hom) := by
      change IsIso ((MonoidalClosed.internalHom.map e.hom.op))
      infer_instance
    infer_instance
  have hright : IsIso ((pre (cgSingular.map e.hom)).app (cgSingular.obj Y)) := by
    have : IsIso (pre (cgSingular.map e.hom)) := by
      change IsIso ((MonoidalClosed.internalHom.map (cgSingular.map e.hom).op))
      infer_instance
    infer_instance
  apply simplicialGeometricWeakEquivalences.of_postcomp _ _
    (simplicialGeometricWeakEquivalences.of_isIso ((pre (cgSingular.map e.hom)).app (cgSingular.obj Y)))
  rw [cgEnrichedExpComparison_pre]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) (cgRealized_enrichedExpComparison_weak A Y)

/-- The native compact-open comparison into an internal simplicial mapping
space is a geometric weak equivalence for realized sources. -/
theorem singularCompactOpenComparison_weak_of_realized {A : SSet.{u}} {X : CompactlyGeneratedWeakHausdorff.{u}}
    (e : cgGeometricRealization.obj A ≅ X) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    simplicialGeometricWeakEquivalences (singularCompactOpenComparison X Y) := by
  have : IsIso (pre (cgSingularIso.inv.app X)) := by
    change IsIso ((MonoidalClosed.internalHom.map (cgSingularIso.inv.app X).op))
    infer_instance
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ (cgEnrichedExpComparison_weak_of_realized e Y)
      (simplicialGeometricWeakEquivalences.of_isIso _))

/-- Ordinary compact-open precomposition along a native map of compactly
generated spaces. -/
def compactOpenPrecomp {X X' : CompactlyGeneratedWeakHausdorff.{u}} (f : X' ⟶ X)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    TopCat.of C(X.obj, Y.obj) ⟶ TopCat.of C(X'.obj, Y.obj) :=
  TopCat.ofHom (ContinuousMap.compRightContinuousMap _ (cgContinuousMap f))

/-- The comparison of the compact-open and compactly generated topologies
commutes with the literal precomposition operations. -/
theorem cgFunctionToCompactOpen_pre {X X' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X' ⟶ X) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    cgForgetToTop.map ((pre f).app Y) ≫ cgFunctionToCompactOpen X' Y =
      cgFunctionToCompactOpen X Y ≫ compactOpenPrecomp f Y := by
  apply ConcreteCategory.hom_ext
  intro g
  apply ContinuousMap.ext
  intro x
  have he := congrArg (fun k : X' ⊗ ((ihom X).obj Y) ⟶ Y => cgContinuousMap k (x, g))
    (id_tensor_pre_app_comp_ev f Y)
  exact he

/-- The comparison of singular function spaces is natural for actual
precomposition in their source. -/
theorem cgFunctionCompactOpenSingularIso_pre {X X' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X' ⟶ X) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    cgSingular.map ((pre f).app Y) ≫ (cgFunctionCompactOpenSingularIso X' Y).hom =
      (cgFunctionCompactOpenSingularIso X Y).hom ≫ TopCat.toSSet.map (compactOpenPrecomp f Y) := by
  change cgSingular.map ((pre f).app Y) ≫
      (cgSingularIso.hom.app ((ihom X').obj Y) ≫ TopCat.toSSet.map (cgFunctionToCompactOpen X' Y)) =
    (cgSingularIso.hom.app ((ihom X).obj Y) ≫ TopCat.toSSet.map (cgFunctionToCompactOpen X Y)) ≫
      TopCat.toSSet.map (compactOpenPrecomp f Y)
  rw [cgSingularIso.hom.naturality_assoc]
  change cgSingularIso.hom.app ((ihom X).obj Y) ≫
    TopCat.toSSet.map (cgForgetToTop.map ((pre f).app Y)) ≫
    TopCat.toSSet.map (cgFunctionToCompactOpen X' Y) = _
  rw [← Functor.map_comp, cgFunctionToCompactOpen_pre, Functor.map_comp, Category.assoc]

/-- In the native singular compact-open comparison, precomposition is carried
to actual precomposition by the corresponding native singular map. -/
theorem singularCompactOpenComparison_pre {X X' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X' ⟶ X) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    TopCat.toSSet.map (compactOpenPrecomp f Y) ≫ singularCompactOpenComparison X' Y =
      singularCompactOpenComparison X Y ≫
        (pre (TopCat.toSSet.map (cgForgetToTop.map f))).app (TopCat.toSSet.obj (cgForgetToTop.obj Y)) := by
  let i := cgFunctionCompactOpenSingularIso X Y
  let j := cgFunctionCompactOpenSingularIso X' Y
  have hi : TopCat.toSSet.map (compactOpenPrecomp f Y) ≫ j.inv =
      i.inv ≫ cgSingular.map ((pre f).app Y) := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, j.inv_hom_id, Category.comp_id, Category.assoc,
      cgFunctionCompactOpenSingularIso_pre, ← Category.assoc, i.inv_hom_id, Category.id_comp]
  unfold singularCompactOpenComparison
  rw [← Category.assoc, hi]
  simp only [Category.assoc]
  rw [← cgEnrichedExpComparison_pre_assoc]
  have hn := cgSingularIso.inv.naturality f
  change TopCat.toSSet.map (cgForgetToTop.map f) ≫ cgSingularIso.inv.app X =
    cgSingularIso.inv.app X' ≫ cgSingular.map f at hn
  have hp : (pre (cgSingular.map f)).app (cgSingular.obj Y) ≫
      (pre (cgSingularIso.inv.app X')).app (cgSingular.obj Y) =
        (pre (cgSingularIso.inv.app X)).app (cgSingular.obj Y) ≫
          (pre (TopCat.toSSet.map (cgForgetToTop.map f))).app (cgSingular.obj Y) := by
    rw [← NatTrans.comp_app, ← pre_map, ← hn, pre_map, NatTrans.comp_app]
  rw [← Category.assoc ((pre (cgSingular.map f)).app (cgSingular.obj Y)), hp]
  simp only [Category.assoc]
  rw [← ((pre (TopCat.toSSet.map (cgForgetToTop.map f))).naturality (cgSingularIso.hom.app Y))]
  rfl

/-- The compact-open constant-map inclusion from the target space. -/
def compactOpenConstant (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    cgForgetToTop.obj Y ⟶ TopCat.of C(X.obj, Y.obj) :=
  TopCat.ofHom ContinuousMap.const'

/-- The comparison preserves the actual family of constant maps. This is
an equality of simplicial maps and thus includes all simplex parameters. -/
theorem singularCompactOpenComparison_constant (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    TopCat.toSSet.map (compactOpenConstant X Y) ≫ singularCompactOpenComparison X Y =
      curry (CartesianMonoidalCategory.snd
        (TopCat.toSSet.obj (cgForgetToTop.obj X)) (TopCat.toSSet.obj (cgForgetToTop.obj Y))) := by
  let c : Y ⟶ ((ihom X).obj Y) := cgCurry (CartesianMonoidalCategory.snd X Y)
  let i := cgFunctionCompactOpenSingularIso X Y
  let j := cgSingularIso.app Y
  have hc : cgForgetToTop.map c ≫ cgFunctionToCompactOpen X Y = compactOpenConstant X Y := by
    apply ConcreteCategory.hom_ext
    intro y
    rfl
  have hh : cgSingular.map c ≫ i.hom = j.hom ≫ TopCat.toSSet.map (compactOpenConstant X Y) := by
    change cgSingular.map c ≫ (cgSingularIso.hom.app ((ihom X).obj Y) ≫
      TopCat.toSSet.map (cgFunctionToCompactOpen X Y)) = _
    rw [cgSingularIso.hom.naturality_assoc]
    change cgSingularIso.hom.app Y ≫ TopCat.toSSet.map (cgForgetToTop.map c) ≫
      TopCat.toSSet.map (cgFunctionToCompactOpen X Y) = _
    rw [← Functor.map_comp, hc]
    rfl
  have hi : TopCat.toSSet.map (compactOpenConstant X Y) ≫ i.inv = j.inv ≫ cgSingular.map c := by
    apply (cancel_mono i.hom).1
    rw [Category.assoc, i.inv_hom_id, Category.comp_id, Category.assoc, hh,
      ← Category.assoc, j.inv_hom_id]
    exact (Category.id_comp _).symm
  have hm : cgSingular.map c ≫ enrichedExpComparison cgSingular X Y =
      curry (CartesianMonoidalCategory.snd (cgSingular.obj X) (cgSingular.obj Y)) := by
    apply uncurry_injective
    rw [uncurry_map_enrichedExpComparison, uncurry_curry]
    change Functor.LaxMonoidal.μ cgSingular X Y ≫ cgSingular.map
      (cgUncurry (cgCurry (CartesianMonoidalCategory.snd X Y))) = _
    rw [cgUncurry_cgCurry, Functor.Monoidal.μ_snd]
  unfold singularCompactOpenComparison
  rw [← Category.assoc, hi]
  simp only [Category.assoc]
  rw [← Category.assoc (cgSingular.map c), hm, curry_pre_app_assoc,
    CartesianMonoidalCategory.whiskerRight_snd]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, uncurry_curry, uncurry_curry]
  let U := (cgForgetToTop ⋙ TopCat.toSSet).obj X
  change U ◁ j.inv ≫ CartesianMonoidalCategory.snd U (cgSingular.obj Y) ≫ j.hom =
    CartesianMonoidalCategory.snd U ((cgForgetToTop ⋙ TopCat.toSSet).obj Y)
  rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc, j.inv_hom_id]
  exact Category.comp_id _

end HigherToposTheory
