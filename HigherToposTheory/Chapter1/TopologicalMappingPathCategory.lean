module

public import HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
public import HigherToposTheory.Chapter1.MappingPathFactorization
public import HigherToposTheory.Chapter1.SingularCompactOpenComparison
public import HigherToposTheory.Chapter1.TopologicalEquivalenceCore
public import HigherToposTheory.Chapter1.TopologicalIntervalResolution

import all HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter1.MappingPathFactorization

/-!
# The mapping-path factorization of a topological functor

Let ε : A ⟶ C be a functor of topological categories. We factor it as A ⟶ P(ε) ⟶ C through
the mapping-path category P(ε). It has the objects of A, and its hom space from a to b consists
of pairs (f, γ) of a point f of Hom_A(a, b) and a path γ in Hom_C(εa, εb) starting at ε(f),
with the compactly generated topology. Composition is composition in A on the first coordinate
and pointwise composition in C on the paths. This is the hom-wise mapping-path construction of
[HTT Example 1.2.13.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65), carried out
compatibly with composition.

## Main statements

* `TopologicalCategory.pathIncl ε : A ⟶ P(ε)` includes by constant paths, and
  `TopologicalCategory.pathRetract ε : P(ε) ⟶ A` forgets the path, with
  `pathIncl ε ≫ pathRetract ε = 𝟙 A`. The inclusion is a weak equivalence of topological categories
  in the sense of HTT Definition 1.1.3.6 (`pathIncl_isGeometricEquivalence`).
* `TopologicalCategory.pathEnd ε : P(ε) ⟶ C` evaluates the path at its end, with
  `pathIncl ε ≫ pathEnd ε = ε`. If ε is surjective on objects and a weak homotopy equivalence on
  every hom space, then `pathEnd ε` is a trivial fibration: it is surjective on objects and its
  hom maps become trivial Kan fibrations after taking singular complexes
  (`pathEnd_mem_topologicalTrivialFibrations`). In `TopologicalCategory.{0, 0}` this class is the
  right lifting class of the generating cofibrations
  (`quillenTrivialFibrations_eq_topologicalTrivialFibrations`).

Everything is stated in `TopologicalCategory.{u, u}` for an arbitrary universe `u`; the interval
is `ULift.{u} I`.

The hom spaces of P(ε) carry the compact generation of the subspace topology. Maps from a
standard simplex do not see the difference, so the singular complexes agree with those of the
ordinary mapping-path spaces of `HigherToposTheory.Chapter1.MappingPathFactorization`
(`pathHomComparison_singular_isIso`).
-/

public section

open CategoryTheory Limits MonoidalCategory EnrichedCategory HomotopicalAlgebra SSet Opposite
open CartesianMonoidalCategory Convexity
open scoped unitInterval Topology Simplicial

set_option autoImplicit false

namespace HigherToposTheory.TopologicalCategory

noncomputable section

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "CG" => CompactlyGeneratedWeakHausdorff.{u}


/-- The unit interval as an object of CGWH. -/
@[expose] def pathInterval : CG :=
  ⟨CompactlyGenerated.of (ULift.{u} I), isWeakHausdorff_of_t2 _⟩

variable {A C : TopologicalCategory.{u, u}} (ε : A ⟶ C)

/-- The ambient space of the mapping-path hom space: pairs of a morphism of `A` and a path in the
corresponding hom space of `C`. -/
@[expose] def pathHomAmbient (a b : A) : CG :=
  (a ⟶[CG] b) ⊗ cgFunctionSpace pathInterval (ε.obj a ⟶[CG] ε.obj b)

/-- The pairs whose path starts at the image of the morphism. -/
@[expose] def pathHomSubset (a b : A) : Set (pathHomAmbient ε a b).obj :=
  {p | cgFunction _ _ p.2 (ULift.up (0 : I)) = cgUnderlyingMap (ε.map a b) p.1}

/-- The hom space of the mapping-path category. -/
@[expose] def pathHom (a b : A) : CG :=
  cgSubspace (pathHomAmbient ε a b) (pathHomSubset ε a b)

/-- The morphism of `A` underlying a point of the mapping-path hom space. -/
def pathHomSource (a b : A) : pathHom ε a b ⟶ (a ⟶[CG] b) :=
  cgSubspaceInclusion _ _ ≫ fst _ _

/-- The path underlying a point of the mapping-path hom space. -/
def pathHomPath (a b : A) :
    pathHom ε a b ⟶ cgFunctionSpace pathInterval (ε.obj a ⟶[CG] ε.obj b) :=
  cgSubspaceInclusion _ _ ≫ snd _ _

@[simp] theorem pathHomSource_apply (a b : A) (p : (pathHom ε a b).obj) :
    cgUnderlyingMap (pathHomSource ε a b) p = p.val.1 := by rfl

@[simp] theorem pathHomPath_apply (a b : A) (p : (pathHom ε a b).obj) :
    cgUnderlyingMap (pathHomPath ε a b) p = p.val.2 := by rfl

theorem pathHom_start {a b : A} (p : (pathHom ε a b).obj) :
    cgFunction _ _ p.val.2 (ULift.up (0 : I)) = cgUnderlyingMap (ε.map a b) p.val.1 :=
  p.property

theorem pathHom_ext {a b : A} {p q : (pathHom ε a b).obj} (h₁ : p.val.1 = q.val.1)
    (h₂ : ∀ t : ULift.{u} I, cgFunction _ _ p.val.2 t = cgFunction _ _ q.val.2 t) : p = q :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

/-- The identity of the mapping-path category: the identity of `A` with the constant path. -/
def pathIdentity (a : A) : 𝟙_ CG ⟶ pathHom ε a a := by
  let e : pathHomSubset ε a a :=
    ⟨(cgUnderlyingMap (eId CG a) PUnit.unit,
        ContinuousMap.const (ULift.{u} I) (cgUnderlyingMap (eId CG (ε.obj a)) PUnit.unit)),
      by exact (congrArg (fun k ↦ cgUnderlyingMap k PUnit.unit) (ε.map_id a)).symm⟩
  exact (cgSubspaceHomEquiv _ _ _).symm (ContinuousMap.const _ e)

theorem pathIdentity_apply (a : A) (u : (𝟙_ CG).obj) :
    (cgUnderlyingMap (pathIdentity ε a) u).val =
      (cgUnderlyingMap (eId CG a) PUnit.unit,
        ContinuousMap.const (ULift.{u} I) (cgUnderlyingMap (eId CG (ε.obj a)) PUnit.unit)) := by rfl

/-- Pointwise composition of the two paths, as a CG morphism out of the interval. -/
def pathCompositionPath (a b c : A) :
    pathInterval ⊗ (pathHom ε a b ⊗ pathHom ε b c) ⟶ (ε.obj a ⟶[CG] ε.obj c) :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ pathHomPath ε a b) ≫ cgEvaluate _ _)
      (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ pathHomPath ε b c) ≫ cgEvaluate _ _) ≫
    eComp CG (ε.obj a) (ε.obj b) (ε.obj c)

/-- Composition in `A` and pointwise composition of paths, into the ambient space. -/
def pathCompositionAmbient (a b c : A) :
    pathHom ε a b ⊗ pathHom ε b c ⟶ pathHomAmbient ε a c :=
  lift ((pathHomSource ε a b ⊗ₘ pathHomSource ε b c) ≫ eComp CG a b c)
    (cgCurry (pathCompositionPath ε a b c))

theorem pathCompositionAmbient_fst (a b c : A) (z : (pathHom ε a b ⊗ pathHom ε b c).obj) :
    (cgUnderlyingMap (pathCompositionAmbient ε a b c) z).1 =
      cgUnderlyingMap (eComp CG a b c) (z.1.val.1, z.2.val.1) := by rfl

theorem pathCompositionAmbient_snd (a b c : A) (z : (pathHom ε a b ⊗ pathHom ε b c).obj)
    (t : ULift.{u} I) :
    cgFunction _ _ (cgUnderlyingMap (pathCompositionAmbient ε a b c) z).2 t =
      cgUnderlyingMap (eComp CG (ε.obj a) (ε.obj b) (ε.obj c))
        (cgFunction _ _ z.1.val.2 t, cgFunction _ _ z.2.val.2 t) := by rfl

theorem pathCompositionAmbient_mem (a b c : A) (z : (pathHom ε a b ⊗ pathHom ε b c).obj) :
    cgUnderlyingMap (pathCompositionAmbient ε a b c) z ∈ pathHomSubset ε a c := by
  change cgFunction _ _ (cgUnderlyingMap (pathCompositionAmbient ε a b c) z).2 (ULift.up (0 : I)) =
    cgUnderlyingMap (ε.map a c) (cgUnderlyingMap (pathCompositionAmbient ε a b c) z).1
  rw [pathCompositionAmbient_snd, pathCompositionAmbient_fst, pathHom_start, pathHom_start]
  exact (congrArg (fun k ↦ cgUnderlyingMap k (z.1.val.1, z.2.val.1)) (ε.map_comp a b c)).symm

/-- Composition of the mapping-path category. -/
def pathComposition (a b c : A) :
    pathHom ε a b ⊗ pathHom ε b c ⟶ pathHom ε a c :=
  (cgSubspaceHomEquiv _ _ _).symm
    ⟨fun z ↦ ⟨cgUnderlyingMap (pathCompositionAmbient ε a b c) z,
        pathCompositionAmbient_mem ε a b c z⟩,
      (cgUnderlyingMap (pathCompositionAmbient ε a b c)).continuous.codRestrict
        (pathCompositionAmbient_mem ε a b c)⟩

theorem pathComposition_fst (a b c : A) (z : (pathHom ε a b ⊗ pathHom ε b c).obj) :
    (cgUnderlyingMap (pathComposition ε a b c) z).val.1 =
      cgUnderlyingMap (eComp CG a b c) (z.1.val.1, z.2.val.1) := by rfl

theorem pathComposition_snd (a b c : A) (z : (pathHom ε a b ⊗ pathHom ε b c).obj)
    (t : ULift.{u} I) :
    cgFunction _ _ (cgUnderlyingMap (pathComposition ε a b c) z).val.2 t =
      cgUnderlyingMap (eComp CG (ε.obj a) (ε.obj b) (ε.obj c))
        (cgFunction _ _ z.1.val.2 t, cgFunction _ _ z.2.val.2 t) := by rfl

theorem eComp_eId_left_apply {D : TopologicalCategory.{u, u}} {a b : D} (h : homSpace a b) :
    cgUnderlyingMap (eComp CG a a b) (cgUnderlyingMap (eId CG a) PUnit.unit, h) = h :=
  congrArg (fun k ↦ cgUnderlyingMap k h) (e_id_comp CG a b)

theorem eComp_eId_right_apply {D : TopologicalCategory.{u, u}} {a b : D} (h : homSpace a b) :
    cgUnderlyingMap (eComp CG a b b) (h, cgUnderlyingMap (eId CG b) PUnit.unit) = h :=
  congrArg (fun k ↦ cgUnderlyingMap k h) (e_comp_id CG a b)

theorem eComp_assoc_apply {D : TopologicalCategory.{u, u}} {a b c d : D}
    (f : homSpace a b) (g : homSpace b c) (h : homSpace c d) :
    cgUnderlyingMap (eComp CG a c d) (cgUnderlyingMap (eComp CG a b c) (f, g), h) =
      cgUnderlyingMap (eComp CG a b d) (f, cgUnderlyingMap (eComp CG b c d) (g, h)) :=
  congrArg (fun k ↦ cgUnderlyingMap k (f, g, h)) (e_assoc CG a b c d)

theorem pathCategory_id_comp (a b : A) :
    (λ_ _).inv ≫ pathIdentity ε a ▷ _ ≫ pathComposition ε a a b = 𝟙 (pathHom ε a b) :=
  cgHom_ext fun p ↦ pathHom_ext ε (eComp_eId_left_apply p.val.1)
    (fun t ↦ eComp_eId_left_apply (cgFunction _ _ p.val.2 t))

theorem pathCategory_comp_id (a b : A) :
    (ρ_ _).inv ≫ _ ◁ pathIdentity ε b ≫ pathComposition ε a b b = 𝟙 (pathHom ε a b) :=
  cgHom_ext fun p ↦ pathHom_ext ε (eComp_eId_right_apply p.val.1)
    (fun t ↦ eComp_eId_right_apply (cgFunction _ _ p.val.2 t))

theorem pathCategory_assoc (a b c d : A) :
    (α_ (pathHom ε a b) (pathHom ε b c) (pathHom ε c d)).inv ≫
        pathComposition ε a b c ▷ _ ≫ pathComposition ε a c d =
      _ ◁ pathComposition ε b c d ≫ pathComposition ε a b d :=
  cgHom_ext fun p ↦ pathHom_ext ε (eComp_assoc_apply p.1.val.1 p.2.1.val.1 p.2.2.val.1)
    (fun t ↦ eComp_assoc_apply (cgFunction _ _ p.1.val.2 t)
      (cgFunction _ _ p.2.1.val.2 t) (cgFunction _ _ p.2.2.val.2 t))

/-- The mapping-path category of a functor of topological categories. -/
@[expose] def pathCategory : TopologicalCategory.{u, u} where
  Obj := A.Obj
  enrichment :=
    { Hom := pathHom ε
      id := pathIdentity ε
      comp := pathComposition ε
      id_comp := pathCategory_id_comp ε
      comp_id := pathCategory_comp_id ε
      assoc := pathCategory_assoc ε }

/-- The constant path at a point, as a CG morphism. -/
def constPath (Y : CG) : Y ⟶ cgFunctionSpace pathInterval Y :=
  cgCurry (snd _ _)

theorem constPath_apply (Y : CG) (y : Y.obj) (t : ULift.{u} I) :
    cgFunction _ _ (cgUnderlyingMap (constPath Y) y) t = y := by rfl

/-- The inclusion of a hom space of `A` by constant paths, into the ambient space. -/
def pathInclAmbient (a b : A) : (a ⟶[CG] b) ⟶ pathHomAmbient ε a b :=
  lift (𝟙 _) (ε.map a b ≫ constPath _)

theorem pathInclAmbient_mem (a b : A) (f : homSpace a b) :
    cgUnderlyingMap (pathInclAmbient ε a b) f ∈ pathHomSubset ε a b := by rfl

/-- The hom map of the inclusion by constant paths. -/
def pathInclMap (a b : A) : (a ⟶[CG] b) ⟶ pathHom ε a b :=
  (cgSubspaceHomEquiv _ _ _).symm
    ⟨fun f ↦ ⟨cgUnderlyingMap (pathInclAmbient ε a b) f, pathInclAmbient_mem ε a b f⟩,
      (cgUnderlyingMap (pathInclAmbient ε a b)).continuous.codRestrict (pathInclAmbient_mem ε a b)⟩

theorem pathInclMap_fst (a b : A) (f : homSpace a b) :
    (cgUnderlyingMap (pathInclMap ε a b) f).val.1 = f := by rfl

theorem pathInclMap_snd (a b : A) (f : homSpace a b) (t : ULift.{u} I) :
    cgFunction _ _ (cgUnderlyingMap (pathInclMap ε a b) f).val.2 t =
      cgUnderlyingMap (ε.map a b) f := by rfl

theorem pathInclMap_id (a : A) : eId CG a ≫ pathInclMap ε a a = pathIdentity ε a :=
  cgHom_ext fun u ↦ pathHom_ext ε rfl
    (fun _ ↦ congrArg (fun k ↦ cgUnderlyingMap k u) (ε.map_id a))

theorem pathInclMap_comp (a b c : A) :
    eComp CG a b c ≫ pathInclMap ε a c =
      (pathInclMap ε a b ⊗ₘ pathInclMap ε b c) ≫ pathComposition ε a b c :=
  cgHom_ext fun z ↦ pathHom_ext ε rfl
    (fun _ ↦ congrArg (fun k ↦ cgUnderlyingMap k z) (ε.map_comp a b c))

/-- The inclusion A ⟶ P(ε) by constant paths. -/
@[expose] def pathIncl : A ⟶ pathCategory ε where
  obj a := (show A from a)
  map a b := pathInclMap ε a b
  map_id a := pathInclMap_id ε a
  map_comp a b c := pathInclMap_comp ε a b c

theorem pathHomSource_id (a : A) : pathIdentity ε a ≫ pathHomSource ε a a = eId CG a :=
  cgHom_ext fun _ ↦ rfl

theorem pathHomSource_comp (a b c : A) :
    pathComposition ε a b c ≫ pathHomSource ε a c =
      (pathHomSource ε a b ⊗ₘ pathHomSource ε b c) ≫ eComp CG a b c :=
  cgHom_ext fun _ ↦ rfl

/-- The retraction P(ε) ⟶ A forgetting the path. -/
@[expose] def pathRetract : pathCategory ε ⟶ A where
  obj a := (show A from a)
  map a b := pathHomSource ε a b
  map_id a := pathHomSource_id ε a
  map_comp a b c := pathHomSource_comp ε a b c

/-- The end point 1 of the interval, as a CG morphism. -/
def pathEndPoint : 𝟙_ CG ⟶ pathInterval :=
  cgHom (ContinuousMap.const _ (ULift.up (1 : I)))

/-- Evaluation of a path at its end, as a CG morphism. -/
def pathEvalEnd (Y : CG) : cgFunctionSpace pathInterval Y ⟶ Y :=
  lift (toUnit _ ≫ pathEndPoint) (𝟙 _) ≫ cgEvaluate _ _

theorem pathEvalEnd_apply (Y : CG) (γ : (cgFunctionSpace pathInterval Y).obj) :
    cgUnderlyingMap (pathEvalEnd Y) γ = cgFunction _ _ γ (ULift.up (1 : I)) := by rfl

/-- The hom map of evaluation at the end. -/
def pathEndMap (a b : A) : pathHom ε a b ⟶ (ε.obj a ⟶[CG] ε.obj b) :=
  pathHomPath ε a b ≫ pathEvalEnd _

theorem pathEndMap_id (a : A) : pathIdentity ε a ≫ pathEndMap ε a a = eId CG (ε.obj a) :=
  cgHom_ext fun _ ↦ rfl

theorem pathEndMap_comp (a b c : A) :
    pathComposition ε a b c ≫ pathEndMap ε a c =
      (pathEndMap ε a b ⊗ₘ pathEndMap ε b c) ≫ eComp CG (ε.obj a) (ε.obj b) (ε.obj c) :=
  cgHom_ext fun _ ↦ rfl

/-- The functor P(ε) ⟶ C evaluating the path at its end. -/
@[expose] def pathEnd : pathCategory ε ⟶ C where
  obj a := ε.obj a
  map a b := pathEndMap ε a b
  map_id a := pathEndMap_id ε a
  map_comp a b c := pathEndMap_comp ε a b c

theorem pathIncl_comp_pathRetract : pathIncl ε ≫ pathRetract ε = 𝟙 A :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ by
    change pathInclMap ε a b ≫ pathHomSource ε a b ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id]
    exact cgHom_ext fun _ ↦ rfl)

theorem pathIncl_comp_pathEnd : pathIncl ε ≫ pathEnd ε = ε :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ by
    change (pathInclMap ε a b ≫ pathEndMap ε a b) ≫ 𝟙 _ = ε.map a b
    rw [Category.comp_id]
    exact cgHom_ext fun _ ↦ rfl)

/-! ### Comparison with the ordinary mapping-path space -/

/-- The identity map from the mapping-path hom space to the ordinary mapping-path space of the
hom map of `ε`, continuous because compact generation refines the topology. -/
@[expose] def pathHomComparison (a b : A) :
    cgForgetToTop.obj (pathHom ε a b) ⟶ mappingPathSpace (cgForgetToTop.map (ε.map a b)) :=
  TopCat.ofHom (X := cgForgetToTop.obj (pathHom ε a b))
    ⟨fun p ↦ ⟨(p.val.1, (cgFunction _ _ p.val.2).comp ⟨ULift.up, continuous_uliftUp⟩),
      p.property⟩, by
    exact ((cgUnderlyingMap (pathHomSource ε a b)).continuous.prodMk
      ((ContinuousMap.continuous_precomp _).comp
        ((cgFunctionToCompactOpen pathInterval (ε.obj a ⟶[CG] ε.obj b)).hom.continuous.comp
          (cgUnderlyingMap (pathHomPath ε a b)).continuous))).subtype_mk _⟩

theorem pathHomComparison_injective (a b : A) :
    Function.Injective (pathHomComparison ε a b) := by
  intro p q h
  have h' := congrArg Subtype.val h
  have h₁ := congrArg Prod.fst h'
  have h₂ := fun t : ULift.{u} I ↦ congrArg (fun r ↦ r.2 t.down) h'
  exact pathHom_ext ε h₁ h₂

theorem pathHomComparison_singular_isIso (a b : A) :
    IsIso (TopCat.toSSet.map (pathHomComparison ε a b)) := by
  suffices ∀ k, IsIso ((TopCat.toSSet.map (pathHomComparison ε a b)).app k) by
    exact NatIso.isIso_of_isIso_app _
  intro k
  rcases k with ⟨⟨k⟩⟩
  apply (isIso_iff_bijective _).2
  let T := StdSimplex ℝ (Fin (k + 1))
  let M := mappingPathSpace (cgForgetToTop.map (ε.map a b))
  let N := cgForgetToTop.obj (pathHom ε a b)
  let : T2Space T := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : CompactSpace T := inferInstance
  have h (x : (TopCat.toSSet.obj N) _⦋k⦌) (t : T) :
      M.toSSetObjEquiv _ ((TopCat.toSSet.map (pathHomComparison ε a b)).app _ x) t =
        pathHomComparison ε a b (N.toSSetObjEquiv _ x t) := by rfl
  constructor
  · intro x y he
    apply (N.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro t
    have hh := congrArg (fun z ↦ (M.toSSetObjEquiv (op ⦋k⦌) z t).val) he
    simp only [h] at hh
    exact pathHomComparison_injective ε a b (Subtype.ext hh)
  · intro x
    let f : C(T, M) := M.toSSetObjEquiv _ x
    let f₂ : C(ULift.{u} T, C(ULift.{u} I, homSpace (ε.obj a) (ε.obj b))) :=
      ⟨fun t ↦ (f t.down).val.2.comp ⟨ULift.down, continuous_uliftDown⟩,
        (ContinuousMap.continuous_precomp _).comp
          (((continuous_subtype_val.snd).comp f.continuous).comp continuous_uliftDown)⟩
    have hf₂ := continuous_into_compactGeneration f₂
    let g₀ : C(ULift.{u} T, (pathHomAmbient ε a b).obj) :=
      @ContinuousMap.mk (ULift.{u} T) (pathHomAmbient ε a b).obj _
        (pathHomAmbient ε a b).obj.toTop.str
        (fun t ↦ ((f t.down).val.1, f₂ t)) <| by
          refine continuous_into_compactGeneration
            (⟨fun t ↦ ((f t.down).val.1, f₂ t), ?_⟩ :
              C(ULift.{u} T, homSpace a b × (cgFunctionSpace pathInterval
                (ε.obj a ⟶[CG] ε.obj b)).obj))
          exact (((continuous_subtype_val.fst).comp f.continuous).comp continuous_uliftDown).prodMk
            hf₂
    have hmem (t : ULift.{u} T) : g₀ t ∈ pathHomSubset ε a b := (f t.down).property
    let g₁ : C(ULift.{u} T, pathHomSubset ε a b) := ⟨fun t ↦ ⟨g₀ t, hmem t⟩,
      g₀.continuous.subtype_mk hmem⟩
    have hg₁ := continuous_into_compactGeneration g₁
    let g : C(T, N) := @ContinuousMap.mk T N _ N.str (fun t ↦ g₁ (ULift.up t))
      (@Continuous.comp T (ULift.{u} T) N _ _ N.str _ _ hg₁ continuous_uliftUp)
    refine ⟨(N.toSSetObjEquiv _).symm g, ?_⟩
    apply (M.toSSetObjEquiv _).injective
    ext t
    rw [h, Equiv.apply_symm_apply]
    rfl

theorem pathHomComparison_isWeakHomotopyEquivalence (a b : A) :
    IsWeakHomotopyEquivalence (pathHomComparison ε a b).hom := by
  let := pathHomComparison_singular_isIso ε a b
  exact (singular_map_weakEquivalence_iff _).1 (simplicialGeometricWeakEquivalences.of_isIso _)

theorem pathHomComparison_pathInclMap (a b : A) :
    (pathHomComparison ε a b).hom.comp (cgForgetToTop.map (pathInclMap ε a b)).hom =
      (mappingPathIncl (cgForgetToTop.map (ε.map a b))).hom := by rfl

theorem pathHomComparison_mappingPathEnd (a b : A) :
    cgForgetToTop.map ((pathEnd ε).map a b) =
      pathHomComparison ε a b ≫ mappingPathEnd (cgForgetToTop.map (ε.map a b)) := by rfl

/-- The inclusion by constant paths is a weak homotopy equivalence on every hom space. -/
theorem pathInclMap_isWeakHomotopyEquivalence (a b : A) :
    IsWeakHomotopyEquivalence (cgContinuousMap (pathInclMap ε a b)) := by
  let e := mappingPathHomotopyEquiv (cgForgetToTop.map (ε.map a b))
  have he : IsWeakHomotopyEquivalence (mappingPathIncl (cgForgetToTop.map (ε.map a b))).hom :=
    isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun e.left_inv.some
      e.right_inv.some
  rw [← pathHomComparison_pathInclMap] at he
  exact ((pathHomComparison_isWeakHomotopyEquivalence ε a b).comp_left_iff _).1 he

/-- The inclusion A ⟶ P(ε) by constant paths is a weak equivalence of topological categories
(HTT Definition 1.1.3.6). -/
theorem pathIncl_isGeometricEquivalence : IsGeometricEquivalence (pathIncl ε) := by
  rw [isGeometricEquivalence_iff_weakHomotopyEquivalence]
  exact ⟨pathInclMap_isWeakHomotopyEquivalence ε, fun d ↦ ⟨d, ⟨Iso.refl _⟩⟩⟩

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The trivial fibrations of topological categories, in every universe: functors that are
surjective on objects and whose hom maps become trivial Kan fibrations after taking singular
complexes. In `TopologicalCategory.{0, 0}` this is `IntervalResolution.quillenTrivialFibrations`,
the right lifting class of the generating cofibrations
(`quillenTrivialFibrations_eq_topologicalTrivialFibrations`). -/
@[expose] def topologicalTrivialFibrations : MorphismProperty TopologicalCategory.{u, u} :=
  fun _ _ F ↦ Function.Surjective F.obj ∧
    ∀ x y, trivialFibrations SSet.{u} (cgSingular.map (F.map x y))

theorem quillenTrivialFibrations_eq_topologicalTrivialFibrations :
    IntervalResolution.quillenTrivialFibrations = topologicalTrivialFibrations.{0} := rfl

/-- If `ε` is surjective on objects and a weak homotopy equivalence on every hom space, then
evaluation at the end P(ε) ⟶ C is a trivial fibration of topological categories: surjective on
objects, with every hom map a trivial Kan fibration after taking singular complexes. -/
theorem pathEnd_mem_topologicalTrivialFibrations (hobj : Function.Surjective ε.obj)
    (hmap : ∀ a b : A, IsWeakHomotopyEquivalence (cgContinuousMap (ε.map a b))) :
    topologicalTrivialFibrations (pathEnd ε) := by
  refine ⟨hobj, fun a b ↦ ?_⟩
  let φ := pathHomComparison ε a b
  let e := mappingPathEnd (cgForgetToTop.map (ε.map a b))
  let := pathHomComparison_singular_isIso ε a b
  have hfib : Fibration (TopCat.toSSet.map e) := fibration_singular_mappingPathEnd _
  have hwe : IsWeakHomotopyEquivalence (φ ≫ e).hom :=
    ((mappingPathEnd_weakHomotopyEquivalence_iff _).2 (hmap a b)).comp
      (pathHomComparison_isWeakHomotopyEquivalence ε a b)
  have htop : trivialFibrations SSet.{u} (TopCat.toSSet.map (φ ≫ e)) := by
    rw [mem_trivialFibrations_iff, Functor.map_comp]
    refine ⟨inferInstance, ?_⟩
    rw [weakEquivalence_iff, ← Functor.map_comp]
    exact (singular_map_weakEquivalence_iff _).2 hwe
  have htop' : trivialFibrations SSet.{u}
      (TopCat.toSSet.map (cgForgetToTop.map ((pathEnd ε).map a b))) := htop
  exact ((trivialFibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoOfNatIso cgSingularIso (Arrow.mk ((pathEnd ε).map a b)))).2 htop'

end

end HigherToposTheory.TopologicalCategory
