module

public import HigherToposTheory.Chapter7.WielandCircleDeckKernel
public import HigherToposTheory.Chapter1.SingularKanComplex
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.StrictArrowDiagrams
public import HigherToposTheory.Chapter4.LimitConeMorphisms

/-!
# The loop-space presheaf in Wieland's example

HTT Warning 7.2.2.31 (April 2017, printed p.737 / PDF p.755) constructs
`F'` by taking singular complexes of the spaces of maps from the actual
circles of the finite quotient site into a topological space `K`.
We form this diagram with the compact-open topology, its literal restriction
maps and the natural inclusion of constant maps. We also identify strict
invariant maps along a canonical finite cover by the native quotient property.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet Topology
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime]

/-- The native compact-open mapping-space functor, contravariant in the source. -/
def compactOpenMappingSpaceFunctor (K : TopCat.{0}) : TopCat.{0}ᵒᵖ ⥤ TopCat.{0} where
  obj X := TopCat.of C(X.unop, K)
  map f := TopCat.ofHom (ContinuousMap.compRightContinuousMap K f.unop.hom)
  map_id X := by
    ext g x
    rfl
  map_comp f g := by
    ext a x
    rfl

/-- The actual compact-open mapping-space presheaf on the original finite quotient site. -/
def circleLoopPresheafTop (K : TopCat.{0}) : (WielandObj p)ᵒᵖ ⥤ TopCat.{0} :=
  (wielandCircleFunctor p).op ⋙ compactOpenMappingSpaceFunctor K

/-- The restriction along any original site map is precomposition by the
actual reduction-translation map of the circles. -/
theorem circleLoopPresheafTop_map_apply (K : TopCat.{0}) {X Y : WielandObj p}
    (f : X ⟶ Y) (g : C(wielandCircle p Y.level, K)) (x : wielandCircle p X.level) :
    (show C(wielandCircle p X.level, K) from (circleLoopPresheafTop p K).map f.op g) x =
      g (circleProjection (le_of_hom f) x + circleTranslation Y.level (f.toFun 0)) := rfl

/-- The constant-map inclusion is a native continuous natural transformation. -/
def circleLoopConstantTop (K : TopCat.{0}) :
    (Functor.const (WielandObj p)ᵒᵖ).obj K ⟶ circleLoopPresheafTop p K where
  app X := TopCat.ofHom ContinuousMap.const'
  naturality _ _ f := by
    ext k
    rfl

/-- The inclusion sends a point to its constant continuous map. -/
@[simp] theorem circleLoopConstantTop_app (K : TopCat.{0}) (X : (WielandObj p)ᵒᵖ)
    (k : K) (x : wielandCircle p X.unop.level) :
    (show C(wielandCircle p X.unop.level, K) from (circleLoopConstantTop p K).app X k) x = k := rfl

/-- Apply the actual singular simplicial set functor to the compact-open diagram. -/
def circleLoopSingularPresheaf (K : TopCat.{0}) : (WielandObj p)ᵒᵖ ⥤ SSet.{0} :=
  circleLoopPresheafTop p K ⋙ TopCat.toSSet

/-- Each value is a genuine Kan complex. -/
theorem circleLoopSingularPresheaf_kan (K : TopCat.{0}) (X : (WielandObj p)ᵒᵖ) :
    ((circleLoopSingularPresheaf p K).obj X).KanComplex :=
  singularSet_kanComplex _

/-- The constant-map inclusion after applying the native singular functor. -/
def circleLoopConstantSingular (K : TopCat.{0}) :
    (Functor.const (WielandObj p)ᵒᵖ).obj (TopCat.toSSet.obj K) ⟶ circleLoopSingularPresheaf p K :=
  (Functor.constComp _ _ _).inv ≫ Functor.whiskerRight (circleLoopConstantTop p K) TopCat.toSSet

/-- The actual diagram of spaces on the lifted original opposite nerve. -/
def circleLoopSpaceDiagram (K : TopCat.{0}) :
    (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}.mapIso (nerveOpIso (WielandObj p)).symm).hom ≫
    strictKanDiagramNerve (circleLoopSingularPresheaf p K) (circleLoopSingularPresheaf_kan p K)

/-- The actual vertex of the printed presheaf quasicategory corresponding to `F'`. -/
def circleLoopSpacePresheaf (K : TopCat.{0}) : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ (circleLoopSpaceDiagram p K)

/-- The value at an actual opposite site vertex is the singular complex of the
compact-open mapping space from the corresponding circle. -/
theorem circleLoopSpaceDiagram_vertex (K : TopCat.{0}) (X : WielandObj p) :
    (circleLoopSpaceDiagram p K).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveEquiv.symm X))) =
      spaces.ofKan ((strictKanDiagram (circleLoopSingularPresheaf p K)
        (circleLoopSingularPresheaf_kan p K)).obj (op X)) := by
  have h : (nerveOpIso (WielandObj p)).inv.app (op ⦋0⦌)
      (opObjEquiv.symm (nerveEquiv.symm X)) = nerveEquiv.symm (op X) := by
    refine (nerveOpIso_inv_app (WielandObj p) (nerveEquiv.symm X)).trans ?_
    apply ComposableArrows.ext₀
    rfl
  change (strictKanDiagramNerve (circleLoopSingularPresheaf p K)
    (circleLoopSingularPresheaf_kan p K)).app (op ⦋0⦌)
    (ULift.up ((nerveOpIso (WielandObj p)).inv.app (op ⦋0⦌)
      (opObjEquiv.symm (nerveEquiv.symm X)))) = _
  rw [h, strictKanDiagramNerve_vertex]

/-- The actual printed presheaf encodes the diagram of singular loop spaces. -/
theorem printedPresheafMap_circleLoopSpacePresheaf (K : TopCat.{0}) :
    printedPresheafMap (nerve (WielandObj p)) (circleLoopSpacePresheaf p K) =
      circleLoopSpaceDiagram p K := Equiv.symm_apply_apply _ _

/-- The constant singular presheaf on the same original site. -/
def circleConstantSpaceDiagram (K : TopCat.{0}) :
    (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}.mapIso (nerveOpIso (WielandObj p)).symm).hom ≫
    strictKanDiagramNerve ((Functor.const (WielandObj p)ᵒᵖ).obj (TopCat.toSSet.obj K))
      (fun _ => singularSet_kanComplex K)

/-- The constant singular presheaf as an actual vertex of the printed presheaf quasicategory. -/
def circleConstantSpacePresheaf (K : TopCat.{0}) : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ (circleConstantSpaceDiagram p K)

/-- The strict diagram of the inclusion on the original site times the walking arrow. -/
def circleLoopConstantArrow (K : TopCat.{0}) :
    (WielandObj p)ᵒᵖ × ULift.{0} (Fin 2) ⥤ SSet.{0} :=
  (𝟭 (WielandObj p)ᵒᵖ).prod
    (show Monotone (ULift.down : ULift.{0} (Fin 2) → Fin 2) from fun _ _ h => h).functor ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ (circleLoopConstantSingular p K)).flip

/-- Both ends of the strict diagram consist of Kan complexes. -/
theorem circleLoopConstantArrow_kan (K : TopCat.{0})
    (a : (WielandObj p)ᵒᵖ × ULift.{0} (Fin 2)) :
    ((circleLoopConstantArrow p K).obj a).KanComplex := by
  rcases a with ⟨X, ⟨i⟩⟩
  fin_cases i
  · exact singularSet_kanComplex K
  · exact circleLoopSingularPresheaf_kan p K X

/-- The walking-arrow map is exactly the singular constant-map inclusion at each site object. -/
theorem circleLoopConstantArrow_map (K : TopCat.{0}) (X : (WielandObj p)ᵒᵖ) :
    (circleLoopConstantArrow p K).map (prodIntervalArrow X) =
      (circleLoopConstantSingular p K).app X := by
  change (circleLoopConstantSingular p K).app X ≫ 𝟙 _ = _
  simp

open MonoidalCategory in
/-- The natural inclusion gives an actual cylinder of diagrams into the Book's spaces. -/
def circleLoopConstantCylinder (K : TopCat.{0}) :
    ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op) ⊗ Δ[1] ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}.mapIso (nerveOpIso (WielandObj p)).symm).hom ▷ Δ[1] ≫
    strictKanArrowDiagram (circleLoopConstantArrow p K) (circleLoopConstantArrow_kan p K)

/-- The constant-map inclusion is an actual edge between the two printed presheaves. -/
def circleLoopConstantEdge (K : TopCat.{0}) :
    Edge (circleConstantSpacePresheaf p K) (circleLoopSpacePresheaf p K) := by
  refine diagramCylinderEdge (circleLoopConstantCylinder p K) ?_ ?_
  · rw [circleLoopConstantCylinder, SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
    rfl
  · rw [circleLoopConstantCylinder, SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
    rfl

variable {p}

/-- Strictly translation-invariant continuous maps descend uniquely along the
actual period reduction, for arbitrary topological target `K`. -/
theorem invariant_continuous_map_descends {m n : ℕ} (h : n ≤ m)
    {K : Type*} [TopologicalSpace K] (f : C(wielandCircle p m, K))
    (hinv : ∀ a : (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker,
      ∀ x, f (x + circleTranslation m a.val) = f x) :
    ∃! g : C(wielandCircle p n, K), ∀ x, g (circleProjection h x) = f x := by
  let π : C(wielandCircle p m, wielandCircle p n) :=
    ⟨circleProjection h, continuous_circleProjection h⟩
  have hπ : IsQuotientMap π := (circleProjection_isAddQuotientCoveringMap h).toIsQuotientMap
  have hf : Function.FactorsThrough f π := by
    intro x y he
    obtain ⟨a, ha, _⟩ := (circleProjection_eq_iff_exists_unique_kernelTranslation h x y).1 he
    rw [← ha, hinv]
  let g : C(wielandCircle p n, K) := hπ.lift f hf
  have hg (x : wielandCircle p m) : g (π x) = f x :=
    DFunLike.congr_fun (hπ.lift_comp f hf) x
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  ext y
  obtain ⟨x, rfl⟩ := circleProjection_surjective h y
  exact (hg' x).trans (hg x).symm

/-- On the original site, strict invariance under every finite kernel translation
is equivalent to unique descent along the canonical cover. -/
theorem circleLoopPresheafTop_descends_iff {m n : ℕ} (h : n ≤ m)
    (K : TopCat.{0}) (f : C(wielandCircle p m, K)) :
    (∀ a : (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker,
      (circleLoopPresheafTop p K).map (translate m a.val).op f = f) ↔
    ∃! g : C(wielandCircle p n, K), (circleLoopPresheafTop p K).map (proj h).op g = f := by
  constructor
  · intro hi
    have hinv (a : (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker)
        (x : wielandCircle p m) : f (x + circleTranslation m a.val) = f x := by
      have he := congrArg (fun q : C(wielandCircle p m, K) => q x) (hi a)
      rw [circleLoopPresheafTop_map_apply, circleProjection_refl, translate_zero_apply] at he
      exact he
    obtain ⟨g, hg, hu⟩ := invariant_continuous_map_descends h f hinv
    refine ⟨g, ?_, ?_⟩
    · refine ContinuousMap.ext (fun (x : wielandCircle p m) => ?_)
      change g (circleProjection h x + circleTranslation n ((proj h :
        (⟨m⟩ : WielandObj p) ⟶ ⟨n⟩).toFun 0)) = f x
      rw [proj_toFun, map_zero, map_zero, add_zero]
      exact hg x
    · intro g' hg'
      apply hu g'
      intro x
      have he := congrArg (fun q : C(wielandCircle p m, K) => q x) hg'
      rw [circleLoopPresheafTop_map_apply, proj_toFun, map_zero, map_zero, add_zero] at he
      exact he
  · rintro ⟨g, rfl, _⟩ a
    refine ContinuousMap.ext (fun (x : wielandCircle p m) => ?_)
    change g (circleProjection h (circleProjection (by rfl : m ≤ m) x +
      circleTranslation m ((translate m a.val).toFun 0)) +
      circleTranslation n ((proj h : (⟨m⟩ : WielandObj p) ⟶ ⟨n⟩).toFun 0)) =
        g (circleProjection h x + circleTranslation n ((proj h :
          (⟨m⟩ : WielandObj p) ⟶ ⟨n⟩).toFun 0))
    rw [circleProjection_refl, translate_zero_apply, kernel_translation_fixes_projection h a.val a.property]

end HigherToposTheory.WielandProfiniteSite
