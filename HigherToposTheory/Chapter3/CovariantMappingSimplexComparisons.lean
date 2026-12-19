module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexGluing
public import HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import LeanFormalizations.Quasicategories.CoherentRealizationReverseHoms
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFirstTransition
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalenceRestriction
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexInitialCylinder
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter4.NecklaceColimit
import all HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms
import all HigherToposTheory.Chapter4.NecklaceColimit
import HigherToposTheory.Chapter4.NecklaceMaps
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter2.LocallyCartesianCriterion
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import LeanFormalizations.Quasicategories.CovariantMappingSimplexMarkedEdgeCoordinates
import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# Covariant mapping simplex comparisons

For the covariant form of [HTT Proposition 3.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=201), a pointwise categorical
equivalence of diagrams preserves the quasi-equivalence conditions on the actual
comparison map. Induction on the base simplex reduces the comparison to
precomposition by the first marked transition on the source coherent Homs.
The comparison is automatic inside the initial fiber and tail, and the
coCartesian image of a marked edge induces an isomorphism on localized target
Homs into the tail. On the source, the actual marked-edge precomposition
localizes to that same enriched whiskering construction. The mixed-Hom theorem
then supplies its invertibility for every initial marked transition.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem zeroIso_inv_diagramMap {A B : Fin 1 ⥤ SSet.{u}} (η : A ⟶ B) :
    (covariantMappingSimplexZeroIso A).inv ≫ covariantMappingSimplexDiagramMap η =
      η.app 0 ≫ (covariantMappingSimplexZeroIso B).inv := by
  ext d x
  change (covariantMappingSimplexDiagramMap η).app d ((covariantMappingSimplexZeroIso A).inv.app d x) =
    (covariantMappingSimplexZeroIso B).inv.app d ((η.app 0).app d x)
  rw [covariantMappingSimplexZeroIso_inv_app, covariantMappingSimplexZeroIso_inv_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem vertexInclusion_diagramMap {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    (η : A ⟶ B) (i : Fin (n + 1)) :
    (covariantMappingSimplexVertexFiberIso A i).inv ≫ pullback.fst (covariantMappingSimplexProjection A)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ covariantMappingSimplexDiagramMap η =
    η.app i ≫ (covariantMappingSimplexVertexFiberIso B i).inv ≫ pullback.fst (covariantMappingSimplexProjection B)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) := by
  rw [← Category.assoc, covariantMappingSimplexVertexFiberIso_inv_fst,
    covariantMappingSimplexVertexFiberIso_inv_fst, Category.assoc, covariantMappingSimplexMap_diagramMap,
    ← Category.assoc, zeroIso_inv_diagramMap, Category.assoc]
  rfl

/-- Precomposing a comparison by a diagram transformation acts on its strict
vertex-fiber comparison by the original component of that transformation. -/
theorem covariantMappingSimplexFiberComparison_diagramMap {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : covariantMappingSimplex B ⟶ X}
    (hp : q ≫ p = covariantMappingSimplexProjection B) (η : A ⟶ B)
    (hp' : (covariantMappingSimplexDiagramMap η ≫ q) ≫ p = covariantMappingSimplexProjection A)
    (i : Fin (n + 1)) :
    covariantMappingSimplexFiberComparison A p (covariantMappingSimplexDiagramMap η ≫ q) hp' i =
      η.app i ≫ covariantMappingSimplexFiberComparison B p q hp i := by
  apply pullback.hom_ext
  · rw [Category.assoc, covariantMappingSimplexFiberComparison_fst,
      covariantMappingSimplexFiberComparison_fst]
    simpa only [Category.assoc] using congrArg (· ≫ q) (vertexInclusion_diagramMap η i)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An objectwise categorical equivalence of diagrams preserves the actual
marked-edge and vertex-fiber conditions when precomposed with a quasi-equivalence. -/
theorem covariantMappingSimplexQuasiEquivalence_diagramMap {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : covariantMappingSimplex B ⟶ X}
    (h : IsCovariantMappingSimplexQuasiEquivalence B p q)
    (η : A ⟶ B) (hη : ∀ i, categoricalEquivalences (η.app i)) :
    IsCovariantMappingSimplexQuasiEquivalence A p (covariantMappingSimplexDiagramMap η ≫ q) := by
  have hp' : (covariantMappingSimplexDiagramMap η ≫ q) ≫ p =
      covariantMappingSimplexProjection A := by
    rw [Category.assoc, h.overBase, covariantMappingSimplexDiagramMap_projection]
  refine ⟨h.cocartesian, hp', ?_, ?_⟩
  · intro e he
    rw [← Category.assoc]
    exact h.carriesMarked _ (covariantMappingSimplexDiagramMap_mem_markedEdges η he)
  · intro i
    rw [covariantMappingSimplexFiberComparison_diagramMap h.overBase η hp' i]
    exact categoricalEquivalences.comp_mem _ _ (hη i) (h.fiberwise i)

/-- The total-space categorical-equivalence test can be made on the actual
initial-edge cylinder attached to the tail. -/
theorem categoricalEquivalences_covariantMappingSimplexInitialEdgeComparison_iff
    {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) {X : SSet.{u}} (q : covariantMappingSimplex A ⟶ X) :
    categoricalEquivalences (covariantMappingSimplexInitialEdgeComparison A ≫ q) ↔
      categoricalEquivalences q := by
  have h := (innerAnodyneExtensions_covariantMappingSimplexInitialEdgeComparison A).categoricalEquivalence
  exact ⟨categoricalEquivalences.of_precomp _ _ h, categoricalEquivalences.comp_mem _ _ h⟩

/-- To verify a quasi-equivalence over a positive-dimensional simplex, it suffices
to verify the initial-edge comparison after making the first transition monic.
The replacement preserves the original total map by precomposition and
preserves the full quasi-equivalence datum. -/
theorem categoricalEquivalence_of_mono_initialEdgeComparisons {n : ℕ}
    {A : Fin (n + 2) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n + 1]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (check : ∀ (B : Fin (n + 2) ⥤ SSet.{u}) (r : covariantMappingSimplex B ⟶ X),
      Mono (B.map (homOfLE (Fin.zero_le (1 : Fin (n + 2))))) →
      IsCovariantMappingSimplexQuasiEquivalence B p r →
      categoricalEquivalences (covariantMappingSimplexInitialEdgeComparison B ≫ r)) :
    categoricalEquivalences q := by
  obtain ⟨B, η, hMono, hLift, _, hEquiv⟩ := exists_mono_firstTransition_covariantMappingSimplex A
  let r := covariantMappingSimplexDiagramMap η ≫ q
  have hr : IsCovariantMappingSimplexQuasiEquivalence B p r :=
    covariantMappingSimplexQuasiEquivalence_diagramMap h η
      (fun i => categoricalEquivalence_of_rlp_monomorphisms (hLift i))
  exact categoricalEquivalences.of_precomp _ _ hEquiv
    ((categoricalEquivalences_covariantMappingSimplexInitialEdgeComparison_iff B r).1
      (check B r hMono hr))

/-- The marked edges of the initial cylinder remain coCartesian under the
literal initial-edge comparison of a quasi-equivalence. -/
theorem isCocartesianEdge_covariantMappingSimplexInitialCylinder {n : ℕ}
    {A : Fin (n + 2) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n + 1]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (e : (Δ[1] : SSet.{u}) ⟶ A.obj 0 ⊗ Δ[1])
    (he : e ∈ (MarkedSSet.flat.obj (A.obj 0) ⊗ MarkedSSet.sharp.obj Δ[1]).marked) :
    LeanFormalizations.Quasicategories.IsCocartesianEdge p
      (e ≫ covariantMappingSimplexInitialCylinderMap A ≫
        covariantMappingSimplexInitialEdgeComparison A ≫ q) := by
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _))
  let F := MarkedSSet.flat.obj (A.obj 0) ◁ MarkedSSet.sharp.map j
  have hm : e ≫ (A.obj 0 ◁ j) ≫ covariantMappingSimplexInitialProductMap A ∈
      covariantMappingSimplexMarkedEdges A := by
    exact (F ≫ MarkedSSet.markedCovariantMappingSimplexInitialProductMap A).map_mem he
  rw [← Category.assoc (covariantMappingSimplexInitialCylinderMap A),
    covariantMappingSimplexInitialCylinderMap_comparison]
  simpa only [j, Category.assoc] using h.carriesMarked _ hm

/-- The strict vertex fibers detect essential surjectivity of a quasi-equivalence
on the original total spaces. -/
theorem isEssentiallySurjective_covariantMappingSimplexQuasiEquivalence {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    SimplicialMap.IsEssentiallySurjective q := by
  constructor
  intro y
  let z := HomotopyCategory.objEquiv y
  let i := stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) z)
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
  have hz : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X) ≫ p = v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, show v = stdSimplex.map _ from rfl,
      SSet.yonedaEquiv_map]
    exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
  let t : (Δ[0] : SSet.{u}) ⟶ pullback p v :=
    pullback.lift (SSet.const z) (𝟙 _) (by rw [hz, Category.id_comp])
  let f := covariantMappingSimplexFiberComparison A p q h.overBase i
  let _ : (mapHomotopyCategory f).IsEquivalence :=
    SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (h.fiberwise i))
  obtain ⟨x, ⟨e⟩⟩ := (Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f))
    (HomotopyCategory.mk (SSet.yonedaEquiv t))
  let j := (covariantMappingSimplexVertexFiberIso A i).inv ≫
    pullback.fst (covariantMappingSimplexProjection A) v
  refine ⟨(mapHomotopyCategory j).obj x, ⟨?_⟩⟩
  have w : j ≫ q = f ≫ pullback.fst p v := by
    rw [covariantMappingSimplexFiberComparison_fst]
    exact Category.assoc _ _ _
  have w' : (mapHomotopyCategory q).obj ((mapHomotopyCategory j).obj x) =
      (mapHomotopyCategory (pullback.fst p v)).obj ((mapHomotopyCategory f).obj x) := by
    have hComp : mapHomotopyCategory j ⋙ mapHomotopyCategory q =
        mapHomotopyCategory f ⋙ mapHomotopyCategory (pullback.fst p v) := by
      change (hoFunctor.map j ≫ hoFunctor.map q).toFunctor =
        (hoFunctor.map f ≫ hoFunctor.map (pullback.fst p v)).toFunctor
      rw [← Functor.map_comp, ← Functor.map_comp, w]
    exact congrArg (fun F => F.obj x) hComp
  have ht : (mapHomotopyCategory (pullback.fst p v)).obj
      (HomotopyCategory.mk (SSet.yonedaEquiv t)) = y := by
    change HomotopyCategory.mk ((pullback.fst p v).app (op ⦋0⦌) (SSet.yonedaEquiv t)) = y
    rw [← SSet.yonedaEquiv_comp, show t ≫ pullback.fst p v = SSet.const z from pullback.lift_fst ..,
      SSet.yonedaEquiv_const]
    exact HomotopyCategory.objEquiv.symm_apply_apply y
  exact eqToIso w' ≪≫ (mapHomotopyCategory (pullback.fst p v)).mapIso e ≪≫ eqToIso ht

open RightMappingComparison in
set_option backward.isDefEq.respectTransparency false in
/-- Essential surjectivity and all backward realized Homs are automatic for a
covariant mapping simplex quasi-equivalence. Thus the remaining test is the
weak homotopy equivalence of the actual realized Homs in nondecreasing order. -/
theorem categoricalEquivalences_covariantMappingSimplexQuasiEquivalence_iff_forwardHoms {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    categoricalEquivalences q ↔ ∀ (x y : (covariantMappingSimplex A) _⦋0⦌),
      stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) x) ≤
        stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) y) →
      simplicialGeometricWeakEquivalences
        (realizedHomMap coherentRealization coherentRealizationObjectsIso q
          (x := x) (y := y) rfl rfl) := by
  refine (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).symm.trans
    ((SimplicialMap.isGeometricEquivalence_iff q).trans ?_)
  rw [SimplicialMap.isFullyFaithful_iff toKanHomotopyCategory]
  refine ⟨fun H x y _ => (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (H.1 x y), fun H => ⟨?_, isEssentiallySurjective_covariantMappingSimplexQuasiEquivalence h⟩⟩
  intro x y
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  by_cases hxy : stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) x) ≤
      stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) y)
  · exact H x y hxy
  · have := CoherentWeight.isIso_realizedHom_map_of_projectedVertex_lt
      coherentRealizationStdSimplexIso coherentRealizationObjectsIso q h.overBase (x := x) (y := y)
      (lt_of_not_ge hxy)
    unfold realizedHomMap homMap
    exact MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _

/-- The total comparison is a categorical equivalence when the target projection
is an isomorphism. The literal fiber comparisons make the diagram objectwise
equivalent to the constant point diagram, whose mapping simplex is the base. -/
theorem categoricalEquivalence_covariantMappingSimplexQuasiEquivalence_of_isIso {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]} [IsIso p]
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    categoricalEquivalences q := by
  let V : SSet.{u} := Δ[0]
  let B := (Functor.const (Fin (n + 1))).obj V
  let η : A ⟶ B :=
    { app := fun i => stdSimplex.isTerminalObj₀.from (A.obj i)
      naturality := fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hη (i : Fin (n + 1)) : categoricalEquivalences (η.app i) := by
    let f := covariantMappingSimplexFiberComparison A p q h.overBase i
    let v : V ⟶ (Δ[n] : SSet.{u}) := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    let _ : IsIso (pullback.snd p v) := (IsPullback.of_hasPullback p v).isIso_snd_of_isIso
    have hf : f ≫ pullback.snd p v = η.app i := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hf]
    exact categoricalEquivalences.comp_mem _ _ (h.fiberwise i) (categoricalEquivalences.of_isIso _)
  have hBApp (d : SimplexCategoryᵒᵖ) : IsIso ((covariantMappingSimplexProjection B).app d) := by
    apply (isIso_iff_bijective _).2
    constructor
    · rintro ⟨f, x⟩ ⟨g, y⟩ h
      have hfg : f = g := stdSimplex.objEquiv.symm.injective h
      subst g
      exact congrArg (Sigma.mk f) (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    · intro z
      exact ⟨⟨stdSimplex.objEquiv z, stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)⟩,
        Equiv.symm_apply_apply _ _⟩
  have : IsIso (covariantMappingSimplexProjection B) := NatIso.isIso_of_isIso_app _
  apply categoricalEquivalences.of_postcomp q p (categoricalEquivalences.of_isIso _)
  rw [h.overBase, ← covariantMappingSimplexDiagramMap_projection η]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_covariantMappingSimplexDiagramMap η hη)
    (categoricalEquivalences.of_isIso _)

section TargetComposition

open EnrichedCategory

local notation "Geo" => SimplicialGeometricHomotopyCategory

/-- A Cartesian edge over an ordinal induces an isomorphism by postcomposition
on localized coherent Homs from any vertex over or below the edge's source. -/
theorem isIso_homotopyEnrichmentPostcompose_of_cartesianEdge_overSimplex {n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : IsCartesianEdge p f) (x : X _⦋0⦌)
    (hx : SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) 0 ≤ SSet.yonedaEquiv (f ≫ p) 0) :
    IsIso (eHomWhiskerLeft Geo
      (ForgetEnrichment.of Geo (SimplicialMap.homotopyEnrichmentVertex X x))
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge f))) := by
  let z : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have ht : SSet.yonedaEquiv (z ≫ p) 0 ≤
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) 0 := by
    rw [yonedaEquiv_δ_zero_comp]
    exact hx.trans (stdSimplex.monotone_apply (SSet.yonedaEquiv (f ≫ p)) (by decide : (0 : Fin 2) ≤ 1))
  let _ : IsIso (cartesianEdgeFiberSquareBottom p f z) :=
    isIso_of_isTerminal (isTerminalSimplicialOvercategoryFiberStdSimplex (f ≫ p) (z ≫ p) hx)
      (isTerminalSimplicialOvercategoryFiberStdSimplex (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p)
        (z ≫ p) ht) _
  have htop := (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff p f z).2
    (trivialKanFibrations_cartesianEdgeFiberComparison hf z)
  let _ : X.Quasicategory := quasicategory_of_innerFibration p
  apply (isIso_postWhisker_iff_intervalTop f x).2
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rwa [← trivialKanFibrations_eq_rlp_monomorphisms]

private theorem projectedOppositeVertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (a : X _⦋0⦌) :
    SSet.yonedaEquiv ((SSet.const (SSet.opObjEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ X.op) ≫
      SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋n⦌).hom) 0 =
      (p.app (op ⦋0⦌) a 0).rev := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rfl

/-- On the target of a covariant mapping simplex comparison, a coCartesian edge
acts invertibly on the localized coherent Homs into vertices after its target.
This is expressed by postcomposition in the actual coherent realization of
the simplicial opposite. -/
theorem isIso_opHomotopyEnrichmentPostcompose_of_cocartesianEdge_overSimplex {n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : HigherToposTheory.IsCocartesianEdge p f) (x : X _⦋0⦌)
    (hx : p.app (op ⦋0⦌) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) 0 ≤
      p.app (op ⦋0⦌) x 0) :
    IsIso (eHomWhiskerLeft Geo
      (ForgetEnrichment.of Geo (SimplicialMap.homotopyEnrichmentVertex X.op (SSet.opObjEquiv.symm x)))
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f)))) := by
  let P := SSet.opFunctor.map p
  let e := (stdSimplex.opIso.{u} ⦋n⦌).hom
  have hP : InnerFibration P := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  let _ : InnerFibration (P ≫ e) := (innerFibration_iff _).2
    (innerFibrations.comp_mem _ _ (mem_innerFibrations P) (innerFibrations.of_isIso e))
  have hOp : HigherToposTheory.IsCartesianEdge P (opEdgeMap f) := hf
  have hComp : HigherToposTheory.IsCartesianEdge (P ≫ e) (opEdgeMap f) :=
    isCartesianEdge_comp P e _ hOp (isCartesianEdge_of_isIso e _)
  apply isIso_homotopyEnrichmentPostcompose_of_cartesianEdge_overSimplex (P ≫ e)
    (opEdgeMap f) hComp
  rw [projectedOppositeVertex, ← yonedaEquiv_δ_one_comp,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)) (opEdgeMap f), opEdgeMap_endpoint,
    show (1 : Fin 2).rev = 0 from rfl, stdSimplex.δ_zero_eq_const, SSet.const_comp,
    opVertexMap, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc, projectedOppositeVertex]
  exact Fin.rev_le_rev.mpr hx


open RightMappingComparison

local notation "R" => coherentRealization
local notation "vv" => coherentRealizationObjectsIso
local notation "opCR" => NativeCoherentOpposite.coherentRealizationOpIso

set_option backward.isDefEq.respectTransparency false in
/-- The coherent-realization opposite comparison reverses the original vertex labels. -/
theorem coherentRealizationOpIso_hom_vertex {X : SSet.{u}} (x : X _⦋0⦌) :
    ((opCR).hom.app X).obj (vertex R vv (SSet.opObjEquiv.symm x)) =
      Opposite.op (vertex R vv x) := by
  let P : SSet.{u} := Δ[0]
  let k : P ⟶ X := SSet.const x
  let z : P _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let w := vertex R vv (SSet.opObjEquiv.symm z)
  have hz : k.app (op ⦋0⦌) z = x := SSet.yonedaEquiv_const x
  have hzop : (SSet.opFunctor.map k).app (op ⦋0⦌) (SSet.opObjEquiv.symm z) =
      SSet.opObjEquiv.symm x := by
    change SSet.opObjEquiv.symm (k.app (op ⦋0⦌) z) = _
    rw [hz]
  have h := (opCR).hom.naturality k
  change (R).map (SSet.opFunctor.map k) ≫ (opCR).hom.app X =
      (opCR).hom.app P ≫ NativeCoherentOpposite.enrichedOp.map ((R).map k) at h
  have hobj := congrArg (fun F : (R).obj P.op ⟶ NativeCoherentOpposite.O ((R).obj X) => F.obj w) h
  change ((opCR).hom.app X).obj (((R).map (SSet.opFunctor.map k)).obj w) =
      (NativeCoherentOpposite.enrichedOp.map ((R).map k)).obj (((opCR).hom.app P).obj w) at hobj
  have hP : (((opCR).hom.app P).obj w).unop = vertex R vv z := by
    obtain ⟨b, hb⟩ := coherentRealization_vertex_surjective P
      (((opCR).hom.app P).obj w).unop
    rw [← hb, show b = z from stdSimplex.objEquiv.injective (Subsingleton.elim _ _)]
  rw [show w = vertex R vv (SSet.opObjEquiv.symm z) from rfl, vertex_map, hzop] at hobj
  change _ = Opposite.op (((R).map k).obj (((opCR).hom.app P).obj w).unop) at hobj
  rw [hP, vertex_map, hz] at hobj
  exact hobj

/-- The opposite comparison identifies the actual coherent Hom between the
opposite vertices with the original Hom in reverse order. -/
def coherentRealizationOpHomIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    realizedHom R vv (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ≅ realizedHom R vv x y :=
  @asIso _ _ _ _
    (homMap ((opCR).hom.app X)
      (coherentRealizationOpIso_hom_vertex y) (coherentRealizationOpIso_hom_vertex x))
    (CoherentWeight.isIso_homMap_iso ((opCR).app X)
      (coherentRealizationOpIso_hom_vertex y) (coherentRealizationOpIso_hom_vertex x))

set_option backward.isDefEq.respectTransparency false in
/-- Maps of simplicial sets act on the same realized Homs under the opposite comparison. -/
@[reassoc]
theorem coherentRealizationOpHomIso_natural {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    realizedHomMap R vv (SSet.opFunctor.map f)
      (x := SSet.opObjEquiv.symm y) (y := SSet.opObjEquiv.symm x) rfl rfl ≫
      (coherentRealizationOpHomIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
    (coherentRealizationOpHomIso x y).hom ≫
      realizedHomMap R vv f (x := x) (y := y) rfl rfl := by
  let G := NativeCoherentOpposite.enrichedOp
  let a := vertex R vv (SSet.opObjEquiv.symm y)
  let b := vertex R vv (SSet.opObjEquiv.symm x)
  have w : (R).map (SSet.opFunctor.map f) ≫ (opCR).hom.app Y = (opCR).hom.app X ≫ G.map ((R).map f) :=
    (opCR).hom.naturality f
  let c := Opposite.op (vertex R vv (f.app (op ⦋0⦌) y))
  let d := Opposite.op (vertex R vv (f.app (op ⦋0⦌) x))
  have hc : ((R).map (SSet.opFunctor.map f) ≫ (opCR).hom.app Y).obj a = c :=
    (congrArg ((opCR).hom.app Y).obj (vertex_map R vv (SSet.opFunctor.map f)
      (SSet.opObjEquiv.symm y))).trans (coherentRealizationOpIso_hom_vertex _)
  have hd : ((R).map (SSet.opFunctor.map f) ≫ (opCR).hom.app Y).obj b = d :=
    (congrArg ((opCR).hom.app Y).obj (vertex_map R vv (SSet.opFunctor.map f)
      (SSet.opObjEquiv.symm x))).trans (coherentRealizationOpIso_hom_vertex _)
  have hdiag (s : X _⦋0⦌) :
      (G.map ((R).map f)).obj (Opposite.op (vertex R vv s)) =
        Opposite.op (vertex R vv (f.app (op ⦋0⦌) s)) :=
    congrArg Opposite.op (vertex_map R vv f s)
  let vy := vertex_map R vv (SSet.opFunctor.map f) (SSet.opObjEquiv.symm y)
  let vx := vertex_map R vv (SSet.opFunctor.map f) (SSet.opObjEquiv.symm x)
  let fy := coherentRealizationOpIso_hom_vertex (f.app (op ⦋0⦌) y)
  let fx := coherentRealizationOpIso_hom_vertex (f.app (op ⦋0⦌) x)
  let ey := coherentRealizationOpIso_hom_vertex y
  let ex := coherentRealizationOpIso_hom_vertex x
  change homMap ((R).map (SSet.opFunctor.map f)) vy vx ≫ homMap ((opCR).hom.app Y) fy fx =
    homMap ((opCR).hom.app X) ey ex ≫ realizedHomMap R vv f rfl rfl
  have hlast : realizedHomMap R vv f (x := x) (y := y) rfl rfl =
      homMap (G.map ((R).map f)) (hdiag y) (hdiag x) := rfl
  rw [hlast, homMap_comp rfl vy vx fy fx hc hd, homMap_comp w.symm ey ex (hdiag y) (hdiag x) hc hd]
  rfl

local notation "hC" => SimplicialMap.homotopyEnrichment
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

open Functor.LaxMonoidal BraidedCategory

set_option backward.isDefEq.respectTransparency false in
private def transportOpposite (C : Type u) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u}
      (TransportEnrichment toSimplicialGeometricHomotopyCategory.{u} Cᵒᵖ)
      (TransportEnrichment toSimplicialGeometricHomotopyCategory.{u} C)ᵒᵖ where
  obj x := x
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    rw [eComp_op_eq]
    let F := toSimplicialGeometricHomotopyCategory.{u}
    change μ F _ _ ≫ F.map (eComp (C := Cᵒᵖ) SSet.{u} x y z) =
      (β_ _ _).hom ≫ μ F _ _ ≫ F.map (eComp SSet.{u} z.unop y.unop x.unop)
    rw [eComp_op_eq, Functor.map_comp]
    let A := (y.unop ⟶[SSet.{u}] x.unop)
    let B := (z.unop ⟶[SSet.{u}] y.unop)
    change μ F A B ≫ F.map (β_ A B).hom ≫ _ = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A ≫ _
    rw [Functor.LaxBraided.braided_assoc]

set_option backward.isDefEq.respectTransparency false in
private def homotopyEnrichmentOpFunctor (X : SSet.{u}) :
    EnrichedFunctor Geo (hC X.op) (hC X)ᵒᵖ :=
  (simplicialGeometricHomotopyFunctor ((opCR).hom.app X)).comp Geo
    (transportOpposite ((R).obj X))

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentOpFunctor_vertex {X : SSet.{u}} (x : X _⦋0⦌) :
    (homotopyEnrichmentOpFunctor X).obj (vtx X.op (SSet.opObjEquiv.symm x)) =
      Opposite.op (vtx X x) :=
  coherentRealizationOpIso_hom_vertex x

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentOpFunctor_homMap {X : SSet.{u}} (x y : X _⦋0⦌) :
    normalizedHMap (homotopyEnrichmentOpFunctor X)
      (homotopyEnrichmentOpFunctor_vertex y) (homotopyEnrichmentOpFunctor_vertex x) =
    (toSimplicialGeometricHomotopyCategory.{u}).map (coherentRealizationOpHomIso x y).hom := by
  unfold normalizedHMap coherentRealizationOpHomIso homMap homotopyEnrichmentOpFunctor
  change ((toSimplicialGeometricHomotopyCategory.{u}).map ((opCR).hom.app X |>.map
      (vertex R vv (SSet.opObjEquiv.symm y)) (vertex R vv (SSet.opObjEquiv.symm x))) ≫ 𝟙 _) ≫ _ =
    (toSimplicialGeometricHomotopyCategory.{u}).map (_ ≫ _)
  rw [Functor.map_comp, eqToHom_map, Category.comp_id]

private theorem postWhisker_op_eq_preWhisker {C : Type u}
    [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} C]
    {x y z : C} (e : 𝟙_ Geo ⟶ x ⟶[Geo] y) :
    eHomWhiskerLeft Geo (ForgetEnrichment.of Geo (Opposite.op z))
      (ForgetEnrichment.homOf Geo (X := Opposite.op y) (Y := Opposite.op x) e) =
    eHomWhiskerRight Geo (ForgetEnrichment.homOf Geo e) (ForgetEnrichment.of Geo z) := by
  change (ρ_ _).inv ≫ _ ◁ e ≫ eComp Geo (Opposite.op z : Cᵒᵖ) (Opposite.op y) (Opposite.op x) =
    (λ_ _).inv ≫ e ▷ _ ≫ eComp Geo x y z
  rw [eComp_op_eq]
  let A := (y ⟶[Geo] z)
  let B := (x ⟶[Geo] y)
  change (ρ_ A).inv ≫ A ◁ e ≫ (β_ A B).hom ≫ _ = (λ_ A).inv ≫ e ▷ A ≫ _
  rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc]

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

private theorem oppositeIntervalVertex (i : Fin 2) :
    (stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌) (iv i) = SSet.opObjEquiv.symm (iv i.rev) := by
  apply SSet.opObjEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  rw [SSet.stdSimplex.opIso_inv_app_hom_apply, SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  rfl

private theorem oppositeEdgeVertex {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    (opEdgeMap f).app (op ⦋0⦌) (iv i) =
      SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (iv i.rev)) := by
  rw [opEdgeMap, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [oppositeIntervalVertex]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentEdge_op {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    hEdgePoint (opEdgeMap f) (oppositeEdgeVertex f 0) (oppositeEdgeVertex f 1) ≫
      (toSimplicialGeometricHomotopyCategory.{u}).map (coherentRealizationOpHomIso (f.app (op ⦋0⦌) (iv 0))
        (f.app (op ⦋0⦌) (iv 1))).hom =
      SimplicialMap.homotopyEnrichmentEdge f := by
  let t := (stdSimplex.opIso.{u} ⦋1⦌).inv
  have hop := hEdgePoint_comp t (SSet.opFunctor.map f) (opEdgeMap f) rfl
    (oppositeIntervalVertex 0) (oppositeIntervalVertex 1) rfl rfl
      (oppositeEdgeVertex f 0) (oppositeEdgeVertex f 1)
  rw [← hop, Category.assoc]
  have hn := congrArg (toSimplicialGeometricHomotopyCategory.{u}).map (coherentRealizationOpHomIso_natural f (iv 0) (iv 1))
  simp only [Functor.map_comp] at hn
  rw [hn, ← Category.assoc]
  exact (SimplicialMap.homotopyEnrichmentEdge_eq f _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentPostcompose_opEdge_isIso_iff {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsIso (eHomWhiskerLeft Geo
      (ForgetEnrichment.of Geo (vtx X.op (SSet.opObjEquiv.symm z)))
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f)))) ↔
    IsIso (eHomWhiskerRight Geo
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of Geo (vtx X z))) := by
  let x := f.app (op ⦋0⦌) (iv 0)
  let y := f.app (op ⦋0⦌) (iv 1)
  let g := hEdgePoint (opEdgeMap f) (oppositeEdgeVertex f 0) (oppositeEdgeVertex f 1)
  have h :=
    normalizedHMap_post (homotopyEnrichmentOpFunctor X)
      (homotopyEnrichmentOpFunctor_vertex z) (homotopyEnrichmentOpFunctor_vertex y)
      (homotopyEnrichmentOpFunctor_vertex x) g
  rw [homotopyEnrichmentOpFunctor_homMap, homotopyEnrichmentOpFunctor_homMap,
    homotopyEnrichmentOpFunctor_homMap] at h
  have he : g ≫ (toSimplicialGeometricHomotopyCategory.{u}).map (coherentRealizationOpHomIso x y).hom =
      SimplicialMap.homotopyEnrichmentEdge f := homotopyEnrichmentEdge_op f
  rw [he, postWhisker_op_eq_preWhisker] at h
  have hLeft : IsIso (postWhisker (a := SSet.opObjEquiv.symm z) g) ↔
      IsIso (eHomWhiskerLeft Geo
        (ForgetEnrichment.of Geo (vtx X.op (SSet.opObjEquiv.symm z)))
        (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f)))) := by
    have hChange {a b : X.op _⦋0⦌}
        (ha : (opEdgeMap f).app (op ⦋0⦌) (iv 0) = a)
        (hb : (opEdgeMap f).app (op ⦋0⦌) (iv 1) = b) :
        IsIso (postWhisker (a := SSet.opObjEquiv.symm z) (hEdgePoint (opEdgeMap f) ha hb)) ↔
          IsIso (postWhisker (a := SSet.opObjEquiv.symm z)
            (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f))) := by
      subst a b
      rfl
    exact hChange (oppositeEdgeVertex f 0) (oppositeEdgeVertex f 1)
  rw [← hLeft, ← isIso_comp_right_iff _ ((toSimplicialGeometricHomotopyCategory.{u}).map
    (coherentRealizationOpHomIso x z).hom)]
  unfold postWhisker
  rw [h, isIso_comp_left_iff]

/-- A coCartesian edge over a standard simplex induces an isomorphism by
precomposition on localized coherent Homs into any vertex over or after its target. -/
theorem isIso_homotopyEnrichmentPrecompose_of_cocartesianEdge_overSimplex {n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : HigherToposTheory.IsCocartesianEdge p f) (z : X _⦋0⦌)
    (hz : p.app (op ⦋0⦌) (f.app (op ⦋0⦌) (iv 1)) 0 ≤ p.app (op ⦋0⦌) z 0) :
    IsIso (eHomWhiskerRight Geo
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of Geo (vtx X z))) :=
  (homotopyEnrichmentPostcompose_opEdge_isIso_iff f z).1
    (isIso_opHomotopyEnrichmentPostcompose_of_cocartesianEdge_overSimplex p f hf z hz)

end TargetComposition

section ConvexFace

open RightMappingComparison

local notation "ρ" => realizedHomMap coherentRealization coherentRealizationVerticesIso
local notation "𝓒" => realizedHom coherentRealization coherentRealizationVerticesIso

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_realizedHomMap_of_mono_of_necklace_factors {A X : SSet.{u}}
    (i : A ⟶ X) [Mono i] (a b : A _⦋0⦌)
    (hf : ∀ T : ShapedOver necklaceShape ⟨X, i.app (op ⦋0⦌) a, i.app (op ⦋0⦌) b⟩,
      ∃ l : (necklaceShape T.shape).toSSet ⟶ A, l ≫ i = T.arrow.hom) :
    IsIso (ρ i (x := a) (y := b) rfl rfl) := by
  let x := i.app (op ⦋0⦌) a
  let y := i.app (op ⦋0⦌) b
  let lift (T : ShapedOver necklaceShape ⟨X, x, y⟩) := (hf T).choose
  have fac (T : ShapedOver necklaceShape ⟨X, x, y⟩) : lift T ≫ i = T.arrow.hom :=
    (hf T).choose_spec
  have hi : Function.Injective (i.app (op ⦋0⦌)) := by
    have : Mono (i.app (op ⦋0⦌)) := inferInstance
    exact (mono_iff_injective _).1 inferInstance
  have ha (T : ShapedOver necklaceShape ⟨X, x, y⟩) :
      (lift T).app (op ⦋0⦌) (necklaceShape T.shape).src = a :=
    hi ((congrArg (fun f => f.app (op ⦋0⦌) (necklaceShape T.shape).src) (fac T)).trans T.arrow.map_src)
  have hb (T : ShapedOver necklaceShape ⟨X, x, y⟩) :
      (lift T).app (op ⦋0⦌) (necklaceShape T.shape).tgt = b :=
    hi ((congrArg (fun f => f.app (op ⦋0⦌) (necklaceShape T.shape).tgt) (fac T)).trans T.arrow.map_tgt)
  let c : Cocone (necklaceHomDiagram X x y) :=
    { pt := 𝓒 a b
      ι :=
        { app T := ρ (lift T) (ha T) (hb T)
          naturality U V f := by
            have eq : f.hom.left.hom ≫ lift V = lift U := by
              apply (cancel_mono i).1
              rw [Category.assoc, fac, fac]
              exact congrArg DoublyPointedSSet.Hom.hom (ShapedOver.w f)
            exact (realizedHomMap_comp coherentRealization coherentRealizationVerticesIso eq
              f.hom.left.map_src f.hom.left.map_tgt (ha V) (hb V) (ha U) (hb U)).trans
                (Category.comp_id _).symm } }
  let d := (isColimitNecklaceHomCocone X x y).desc c
  let m := ρ i (x := a) (y := b) rfl rfl
  have hdesc (T : ShapedOver necklaceShape ⟨X, x, y⟩) :
      ρ T.arrow.hom T.arrow.map_src T.arrow.map_tgt ≫ d = ρ (lift T) (ha T) (hb T) :=
    (isColimitNecklaceHomCocone X x y).fac c T
  refine ⟨⟨d, ?_, ?_⟩⟩
  · apply (isColimitNecklaceHomCocone A a b).hom_ext
    intro T
    let T' := (necklacePushforward i a b).obj T
    have heq : T.arrow.hom ≫ i = T'.arrow.hom := rfl
    have hLift : lift T' = T.arrow.hom := (cancel_mono i).1 ((fac T').trans heq.symm)
    change ρ T.arrow.hom T.arrow.map_src T.arrow.map_tgt ≫ m ≫ d =
      ρ T.arrow.hom T.arrow.map_src T.arrow.map_tgt ≫ 𝟙 _
    rw [← Category.assoc, show ρ T.arrow.hom T.arrow.map_src T.arrow.map_tgt ≫ m =
      ρ T'.arrow.hom T'.arrow.map_src T'.arrow.map_tgt from
        realizedHomMap_comp coherentRealization coherentRealizationVerticesIso heq
          T.arrow.map_src T.arrow.map_tgt rfl rfl T'.arrow.map_src T'.arrow.map_tgt,
      hdesc, Category.comp_id]
    exact homMap_congr (congrArg coherentRealization.map hLift) _ _ _ _
  · apply (isColimitNecklaceHomCocone X x y).hom_ext
    intro T
    change ρ T.arrow.hom T.arrow.map_src T.arrow.map_tgt ≫ d ≫ m =
      ρ T.arrow.hom T.arrow.map_src T.arrow.map_tgt ≫ 𝟙 _
    rw [← Category.assoc, hdesc, Category.comp_id]
    exact realizedHomMap_comp coherentRealization coherentRealizationVerticesIso (fac T)
      (ha T) (hb T) rfl rfl T.arrow.map_src T.arrow.map_tgt

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a face on an order-convex set of vertices preserves the actual
coherent Homs between the pulled-back vertices. -/
theorem isIso_realizedHomMap_pullback_fst_of_ordConnected_face {X B : SSet.{u}} {n : ℕ}
    (p : X ⟶ Δ[n]) (f : B ⟶ Δ[n]) [Mono f] {J : Finset (Fin (n + 1))}
    (hface : Subcomplex.range f = stdSimplex.face J) (hconv : Set.OrdConnected (J : Set (Fin (n + 1))))
    (a b : (pullback p f) _⦋0⦌) :
    IsIso (ρ (pullback.fst p f) (x := a) (y := b) rfl rfl) := by
  let i := pullback.fst p f
  apply isIso_realizedHomMap_of_mono_of_necklace_factors i a b
  intro T
  let g := T.arrow.hom ≫ p
  have vertex_mem (v : (pullback p f) _⦋0⦌) :
      SSet.stdSimplex.obj₀Equiv ((i ≫ p).app (op ⦋0⦌) v) ∈ J := by
    have hv : (i ≫ p).app (op ⦋0⦌) v ∈ (SSet.Subcomplex.range f).obj (op ⦋0⦌) :=
      ⟨(pullback.snd p f).app (op ⦋0⦌) v,
        congrArg (fun k => k.app (op ⦋0⦌) v) (pullback.condition (f := p) (g := f)).symm⟩
    rw [hface] at hv
    exact (SSet.stdSimplex.mem_face_iff _ _).1 hv 0
  have hsrc : stdSimplex.obj₀Equiv (g.app _ (necklaceShape T.shape).src) ∈ J := by
    change stdSimplex.obj₀Equiv (p.app _ (T.arrow.hom.app _ _)) ∈ J
    rw [T.arrow.map_src]
    exact vertex_mem a
  have htgt : stdSimplex.obj₀Equiv (g.app _ (necklaceShape T.shape).tgt) ∈ J := by
    change stdSimplex.obj₀Equiv (p.app _ (T.arrow.hom.app _ _)) ∈ J
    rw [T.arrow.map_tgt]
    exact vertex_mem b
  have hg : Subcomplex.range g ≤ Subcomplex.range f := by
    rw [hface]
    rintro ⟨⟨d⟩⟩ _ ⟨v, rfl⟩
    apply (SSet.stdSimplex.mem_face_iff _ _).2
    intro j
    exact hconv.out hsrc htgt (necklace_app_apply_le_and_le g v j)
  let gf := Subcomplex.lift g hg ≫ inv (Subcomplex.toRange f)
  have hgf : gf ≫ f = g := calc
    gf ≫ f = gf ≫ Subcomplex.toRange f ≫ (Subcomplex.range f).ι := rfl
    _ = g := by
      dsimp only [gf]
      rw [Category.assoc, IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]
  exact ⟨pullback.lift T.arrow.hom gf hgf.symm, pullback.lift_fst _ _ _⟩

private theorem ordConnected_posVertices (n : ℕ) :
    Set.OrdConnected (({0}ᶜ : Finset (Fin (n + 2))) : Set (Fin (n + 2))) := by
  refine ⟨?_⟩
  intro l hl r hr t ht
  simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_singleton] at hl ⊢
  exact Fin.pos_iff_ne_zero.1 ((Fin.pos_iff_ne_zero.2 hl).trans_le ht.1)

/-- The actual tail inclusion over the first coface is an isomorphism on all coherent Homs. -/
theorem isIso_realizedHomMap_pullback_fst_firstCoface {X : SSet.{u}} {n : ℕ}
    (p : X ⟶ Δ[n + 1]) (a b : (pullback p (stdSimplex.δ 0)) _⦋0⦌) :
    IsIso (ρ (pullback.fst p (stdSimplex.δ 0)) (x := a) (y := b) rfl rfl) := by
  exact isIso_realizedHomMap_pullback_fst_of_ordConnected_face p (stdSimplex.δ 0)
    (stdSimplex.range_δ _) (ordConnected_posVertices n) a b

private theorem range_stdSimplex_const {n : ℕ} (j : Fin (n + 1)) :
    Subcomplex.range (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) =
      stdSimplex.face {j} := by
  ext ⟨⟨d⟩⟩ x
  change x ∈ Set.range _ ↔ x ∈ (stdSimplex.face {j}).obj (op ⦋d⦌)
  rw [stdSimplex.mem_face_iff]
  constructor
  · rintro ⟨v, rfl⟩ k
    exact Finset.mem_singleton.mpr rfl
  · intro hx
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0), ?_⟩
    apply stdSimplex.ext
    intro k
    exact (Finset.mem_singleton.mp (hx k)).symm

/-- The inclusion of an actual vertex fiber is an isomorphism on all coherent Homs. -/
theorem isIso_realizedHomMap_pullback_fst_vertex {X : SSet.{u}} {n : ℕ}
    (p : X ⟶ Δ[n]) (j : Fin (n + 1))
    (a b : (pullback p (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])) _⦋0⦌) :
    IsIso (ρ (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n]))
      (x := a) (y := b) rfl rfl) := by
  let f : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm j)
  have : Mono f := by
    rw [NatTrans.mono_iff_mono_app]
    intro ⟨⟨d⟩⟩
    apply (mono_iff_injective _).2
    intro x y _
    exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  apply isIso_realizedHomMap_pullback_fst_of_ordConnected_face p f (range_stdSimplex_const j)
  simpa only [Finset.coe_singleton] using (Set.ordConnected_singleton (a := j))

end ConvexFace

section Induction

open EnrichedCategory RightMappingComparison Functor.LaxMonoidal
open CovariantMappingSimplexMixedHoms

local notation "L" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentEdge_eq_realizedEdge {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    SimplicialMap.homotopyEnrichmentEdge f =
      ε (L) ≫ (L).map (realizedEdge f) := by
  rw [SimplicialMap.homotopyEnrichmentEdge_eq f (ε (L) ≫ (L).map intervalPoint),
    Category.assoc, ← Functor.map_comp, realizedEdge]

set_option backward.isDefEq.respectTransparency false in
/-- Localization of the actual coherent-Hom precomposition map is whiskering
by the image of the same edge in the geometric homotopy enrichment. -/
theorem map_edgePrecomp_eq_eHomWhiskerRight {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    (L).map (edgePrecomp f z) =
      eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of H (vtx X z)) := by
  let M := realizedHom coherentRealization coherentRealizationVerticesIso (edgeVertex f 1) z
  have hunit : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit M) (𝟙 M) =
      (λ_ M).inv := by
    rw [← cancel_mono (λ_ M).hom]
    simp
  have hcomp : edgePrecomp f z =
      (λ_ M).inv ≫ realizedEdge f ▷ M ≫ eComp SSet.{u} _ _ _ := by
    rw [edgePrecomp_eq, ← CartesianMonoidalCategory.lift_whiskerRight_assoc, hunit]
  rw [hcomp, homotopyEnrichmentEdge_eq_realizedEdge]
  change (L).map ((λ_ M).inv ≫ realizedEdge f ▷ M ≫ eComp SSet.{u} _ _ _) =
    (λ_ ((L).obj M)).inv ≫ (ε (L) ≫ (L).map (realizedEdge f)) ▷ (L).obj M ≫
      μ (L) _ M ≫ (L).map (eComp SSet.{u} _ _ _)
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv_assoc,
    comp_whiskerRight_assoc, μ_natural_left_assoc]

private theorem isIso_hMap_of_isIso_hMap_rfl {A B : SSet.{u}} (f : A ⟶ B)
    {a b : A _⦋0⦌} {x y : B _⦋0⦌}
    (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y)
    (h : IsIso (hMap f (a := a) (b := b) rfl rfl)) : IsIso (hMap f hx hy) := by
  subst x y
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_hMap_comparisonRestriction {n m : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (hq : q ≫ p = covariantMappingSimplexProjection A)
    (g : ⦋m⦌ ⟶ ⦋n⦌) [Mono (stdSimplex.{u}.map g)] {J : Finset (Fin (n + 1))}
    (hface : Subcomplex.range (stdSimplex.{u}.map g) = stdSimplex.face J)
    (hconv : Set.OrdConnected (J : Set (Fin (n + 1))))
    (hr : categoricalEquivalences (covariantMappingSimplexComparisonRestriction A p q hq g))
    (a b : (covariantMappingSimplex (g.toOrderHom.toFunctor ⋙ A)) _⦋0⦌) :
    IsIso (hMap q (a := (covariantMappingSimplexMap A g).app (op ⦋0⦌) a)
      (b := (covariantMappingSimplexMap A g).app (op ⦋0⦌) b) rfl rfl) := by
  let f := stdSimplex.{u}.map g
  let e := (isPullback_covariantMappingSimplexMap A g).isoPullback
  let j := covariantMappingSimplexMap A g
  let r := covariantMappingSimplexComparisonRestriction A p q hq g
  let π := pullback.fst p f
  let ι := pullback.fst (covariantMappingSimplexProjection A) f
  have hι : e.hom ≫ ι = j := (isPullback_covariantMappingSimplexMap A g).isoPullback_hom_fst
  let ha := congrArg (fun k => k.app (op ⦋0⦌) a) hι
  let hb := congrArg (fun k => k.app (op ⦋0⦌) b) hι
  have w₁ := hMap_comp e.hom ι j hι (a := a) (b := b) rfl rfl ha hb rfl rfl
  have hIsoA := isIso_realizedHomMap_pullback_fst_of_ordConnected_face
    (covariantMappingSimplexProjection A) f hface hconv (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)
  have : IsIso (hMap ι ha hb) := isIso_hMap_of_isIso_hMap_rfl ι ha hb ((L).map_isIso _)
  have hIsoE := isIso_realizedHomMap_of_isIso e.hom rfl rfl (x := a) (y := b)
  have : IsIso (hMap e.hom (a := a) (b := b) rfl rfl) := (L).map_isIso _
  have hIsoJ : IsIso (hMap j (a := a) (b := b) rfl rfl) := by
    rw [← w₁]
    infer_instance
  have hIsoR : IsIso (hMap r (a := a) (b := b) rfl rfl) := by
    have : IsIso ((SimplicialMap.homotopyEnrichedFunctor r).map (vtx _ a) (vtx _ b)) :=
      ((SimplicialMap.isGeometricEquivalence_iff r).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences r).2 hr)).1 (vtx _ a) (vtx _ b)
    rw [hMap_eq_normalized]
    unfold normalizedHMap
    infer_instance
  have hIsoB := isIso_realizedHomMap_pullback_fst_of_ordConnected_face p f hface hconv
    (r.app (op ⦋0⦌) a) (r.app (op ⦋0⦌) b)
  have w : r ≫ π = j ≫ q := covariantMappingSimplexComparisonRestriction_fst A p q hq g
  let wa := congrArg (fun k => k.app (op ⦋0⦌) a) w
  let wb := congrArg (fun k => k.app (op ⦋0⦌) b) w
  have : IsIso (hMap π wa wb) := isIso_hMap_of_isIso_hMap_rfl π wa wb ((L).map_isIso _)
  have w₂ := hMap_comp r π (j ≫ q) w (a := a) (b := b) rfl rfl wa wb rfl rfl
  have w₃ := hMap_comp j q (j ≫ q) rfl (a := a) (b := b) rfl rfl rfl rfl rfl rfl
  have : IsIso (hMap j (a := a) (b := b) rfl rfl ≫ hMap q rfl rfl) := by
    rw [w₃, ← w₂]
    infer_instance
  exact IsIso.of_isIso_comp_left (hMap j (a := a) (b := b) rfl rfl) _

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_hMap_of_marked_composition {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (hq : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (f : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A)
    (hf : f ∈ covariantMappingSimplexMarkedEdges A) (z : (covariantMappingSimplex A) _⦋0⦌)
    (hz : p.app (op ⦋0⦌) ((f ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) 0 ≤
      p.app (op ⦋0⦌) (q.app (op ⦋0⦌) z) 0)
    (hpre : IsIso (preWhisker (b := z) (SimplicialMap.homotopyEnrichmentEdge f)))
    (htail : IsIso (hMap q (a := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      (b := z) rfl rfl)) :
    IsIso (hMap q (a := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (b := z) rfl rfl) := by
  let a := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let b := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let ev := SimplicialMap.homotopyEnrichmentEdge f
  have hc : HigherToposTheory.IsCocartesianEdge p (f ≫ q) :=
    (isCocartesianEdge_iff_shared _ _).2 (hq.carriesMarked f hf)
  let : InnerFibration p := (innerFibration_iff _).2 hq.cocartesian.1
  have htarget : IsIso (preWhisker (b := q.app (op ⦋0⦌) z)
    (SimplicialMap.homotopyEnrichmentEdge (f ≫ q))) :=
    isIso_homotopyEnrichmentPrecompose_of_cocartesianEdge_overSimplex p (f ≫ q) hc
      (q.app (op ⦋0⦌) z) hz
  have w := hMap_pre q (a := a) (b := b) (c := z) rfl rfl rfl ev
  have wx : ev ≫ hMap q (a := a) (b := b) rfl rfl = SimplicialMap.homotopyEnrichmentEdge (f ≫ q) :=
    hEdgePoint_comp f q (f ≫ q) rfl rfl rfl rfl rfl rfl rfl
  rw [wx] at w
  have : IsIso (preWhisker (b := z) ev ≫ hMap q (a := a) (b := z) rfl rfl) := by
    rw [w]
    infer_instance
  exact IsIso.of_isIso_comp_left (preWhisker (b := z) ev) _

set_option backward.isDefEq.respectTransparency false in
private theorem exists_vertex_covariantMappingSimplexMap {n m : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌) {J : Finset (Fin (n + 1))}
    (hface : Subcomplex.range (stdSimplex.{u}.map g) = stdSimplex.face J)
    (a : (covariantMappingSimplex A) _⦋0⦌)
    (ha : stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) a) ∈ J) :
    ∃ a' : (covariantMappingSimplex (g.toOrderHom.toFunctor ⋙ A)) _⦋0⦌,
      (covariantMappingSimplexMap A g).app (op ⦋0⦌) a' = a := by
  let p := covariantMappingSimplexProjection A
  let f := stdSimplex.{u}.map g
  have hra : p.app (op ⦋0⦌) a ∈ (Subcomplex.range f).obj (op ⦋0⦌) := by
    rw [hface]
    apply (stdSimplex.mem_face_iff _ _).2
    intro j
    have : j = 0 := Fin.eq_zero j
    subst j
    exact ha
  obtain ⟨b, hb⟩ := hra
  let u : (Δ[0] : SSet.{u}) ⟶ covariantMappingSimplex A := SSet.const a
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[m] := SSet.const b
  have w : u ≫ p = v ≫ f := by simp only [u, v, SSet.const_comp, hb]
  let t := pullback.lift u v w
  let e := (isPullback_covariantMappingSimplexMap A g).isoPullback
  refine ⟨SSet.yonedaEquiv (t ≫ e.inv), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc,
    (isPullback_covariantMappingSimplexMap A g).isoPullback_inv_fst,
    pullback.lift_fst, SSet.yonedaEquiv_const]

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

private abbrev firstTransition {n : ℕ} : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)

private abbrev firstLabel {n : ℕ} {A : Fin (n + 1) ⥤ SSet.{u}}
    (x : (covariantMappingSimplex A) _⦋0⦌) : Fin (n + 1) :=
  stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) x)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_initialMarkedEdge {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u})
    (x : (covariantMappingSimplex A) _⦋0⦌) (hx : firstLabel x = 0) :
    ∃ e : {e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A //
      e ∈ covariantMappingSimplexMarkedEdges A ∧
        e ≫ covariantMappingSimplexProjection A = stdSimplex.map firstTransition},
      e.val.app (op ⦋0⦌) (iv 0) = x := by
  rcases x with ⟨s, a⟩
  have hs : s = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _ hx
  subst s
  let e := covariantMappingSimplexMarkedEdgeEquiv A firstTransition a
  refine ⟨e, ?_⟩
  have h := covariantMappingSimplexMarkedEdgeEquiv_source A firstTransition a
  rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h

set_option backward.isDefEq.respectTransparency false in
private theorem firstLabel_initialMarkedEdge_target {n : ℕ} {A : Fin (n + 2) ⥤ SSet.{u}}
    {f : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A}
    (hf : f ≫ covariantMappingSimplexProjection A = stdSimplex.map firstTransition) :
    firstLabel (f.app (op ⦋0⦌) (iv 1)) = 1 :=
  congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] =>
    stdSimplex.obj₀Equiv (k.app (op ⦋0⦌) (iv 1))) hf

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_hMap_comparison_tail {n : ℕ} {A : Fin (n + 2) ⥤ SSet.{u}}
    {X : SSet.{u}} {p : X ⟶ Δ[n + 1]} {q : covariantMappingSimplex A ⟶ X}
    (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (htail : categoricalEquivalences (covariantMappingSimplexComparisonRestriction A p q h.overBase
      (SimplexCategory.δ (0 : Fin (n + 2)))))
    (x y : (covariantMappingSimplex A) _⦋0⦌) (hx : firstLabel x ≠ 0) (hy : firstLabel y ≠ 0) :
    IsIso (hMap q (a := x) (b := y) rfl rfl) := by
  let g := SimplexCategory.δ (0 : Fin (n + 2))
  have : Mono (stdSimplex.{u}.map g) := inferInstanceAs (Mono (stdSimplex.δ (0 : Fin (n + 2))))
  have hrange := stdSimplex.range_δ.{u} (0 : Fin (n + 2))
  obtain ⟨a, rfl⟩ := exists_vertex_covariantMappingSimplexMap A g hrange x
    (Finset.mem_compl.mpr (fun h' => hx (Finset.mem_singleton.mp h')))
  obtain ⟨b, rfl⟩ := exists_vertex_covariantMappingSimplexMap A g hrange y
    (Finset.mem_compl.mpr (fun h' => hy (Finset.mem_singleton.mp h')))
  exact isIso_hMap_comparisonRestriction h.overBase g hrange (ordConnected_posVertices n) htail a b

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_hMap_comparison_initial {n : ℕ} {A : Fin (n + 2) ⥤ SSet.{u}}
    {X : SSet.{u}} {p : X ⟶ Δ[n + 1]} {q : covariantMappingSimplex A ⟶ X}
    (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (x y : (covariantMappingSimplex A) _⦋0⦌) (hx : firstLabel x = 0) (hy : firstLabel y = 0) :
    IsIso (hMap q (a := x) (b := y) rfl rfl) := by
  let g := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0
  have hrange : Subcomplex.range (stdSimplex.{u}.map g) = stdSimplex.face {0} :=
    range_stdSimplex_const _
  have : Mono (stdSimplex.{u}.map g) := by
    rw [NatTrans.mono_iff_mono_app]
    intro ⟨⟨d⟩⟩
    apply (mono_iff_injective _).2
    intro x y _
    exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ := exists_vertex_covariantMappingSimplexMap A g hrange x (Finset.mem_singleton.mpr hx)
  obtain ⟨b, rfl⟩ := exists_vertex_covariantMappingSimplexMap A g hrange y (Finset.mem_singleton.mpr hy)
  exact isIso_hMap_comparisonRestriction h.overBase g hrange
    (by simpa only [Finset.coe_singleton] using (Set.ordConnected_singleton (a := (0 : Fin (n + 2)))))
    (h.restriction g).categoricalEquivalence_zero a b


/-- The first marked transition of a covariant mapping simplex induces isomorphisms
by precomposition on the localized coherent Homs into the tail. -/
@[expose]
def IsInvertibleFirstTransitionPrecomposition {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) : Prop :=
  ∀ (f : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A),
    f ∈ covariantMappingSimplexMarkedEdges A →
    f ≫ covariantMappingSimplexProjection A =
      stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)) →
    ∀ z : (covariantMappingSimplex A) _⦋0⦌,
      stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) z) ≠ 0 →
        IsIso (eHomWhiskerRight H
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
          (ForgetEnrichment.of H (vtx _ z)))

set_option backward.isDefEq.respectTransparency false in
/-- The marked-edge coordinates reduce the localized first-transition test to
precomposition by the actual marked edge at each original initial vertex. -/
theorem invertibleFirstTransitionPrecomposition_of_markedInitialEdge {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u})
    (h : ∀ (x : (A.obj 0) _⦋0⦌) (z : (covariantMappingSimplex A) _⦋0⦌),
      stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) z) ≠ 0 →
        simplicialGeometricWeakEquivalences (edgePrecomp (markedInitialEdge A x) z)) :
    IsInvertibleFirstTransitionPrecomposition A := by
  intro f hf hbase z hz
  let c := covariantMappingSimplexMarkedEdgeEquiv A (initialBaseEdge n)
  let x := c.symm ⟨f, hf, hbase⟩
  have he : markedInitialEdge A x = f := congrArg Subtype.val (c.apply_symm_apply ⟨f, hf, hbase⟩)
  rw [← map_edgePrecomp_eq_eHomWhiskerRight, ← he]
  exact Localization.inverts (L) simplicialGeometricWeakEquivalences _ (h x z hz)

set_option backward.isDefEq.respectTransparency false in
/-- Once mixed forward composition by the first marked transition is inverted,
the covariant quasi-equivalence over the first coface implies the original
comparison is a categorical equivalence. -/
theorem categoricalEquivalence_covariantMappingSimplexQuasiEquivalence_of_tail_and_firstTransition
    {n : ℕ} {A : Fin (n + 2) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n + 1]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (htail : categoricalEquivalences (covariantMappingSimplexComparisonRestriction A p q h.overBase
      (SimplexCategory.δ (0 : Fin (n + 2)))))
    (htrans : IsInvertibleFirstTransitionPrecomposition A) :
    categoricalEquivalences q := by
  have hHom (x y : (covariantMappingSimplex A) _⦋0⦌) : IsIso (hMap q (a := x) (b := y) rfl rfl) := by
    by_cases hY : firstLabel y = 0
    · by_cases hX : firstLabel x = 0
      · exact isIso_hMap_comparison_initial h x y hX hY
      · have hh := CoherentWeight.isIso_realizedHom_map_of_projectedVertex_lt
          coherentRealizationStdSimplexIso coherentRealizationObjectsIso q h.overBase (x := x) (y := y)
          (show firstLabel y < firstLabel x from hY.symm ▸ Fin.pos_iff_ne_zero.2 hX)
        unfold hMap realizedHomMap homMap
        exact (L).map_isIso _
    · by_cases hX : firstLabel x = 0
      · obtain ⟨f, hf⟩ := exists_initialMarkedEdge A x hX
        let x' := f.val.app (op ⦋0⦌) (iv 1)
        have hX' : firstLabel x' = 1 := firstLabel_initialMarkedEdge_target f.property.2
        have hp (z : (covariantMappingSimplex A) _⦋0⦌) :
            p.app (op ⦋0⦌) (q.app (op ⦋0⦌) z) 0 = firstLabel z :=
          congrArg (fun k => stdSimplex.obj₀Equiv (k.app (op ⦋0⦌) z)) h.overBase
        have ht : p.app (op ⦋0⦌) ((f.val ≫ q).app (op ⦋0⦌) (iv 1)) 0 ≤
            p.app (op ⦋0⦌) (q.app (op ⦋0⦌) y) 0 := by
          change p.app (op ⦋0⦌) (q.app (op ⦋0⦌) x') 0 ≤ _
          rw [hp x', hp y, hX']
          exact Fin.pos_iff_ne_zero.2 hY
        have hNZ : firstLabel x' ≠ 0 := by
          intro hz
          have h01 := congrArg Fin.val (hX'.symm.trans hz)
          simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at h01
          exact Nat.one_ne_zero h01
        have hi := isIso_hMap_of_marked_composition h f.val f.property.1 y ht
          (htrans f.val f.property.1 f.property.2 y hY)
          (isIso_hMap_comparison_tail h htail x' y hNZ hY)
        exact hf ▸ hi
      · exact isIso_hMap_comparison_tail h htail x y hX hY
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).1
  refine (SimplicialMap.isGeometricEquivalence_iff q).2
    ⟨?_, isEssentiallySurjective_covariantMappingSimplexQuasiEquivalence h⟩
  intro a b
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective _ a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective _ b
  have hh := hHom x y
  rw [hMap_eq_normalized] at hh
  unfold normalizedHMap at hh
  change IsIso ((SimplicialMap.homotopyEnrichedFunctor q).map (vtx _ x) (vtx _ y))
  simpa only [isIso_comp_right_iff] using hh

/-- It suffices to invert first-transition precomposition for diagrams whose
first transition is a monomorphism. The original comparison is recovered by
the objectwise categorical replacement. -/
theorem categoricalEquivalence_covariantMappingSimplexQuasiEquivalence_of_mono_firstTransition
    (hfirst : ∀ (m : ℕ) (B : Fin (m + 2) ⥤ SSet.{u}),
      Mono (B.map (homOfLE (Fin.zero_le (1 : Fin (m + 2))))) →
        IsInvertibleFirstTransitionPrecomposition B)
    {n : ℕ} {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    categoricalEquivalences q := by
  induction n generalizing X with
  | zero => exact h.categoricalEquivalence_zero
  | succ n ih =>
    obtain ⟨B, η, hMono, hLift, _, hEquiv⟩ := exists_mono_firstTransition_covariantMappingSimplex A
    let r := covariantMappingSimplexDiagramMap η ≫ q
    have hr : IsCovariantMappingSimplexQuasiEquivalence B p r :=
      covariantMappingSimplexQuasiEquivalence_diagramMap h η
        (fun i => categoricalEquivalence_of_rlp_monomorphisms (hLift i))
    apply categoricalEquivalences.of_precomp _ _ hEquiv
    exact categoricalEquivalence_covariantMappingSimplexQuasiEquivalence_of_tail_and_firstTransition
      hr (ih (hr.restriction (SimplexCategory.δ (0 : Fin (n + 2))))) (hfirst n B hMono)

/-- The coCartesian dual of HTT Proposition 3.2.2.10. A quasi-equivalence from
the actual covariant mapping simplex is a categorical equivalence. -/
theorem categoricalEquivalence_covariantMappingSimplexQuasiEquivalence
    {n : ℕ} {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    categoricalEquivalences q :=
  categoricalEquivalence_covariantMappingSimplexQuasiEquivalence_of_mono_firstTransition
    (fun _ B _ ↦ invertibleFirstTransitionPrecomposition_of_markedInitialEdge B
      (markedInitialEdge_weakEquivalence B)) h

end Induction

end

end HigherToposTheory
