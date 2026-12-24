module

public import HigherToposTheory.Chapter4.JoinMappingBridgeStructure
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
public import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import LeanFormalizations.Quasicategories.SubdivisionLastVertexEquivalence
import HigherToposTheory.Chapter1.CoherentRealizationOpposite

/-!
# Functorial four-arrow weak-equivalence chain for join mapping spaces (HTT 4.1.1.6)

For arbitrary diagrams `p : K ⟶ C` and `q : L ⟶ C` in `SSet.{u}`, let
`D := joinMappingBridge p q` be the two-object simplicial set of
[HTT Remark 4.1.1.6, April 9, 2017, printed p. 225](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=243),
with vertices `x := joinMappingBridgeLeftVertex p q` and `y := joinMappingBridgeRightVertex p q`.
Write `M := joinLeftMapping p q` and `N := joinRightMapping p q`.

## Duality on the right half and the combinatorial obstruction

In the left half of the chain, `M ≅ Hom^R_D(x, y)` (`joinLeftMappingIsoBridgeRightMapping`)
yields the two arrows
$$M \xleftarrow{\;\text{arrow1}\;} |M|_{Q^\bullet} \xrightarrow{\;\text{arrow2}\;}
  \operatorname{Hom}_{\mathfrak{C}[D]}(x, y).$$

In the right half, the book prints `Hom_{C[D]}(x, y) ← |N|_{Q•} → N`, whereas here the printed |N|_{Q•} is replaced by Sd(N), because Q• has no cosimplicial map to its reversal (`no_cosimplicial_rightMappingWeight_to_rev`).
More precisely, the printed projection `|N|_{Q•} ⟶ N` does exist (`coherentRightMappingProjection`),
but constructing the arrow into `Hom_{C[D]}(x, y)` from `N` requires reversing the cosimplicial
weight: `N.op ≅ Hom^R_{D.op}(y, x)` (`joinRightMappingOpIsoBridgeOpRightMapping`) and
`Hom_{\mathfrak{C}[D.op]}(y, x) ≅ Hom_{\mathfrak{C}[D]}(x, y)` (`coherentRealizationOpHomIso`,
which reverses the category direction without taking `.op` of the simplicial Hom object). Thus
applying `|-|_{Q^\bullet}` to `N.op` lands directly in `Hom_{\mathfrak{C}[D]}(x, y)`, while its
projection lands in `N.op` rather than `N`:
$$N^{\mathrm{op}} \xleftarrow{\;\text{rightOpArrow4}\;} |N^{\mathrm{op}}|_{Q^\bullet}
  \xrightarrow{\;\text{rightOpArrow3}\;} \operatorname{Hom}_{\mathfrak{C}[D]}(x, y).$$
`no_cosimplicial_rev_rightMappingWeight_to_stdSimplex` proves that no cosimplicial map
`SimplexCategory.rev ⋙ rightMappingCoherentWeight ⟶ SSet.stdSimplex` exists (at `⦋1⦌` reversing
the cosimplicial direction sends the nondegenerate 1-simplex of `Q^1 ≅ Δ[1]` from `1` to `0`, which
cannot be realized by an order-preserving map into `Δ[1]`), and
`no_cosimplicial_rightMappingWeight_to_rev` deduces that no cosimplicial map
`rightMappingCoherentWeight ⟶ SimplexCategory.rev ⋙ rightMappingCoherentWeight` exists.

Because barycentric subdivision `SSet.sd` is naturally self-dual (`sdOpNatIso : SSet.sd ≅
SSet.opFunctor ⋙ SSet.sd`) and admits the canonical quotient map
`sdToRightMappingRealization : SSet.sd ⟶ rightMappingRealization` factoring `sdLastVertex`
through `coherentRightMappingProjection`, the right half closes cleanly to `N` in `SSet.{u}`:
$$M \xleftarrow{\;\text{arrow1}\;} |M|_{Q^\bullet} \xrightarrow{\;\text{arrow2}\;}
  \operatorname{Hom}_{\mathfrak{C}[D]}(x, y) \xleftarrow{\;\text{arrow3}\;} \operatorname{Sd}(N)
  \xrightarrow{\;\text{arrow4}\;} N.$$
All four arrows are strictly natural in simultaneous changes `(a, b, c, hp, hq)` of `(K, L, C, p, q)`.
Arrows 1 and 4 are geometric weak equivalences unconditionally; when `[C.Quasicategory]`, `D` is a
quasicategory (`quasicategory_joinMappingBridge`), so arrows 2 and 3 are geometric weak equivalences
by HTT Proposition 2.2.4.1 (`forall_simplicialGeometricWeakEquivalences_rightMappingComparison`).
Inverting arrows 1 and 3 in `KanHomotopyCategory` yields the natural isomorphism
`joinMappingFourArrowIso : kanJoinLeftMapping p q ≅ kanJoinRightMapping p q`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite PartialOrder SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section SubdivisionDuality

private def revFinOrderEquiv (n : ℕ) : ULift.{u} (Fin (n + 1)) ≃ ULift.{u} (Fin (n + 1)) where
  toFun x := ULift.up x.down.rev
  invFun x := ULift.up x.down.rev
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp

open scoped Classical in
private def revChainOrderHom (n : ℕ) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) →o
      NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) where
  toFun s :=
    { finset := s.finset.image (revFinOrderEquiv.{u} n)
      nonempty := s.nonempty.image _
      comparable := fun a b ↦ le_total _ _ }
  monotone' s t h x hx := by
    simp only [Finset.mem_image] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, h hy, rfl⟩

private theorem revChainOrderHom_invol (n : ℕ)
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    revChainOrderHom.{u} n (revChainOrderHom.{u} n s) = s := by
  apply NonemptyFiniteChains.ext
  apply Finset.ext
  intro x
  change x ∈ (s.finset.image (revFinOrderEquiv.{u} n)).image (revFinOrderEquiv.{u} n) ↔ x ∈ s.finset
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have h : revFinOrderEquiv.{u} n (revFinOrderEquiv.{u} n z) = z := by
      cases z; simp [revFinOrderEquiv]
    rwa [h]
  · intro hx
    refine ⟨revFinOrderEquiv.{u} n x, ⟨x, hx, rfl⟩, ?_⟩
    cases x; simp [revFinOrderEquiv]

private theorem revChainOrderHom_natural {m n : SimplexCategory} (f : m ⟶ n)
    (s : NonemptyFiniteChains (ULift.{u} (Fin (m.len + 1)))) :
    revChainOrderHom.{u} n.len (s.map (SimplexCategory.rev.map f).toOrderHom.uliftMap) =
      (revChainOrderHom.{u} m.len s).map f.toOrderHom.uliftMap := by
  apply NonemptyFiniteChains.ext
  apply Finset.ext
  intro x
  change x ∈ (s.map (SimplexCategory.rev.map f).toOrderHom.uliftMap).finset.image
      (revFinOrderEquiv.{u} n.len) ↔
    x ∈ ((revChainOrderHom.{u} m.len s).map f.toOrderHom.uliftMap).finset
  rw [Finset.mem_image, NonemptyFiniteChains.mem_map_iff]
  simp only [NonemptyFiniteChains.mem_map_iff]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨revFinOrderEquiv.{u} m.len z, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ hz
    · cases z with | up i =>
      change ULift.up (f.toOrderHom i.rev) = ULift.up ((SimplexCategory.rev.map f).toOrderHom i).rev
      congr 1
      exact (Fin.rev_rev (f.toOrderHom i.rev)).symm
  · rintro ⟨y, hy, rfl⟩
    change y ∈ s.finset.image (revFinOrderEquiv.{u} m.len) at hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨z, hz, rfl⟩
    refine ⟨(SimplexCategory.rev.map f).toOrderHom.uliftMap z, ⟨z, hz, rfl⟩, ?_⟩
    cases z with | up i =>
    change ULift.up ((SimplexCategory.rev.map f).toOrderHom i).rev = ULift.up (f.toOrderHom i.rev)
    congr 1
    exact Fin.rev_rev (f.toOrderHom i.rev)

set_option backward.isDefEq.respectTransparency false in
/-- The cosimplicial reversal isomorphism `SimplexCategory.rev ⋙ SimplexCategory.sd ≅
SimplexCategory.sd`, sending a nonempty subset `S ⊆ {0, …, n}` to its image under `Fin.rev`. -/
def sdRevNatIso :
    SimplexCategory.rev ⋙ SimplexCategory.sd.{u} ≅ SimplexCategory.sd.{u} :=
  NatIso.ofComponents
    (fun n ↦
      { hom := PartOrd.nerveFunctor.map (PartOrd.ofHom (revChainOrderHom.{u} n.len))
        inv := PartOrd.nerveFunctor.map (PartOrd.ofHom (revChainOrderHom.{u} n.len))
        hom_inv_id := by
          rw [← PartOrd.nerveFunctor.map_comp]
          have hid : PartOrd.ofHom (revChainOrderHom.{u} n.len) ≫
              PartOrd.ofHom (revChainOrderHom.{u} n.len) = 𝟙 _ := by
            apply PartOrd.Hom.ext; apply OrderHom.ext; funext s
            exact revChainOrderHom_invol.{u} n.len s
          rw [hid]
          exact PartOrd.nerveFunctor.map_id _
        inv_hom_id := by
          rw [← PartOrd.nerveFunctor.map_comp]
          have hid : PartOrd.ofHom (revChainOrderHom.{u} n.len) ≫
              PartOrd.ofHom (revChainOrderHom.{u} n.len) = 𝟙 _ := by
            apply PartOrd.Hom.ext; apply OrderHom.ext; funext s
            exact revChainOrderHom_invol.{u} n.len s
          rw [hid]
          exact PartOrd.nerveFunctor.map_id _ })
    (fun {m n} f ↦ by
      change PartOrd.nerveFunctor.map (PartOrd.ofHom
          (NonemptyFiniteChains.orderHomMap (SimplexCategory.rev.map f).toOrderHom.uliftMap)) ≫
          PartOrd.nerveFunctor.map (PartOrd.ofHom (revChainOrderHom.{u} n.len)) =
        PartOrd.nerveFunctor.map (PartOrd.ofHom (revChainOrderHom.{u} m.len)) ≫
          PartOrd.nerveFunctor.map (PartOrd.ofHom
            (NonemptyFiniteChains.orderHomMap f.toOrderHom.uliftMap))
      rw [← PartOrd.nerveFunctor.map_comp, ← PartOrd.nerveFunctor.map_comp]
      congr 1
      apply PartOrd.Hom.ext
      apply OrderHom.ext
      funext s
      exact revChainOrderHom_natural.{u} f s)

private theorem sd_sizeZeroHom {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [PreservesColimitsOfSize.{u, u} F] : PreservesColimitsOfSize.{0, u} F where
  preservesColimitsOfShape {J} _ :=
    preservesColimitsOfShape_of_equiv (show J ≌ ULiftHom.{u} J from ULiftHom.equiv).symm F

private def sdOpStdIso :
    SSet.stdSimplex.{u} ⋙ (SSet.opFunctor.{u} ⋙ SSet.sd.{u}) ≅
      SimplexCategory.rev ⋙ SimplexCategory.sd.{u} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight NativeCoherentOpposite.simplexOppositeIso.{u} SSet.sd.{u} ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft SimplexCategory.rev SSet.stdSimplex.sdIso.{u}

/-- Barycentric subdivision is naturally self-dual: `SSet.sd ≅ SSet.opFunctor ⋙ SSet.sd`. -/
def sdOpNatIso : SSet.sd.{u} ≅ SSet.opFunctor.{u} ⋙ SSet.sd.{u} := by
  letI : PreservesColimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.{u}.toAdjunction.leftAdjoint_preservesColimits
  letI : PreservesColimits SSet.sd.{u} := SSet.sdExAdjunction.{u}.leftAdjoint_preservesColimits
  letI : PreservesColimitsOfSize.{0, u} (SSet.opFunctor.{u} ⋙ SSet.sd.{u}) :=
    sd_sizeZeroHom (SSet.opFunctor.{u} ⋙ SSet.sd.{u})
  letI : (SSet.opFunctor.{u} ⋙ SSet.sd.{u}).IsLeftKanExtension sdOpStdIso.{u}.inv :=
    Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} sdOpStdIso.{u}
  exact Functor.leftKanExtensionUniqueOfIso
    SSet.sd.{u} SSet.stdSimplex.sdIso.{u}.inv sdRevNatIso.{u}.symm
    (SSet.opFunctor.{u} ⋙ SSet.sd.{u}) sdOpStdIso.{u}.inv

/-- Natural quotient map from barycentric subdivision to Q-realization, induced by
`subdivisionCollapseQuotientMap` on standard simplices. -/
def sdToRightMappingRealization : SSet.sd.{u} ⟶ rightMappingRealization.{u} :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.{u}.inv rightMappingRealization.{u}
    (subdivisionCollapseQuotientMap.{u} ≫
      coherentRightMappingWeightIso.{u}.inv ≫
      (rightMappingRealizationStdSimplexIso coherentRealization.{u}
        coherentRealizationObjectsIso.{u}).inv)

@[reassoc (attr := simp)]
theorem sdToRightMappingRealization_stdSimplex (n : SimplexCategory) :
    SSet.stdSimplex.sdIso.{u}.inv.app n ≫
        sdToRightMappingRealization.{u}.app (SSet.stdSimplex.obj n) =
      subdivisionCollapseQuotientMap.{u}.app n ≫
        coherentRightMappingWeightIso.{u}.inv.app n ≫
        (rightMappingRealizationStdSimplexIso coherentRealization.{u}
          coherentRealizationObjectsIso.{u}).inv.app n := by
  simp [sdToRightMappingRealization]

/-- The subdivision-to-Q-realization map followed by the Q-realization projection equals
the natural last-vertex map `sdLastVertex`. -/
@[reassoc (attr := simp)]
theorem sdToRightMappingRealization_comp_projection :
    sdToRightMappingRealization.{u} ≫ coherentRightMappingProjection.{u} = sdLastVertex.{u} := by
  apply Functor.hom_ext_of_isLeftKanExtension SSet.sd.{u} SSet.stdSimplex.sdIso.{u}.inv
  apply NatTrans.ext
  funext n
  change SSet.stdSimplex.sdIso.{u}.inv.app n ≫
      sdToRightMappingRealization.{u}.app (SSet.stdSimplex.obj n) ≫
      coherentRightMappingProjection.{u}.app (SSet.stdSimplex.obj n) =
    SSet.stdSimplex.sdIso.{u}.inv.app n ≫ sdLastVertex.{u}.app (SSet.stdSimplex.obj n)
  rw [sdToRightMappingRealization_stdSimplex_assoc, sdLastVertex_stdSimplex]
  have h := coherentRightMappingProjection_generator (𝟙 (SSet.stdSimplex.{u}.obj n))
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- Kan replacement inverts `sdToRightMappingRealization.app X` for every simplicial set `X`. -/
theorem isIso_toKanHomotopyCategory_map_sdToRightMappingRealization (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (sdToRightMappingRealization.{u}.app X)) := by
  have hcomp :
      toKanHomotopyCategory.map (sdToRightMappingRealization.{u}.app X) ≫
        toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app X) =
      toKanHomotopyCategory.map (sdLastVertex.{u}.app X) := by
    rw [← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map
      (NatTrans.congr_app sdToRightMappingRealization_comp_projection.{u} X)
  have : IsIso (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app X)) :=
    isIso_map_coherentRightMappingProjection X
  have : IsIso (toKanHomotopyCategory.map (sdLastVertex.{u}.app X)) :=
    isIso_toKanHomotopyCategory_map_sdLastVertex X
  have : IsIso (toKanHomotopyCategory.map (sdToRightMappingRealization.{u}.app X) ≫
      toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app X)) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app X))

/-- `sdToRightMappingRealization.app X` is a geometric weak equivalence for every `X`. -/
theorem simplicialGeometricWeakEquivalences_sdToRightMappingRealization (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (sdToRightMappingRealization.{u}.app X) :=
  simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
    (isIso_toKanHomotopyCategory_map_sdToRightMappingRealization X)

/-- `sdLastVertex.app X` is a geometric weak equivalence for every `X`. -/
theorem simplicialGeometricWeakEquivalences_sdLastVertex (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (sdLastVertex.{u}.app X) :=
  simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
    (isIso_toKanHomotopyCategory_map_sdLastVertex X)

end SubdivisionDuality

section Obstruction

private def chainZero : NonemptyFiniteChains (ULift.{u} (Fin 2)) where
  finset := {ULift.up (0 : Fin 2)}
  nonempty := Finset.singleton_nonempty _
  comparable := fun _ _ ↦ le_total _ _

private def chainOne : NonemptyFiniteChains (ULift.{u} (Fin 2)) where
  finset := {ULift.up (1 : Fin 2)}
  nonempty := Finset.singleton_nonempty _
  comparable := fun _ _ ↦ le_total _ _

private def chainBoth : NonemptyFiniteChains (ULift.{u} (Fin 2)) where
  finset := {ULift.up (0 : Fin 2), ULift.up (1 : Fin 2)}
  nonempty := ⟨ULift.up 0, by simp⟩
  comparable := fun _ _ ↦ le_total _ _

private def chainZeroOneEdge : (SimplexCategory.sd.{u}.obj ⦋1⦌) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show chainZero.{u} ≤ chainBoth.{u} by
    change ({ULift.up (0 : Fin 2)} : Finset _) ⊆ {ULift.up 0, ULift.up 1}
    intro x hx; simp only [Finset.mem_singleton] at hx; simp [hx]))

private def chainPtVal : NonemptyFiniteChains (ULift.{u} (Fin 1)) where
  finset := {ULift.up (0 : Fin 1)}
  nonempty := Finset.singleton_nonempty _
  comparable := fun _ _ ↦ le_total _ _

private def chainPt : (SimplexCategory.sd.{u}.obj ⦋0⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ chainPtVal.{u}

/-- Combinatorial obstruction on the right half: there is NO cosimplicial natural transformation
`SimplexCategory.rev ⋙ rightMappingCoherentWeight ⟶ SSet.stdSimplex`.

Indeed, `rightMappingCoherentWeight ≅ subdivisionCollapseQuotient`. At `⦋1⦌`, the quotient
`subdivisionCollapseQuotient.obj ⦋1⦌` has a 1-simplex from `[{0}]` to `[{0, 1}] = [{1}]`.
Under `SimplexCategory.rev`, the two cofaces `δ 0` and `δ 1 : ⦋0⦌ ⟶ ⦋1⦌` are swapped, so any
cosimplicial map into `stdSimplex` would have to send `[{0}]` to `1` and `[{1}]` to `0`,
producing an order-preserving map `Fin 2 →o Fin 2` with `0 ↦ 1` and `1 ↦ 0`, contradiction. -/
theorem no_cosimplicial_rev_rightMappingWeight_to_stdSimplex :
    IsEmpty
      (SimplexCategory.rev ⋙
        rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso.{u} ⟶
        SSet.stdSimplex.{u}) := by
  refine ⟨fun τ ↦ ?_⟩
  let σ : SimplexCategory.rev ⋙ subdivisionCollapseQuotient.{u} ⟶ SSet.stdSimplex.{u} :=
    Functor.whiskerLeft SimplexCategory.rev coherentRightMappingWeightIso.{u}.inv ≫ τ
  let e : (subdivisionCollapseQuotient.{u}.obj ⦋1⦌) _⦋1⦌ :=
    (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋1⦌) chainZeroOneEdge.{u}
  let f : (Δ[1] : SSet.{u}) _⦋1⦌ := (σ.app ⦋1⦌).app (op ⦋1⦌) e
  have hv0 : (SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (1 : Fin 2)).op
      chainZeroOneEdge.{u} =
      (SimplexCategory.sd.{u}.map (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)))).app
        (op ⦋0⦌) chainPt.{u} := by
    apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    apply NonemptyFiniteChains.ext
    apply Finset.ext
    intro (x : ULift.{u} (Fin 2))
    change x ∈ chainZero.{u}.finset ↔
      x ∈ (chainPtVal.{u}.map
        (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).toOrderHom.uliftMap).finset
    rw [NonemptyFiniteChains.mem_map_iff]
    simp only [chainZero, chainPtVal, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨ULift.up (0 : Fin 1), rfl, ?_⟩
      apply congrArg ULift.up
      decide
    · rintro ⟨⟨j⟩, hj, rfl⟩
      have hj0 : j = 0 := congrArg ULift.down hj
      subst hj0
      apply congrArg ULift.up
      decide
  have hv1 : (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋0⦌)
      ((SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (0 : Fin 2)).op
        chainZeroOneEdge.{u}) =
      (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).app (op ⦋0⦌)
        ((SimplexCategory.sd.{u}.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)))).app
          (op ⦋0⦌) chainPt.{u}) := by
    apply SubdivisionCollapseQuotient.mk_eq_iff.mpr
    refine ⟨(1 : Fin 2), fun j ↦ ?_⟩
    fin_cases j
    refine ⟨?_, ?_, fun k hk ↦ ?_⟩
    · change ULift.up (1 : Fin 2) ∈ chainBoth.{u}.finset
      simp [chainBoth]
    · change ULift.up (1 : Fin 2) ∈
        (chainPtVal.{u}.map
          (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).toOrderHom.uliftMap).finset
      rw [NonemptyFiniteChains.mem_map_iff]
      refine ⟨ULift.up (0 : Fin 1), by simp [chainPtVal], ?_⟩
      apply congrArg ULift.up
      decide
    · exfalso
      have hklt : k.val < 2 := k.isLt
      have h1k : 1 < k.val := hk
      omega
  have hf0 : (SSet.stdSimplex.objEquiv f).toOrderHom 0 = 1 := by
    have hnat1 := (σ.app ⦋1⦌).naturality_apply (SimplexCategory.δ (1 : Fin 2)).op e
    have hnat2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (σ.naturality (SimplexCategory.δ (0 : Fin 2))) (op ⦋0⦌))
      ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) chainPt.{u})
    have he1 : (subdivisionCollapseQuotient.{u}.obj ⦋1⦌).map (SimplexCategory.δ (1 : Fin 2)).op e =
        (subdivisionCollapseQuotient.{u}.map
          (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)))).app (op ⦋0⦌)
            ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) chainPt.{u}) := by
      dsimp only [e]
      rw [← (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).naturality_apply, hv0]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (subdivisionCollapseQuotientMap.{u}.naturality
            (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)))) (op ⦋0⦌))
        chainPt.{u}
    have hpt : (σ.app ⦋0⦌).app (op ⦋0⦌)
        ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) chainPt.{u}) =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    have heq : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op f =
        (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      dsimp only [f]
      erw [← hnat1, he1]
      exact hnat2.trans (by
        change (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋0⦌)
          ((σ.app ⦋0⦌).app (op ⦋0⦌) _) = _
        rw [hpt])
    have hval := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0) heq
    exact hval
  have hf1 : (SSet.stdSimplex.objEquiv f).toOrderHom 1 = 0 := by
    have hnat1 := (σ.app ⦋1⦌).naturality_apply (SimplexCategory.δ (0 : Fin 2)).op e
    have hnat2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (σ.naturality (SimplexCategory.δ (1 : Fin 2))) (op ⦋0⦌))
      ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) chainPt.{u})
    have he0 : (subdivisionCollapseQuotient.{u}.obj ⦋1⦌).map (SimplexCategory.δ (0 : Fin 2)).op e =
        (subdivisionCollapseQuotient.{u}.map
          (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)))).app (op ⦋0⦌)
            ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) chainPt.{u}) := by
      dsimp only [e]
      rw [← (subdivisionCollapseQuotientMap.{u}.app ⦋1⦌).naturality_apply, hv1]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (subdivisionCollapseQuotientMap.{u}.naturality
            (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)))) (op ⦋0⦌))
        chainPt.{u}
    have hpt : (σ.app ⦋0⦌).app (op ⦋0⦌)
        ((subdivisionCollapseQuotientMap.{u}.app ⦋0⦌).app (op ⦋0⦌) chainPt.{u}) =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    have heq : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op f =
        (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      dsimp only [f]
      erw [← hnat1, he0]
      exact hnat2.trans (by
        change (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋0⦌)
          ((σ.app ⦋0⦌).app (op ⦋0⦌) _) = _
        rw [hpt])
    have hval := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0) heq
    exact hval
  have hmono : (SSet.stdSimplex.objEquiv f).toOrderHom 0 ≤
      (SSet.stdSimplex.objEquiv f).toOrderHom 1 :=
    (SSet.stdSimplex.objEquiv f).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [hf0, hf1] at hmono
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hmono

/-- Combinatorial obstruction on the right half: there is NO cosimplicial natural transformation
`rightMappingCoherentWeight ⟶ SimplexCategory.rev ⋙ rightMappingCoherentWeight`.

In the right half of HTT Remark 4.1.1.6, the printed |N|_{Q•} is replaced by Sd(N), because Q• has
no cosimplicial map to its reversal: while `|N|_{Q•} ⟶ N` exists via
`coherentRightMappingProjection`, mapping `|N|_{Q•}` into `Hom_{C[D]}(x, y)` would require a
cosimplicial map from `Q•` to its reversal, contradicting
`no_cosimplicial_rev_rightMappingWeight_to_stdSimplex` upon composing with the projection on
representables. -/
theorem no_cosimplicial_rightMappingWeight_to_rev :
    IsEmpty
      (rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso.{u} ⟶
        SimplexCategory.rev ⋙
          rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso.{u}) :=
  let W := rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso.{u}
  let maxProj : W ⟶ SSet.stdSimplex.{u} :=
    (rightMappingRealizationStdSimplexIso coherentRealization.{u}
        coherentRealizationObjectsIso.{u}).inv ≫
      Functor.whiskerLeft SSet.stdSimplex.{u} coherentRightMappingProjection.{u} ≫
      (Functor.rightUnitor SSet.stdSimplex.{u}).hom
  ⟨fun β ↦
    no_cosimplicial_rev_rightMappingWeight_to_stdSimplex.{u}.false
      (Functor.whiskerLeft SimplexCategory.rev β ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight SimplexCategory.revCompRevIso.hom W ≫
        (Functor.leftUnitor _).hom ≫ maxProj)⟩

end Obstruction

section FourArrowChain

variable {K L C K' L' C' : SSet.{u}} (p : K ⟶ C) (q : L ⟶ C)

/-- The middle object of the four-arrow chain: the coherent realized Hom
`Hom_{C[D]}(x, y)` in the two-object simplicial set `D = joinMappingBridge p q`. -/
abbrev joinMappingChainMiddle : SSet.{u} :=
  realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u}
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)

/-- Arrow 1 of the HTT 4.1.1.6 chain: `|M|_{Q•} ⟶ M`, the Q-realization projection. -/
def joinMappingChainArrow1 :
    rightMappingRealization.{u}.obj (joinLeftMapping p q) ⟶ joinLeftMapping p q :=
  coherentRightMappingProjection.{u}.app (joinLeftMapping p q)

/-- Arrow 2 of the HTT 4.1.1.6 chain: `|M|_{Q•} ⟶ Hom_{C[D]}(x, y)`, combining
`M ≅ Hom^R_D(x, y)` with `rightMappingComparison`. -/
def joinMappingChainArrow2 :
    rightMappingRealization.{u}.obj (joinLeftMapping p q) ⟶ joinMappingChainMiddle p q :=
  rightMappingRealization.{u}.map (joinLeftMappingIsoBridgeRightMapping p q).hom ≫
    rightMappingComparison (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)

/-- The literal opposite Q-realization map on `N^op`:
`|N^op|_{Q•} ⟶ Hom_{C[D]}(x, y)`, combining `N^op ≅ Hom^R_{D^op}(y, x)`,
`rightMappingComparison` on `D^op`, and `coherentRealizationOpHomIso`. -/
def joinMappingChainRightOpArrow3 :
    rightMappingRealization.{u}.obj (joinRightMapping p q).op ⟶ joinMappingChainMiddle p q :=
  rightMappingRealization.{u}.map (joinRightMappingOpIsoBridgeOpRightMapping p q).hom ≫
    rightMappingComparison
      (SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p q))
      (SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p q)) ≫
    (coherentRealizationOpHomIso
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)).hom

/-- The literal opposite Q-realization projection on `N^op`: `|N^op|_{Q•} ⟶ N^op`. -/
def joinMappingChainRightOpArrow4 :
    rightMappingRealization.{u}.obj (joinRightMapping p q).op ⟶ (joinRightMapping p q).op :=
  coherentRightMappingProjection.{u}.app (joinRightMapping p q).op

/-- Arrow 3 of the HTT Remark 4.1.1.6 chain in `SSet.{u}`: `Sd(N) ⟶ Hom_{C[D]}(x, y)`,
factoring through `Sd(N) ≅ Sd(N^op) ⟶ |N^op|_{Q•} ⟶ Hom_{C[D]}(x, y)`.
Here the printed |N|_{Q•} is replaced by Sd(N), because Q• has no cosimplicial map to its reversal
(`no_cosimplicial_rightMappingWeight_to_rev`). -/
def joinMappingChainArrow3 :
    SSet.sd.{u}.obj (joinRightMapping p q) ⟶ joinMappingChainMiddle p q :=
  sdOpNatIso.{u}.hom.app (joinRightMapping p q) ≫
    sdToRightMappingRealization.{u}.app (joinRightMapping p q).op ≫
    joinMappingChainRightOpArrow3 p q

/-- Arrow 4 of the HTT Remark 4.1.1.6 chain in `SSet.{u}`: `Sd(N) ⟶ N`, the last-vertex map.
Here the printed |N|_{Q•} is replaced by Sd(N), because Q• has no cosimplicial map to its reversal
(`no_cosimplicial_rightMappingWeight_to_rev`). -/
def joinMappingChainArrow4 :
    SSet.sd.{u}.obj (joinRightMapping p q) ⟶ joinRightMapping p q :=
  sdLastVertex.{u}.app (joinRightMapping p q)

/-- Arrow 3 factors literally through `joinMappingChainRightOpArrow3` on `N^op`. -/
theorem joinMappingChainArrow3_eq_factor :
    joinMappingChainArrow3 p q =
      sdOpNatIso.{u}.hom.app (joinRightMapping p q) ≫
        sdToRightMappingRealization.{u}.app (joinRightMapping p q).op ≫
        joinMappingChainRightOpArrow3 p q := by
  rfl

/-- Arrow 4 after `sdOpNatIso` factors through `joinMappingChainRightOpArrow4` on `N^op`. -/
theorem joinMappingChainRightOpArrow4_factor :
    sdToRightMappingRealization.{u}.app (joinRightMapping p q).op ≫
        joinMappingChainRightOpArrow4 p q =
      sdLastVertex.{u}.app (joinRightMapping p q).op :=
  NatTrans.congr_app sdToRightMappingRealization_comp_projection.{u} (joinRightMapping p q).op

/-- Induced map on the middle object `Hom_{C[D]}(x, y)` under simultaneous change of `(K, L, C, p, q)`. -/
def joinMappingChainMiddleChange
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    joinMappingChainMiddle p q ⟶ joinMappingChainMiddle p' q' :=
  realizedHomMap coherentRealization.{u} coherentRealizationObjectsIso.{u}
    (joinMappingBridgeMap p q a b c hp hq)
    (joinMappingBridgeMap_leftVertex p q a b c hp hq)
    (joinMappingBridgeMap_rightVertex p q a b c hp hq)

private theorem rightMappingComparison_eqToHom {X : SSet.{u}} {x x' y y' : X _⦋0⦌}
    (hx : x = x') (hy : y = y') :
    rightMappingRealization.{u}.map (eqToHom (by rw [hx, hy]) :
        rightMappingSpace x y ⟶ rightMappingSpace x' y') ≫
        rightMappingComparison x' y' =
      rightMappingComparison x y ≫
        eqToHom (by rw [hx, hy]) := by
  subst hx; subst hy; simp

private theorem realizedHomMap_eq_comp_eqToHom {X Y : SSet.{u}} (f : X ⟶ Y)
    {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    realizedHomMap coherentRealization.{u} coherentRealizationObjectsIso.{u} f rfl rfl ≫
        (eqToHom (by rw [hx, hy]) :
          realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u}
            (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ⟶
          realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u} x' y') =
      realizedHomMap coherentRealization.{u} coherentRealizationObjectsIso.{u} f hx hy := by
  subst hx; subst hy; simp

private theorem coherentRealizationOpHomIso_eqToHom {X : SSet.{u}} {x x' y y' : X _⦋0⦌}
    (hx : x = x') (hy : y = y') :
    (eqToHom (by rw [hy, hx]) :
        realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u}
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ⟶
        realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u}
          (SSet.opObjEquiv.symm y') (SSet.opObjEquiv.symm x')) ≫
        (coherentRealizationOpHomIso x' y').hom =
      (coherentRealizationOpHomIso x y).hom ≫
        (eqToHom (by rw [hx, hy]) :
          realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u} x y ⟶
          realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u} x' y') := by
  subst hx; subst hy; simp

/-- Arrow 1 is strictly natural in simultaneous changes of `(K, L, C, p, q)`. -/
theorem joinMappingChainArrow1_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    rightMappingRealization.{u}.map (joinLeftMappingChange p q a b c hp hq) ≫
        joinMappingChainArrow1 p' q' =
      joinMappingChainArrow1 p q ≫ joinLeftMappingChange p q a b c hp hq :=
  coherentRightMappingProjection.{u}.naturality (joinLeftMappingChange p q a b c hp hq)

/-- Arrow 2 is strictly natural in simultaneous changes of `(K, L, C, p, q)`. -/
theorem joinMappingChainArrow2_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    rightMappingRealization.{u}.map (joinLeftMappingChange p q a b c hp hq) ≫
        joinMappingChainArrow2 p' q' =
      joinMappingChainArrow2 p q ≫ joinMappingChainMiddleChange p q a b c hp hq := by
  dsimp only [joinMappingChainArrow2, joinMappingChainMiddleChange]
  rw [← Category.assoc, ← Functor.map_comp,
    joinLeftMappingIsoBridgeRightMapping_naturality p q a b c hp hq,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    rightMappingComparison_eqToHom
      (joinMappingBridgeMap_leftVertex p q a b c hp hq)
      (joinMappingBridgeMap_rightVertex p q a b c hp hq),
    ← Category.assoc (rightMappingRealization.{u}.map (rightMappingSpaceMap _ _ _)),
    rightMappingComparison_naturality, Category.assoc,
    realizedHomMap_eq_comp_eqToHom (joinMappingBridgeMap p q a b c hp hq)
      (joinMappingBridgeMap_leftVertex p q a b c hp hq)
      (joinMappingBridgeMap_rightVertex p q a b c hp hq),
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The opposite Q-realization map `joinMappingChainRightOpArrow3` is strictly natural. -/
theorem joinMappingChainRightOpArrow3_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    rightMappingRealization.{u}.map
        (SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq)) ≫
        joinMappingChainRightOpArrow3 p' q' =
      joinMappingChainRightOpArrow3 p q ≫ joinMappingChainMiddleChange p q a b c hp hq := by
  let f := joinMappingBridgeMap p q a b c hp hq
  let x := joinMappingBridgeLeftVertex p q
  let y := joinMappingBridgeRightVertex p q
  let x' := joinMappingBridgeLeftVertex p' q'
  let y' := joinMappingBridgeRightVertex p' q'
  have hx : f.app (op ⦋0⦌) x = x' := joinMappingBridgeMap_leftVertex p q a b c hp hq
  have hy : f.app (op ⦋0⦌) y = y' := joinMappingBridgeMap_rightVertex p q a b c hp hq
  have hfx : (SSet.opFunctor.map f).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
      SSet.opObjEquiv.symm x' := congrArg SSet.opObjEquiv.symm hx
  have hfy : (SSet.opFunctor.map f).app (op ⦋0⦌) (SSet.opObjEquiv.symm y) =
      SSet.opObjEquiv.symm y' := congrArg SSet.opObjEquiv.symm hy
  dsimp only [joinMappingChainRightOpArrow3, joinMappingChainMiddleChange]
  rw [← Category.assoc, ← Functor.map_comp,
    joinRightMappingOpIsoBridgeOpRightMapping_naturality p q a b c hp hq,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
  rw [← Category.assoc (rightMappingRealization.{u}.map (eqToHom _)),
    rightMappingComparison_eqToHom hfy hfx, Category.assoc,
    coherentRealizationOpHomIso_eqToHom hx hy,
    ← Category.assoc (rightMappingRealization.{u}.map (rightMappingSpaceMap _ _ _)),
    rightMappingComparison_naturality (SSet.opFunctor.map f)
      (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x),
    Category.assoc,
    ← Category.assoc (realizedHomMap coherentRealization.{u} coherentRealizationObjectsIso.{u}
      (SSet.opFunctor.map f) rfl rfl),
    coherentRealizationOpHomIso_natural f x y, Category.assoc,
    realizedHomMap_eq_comp_eqToHom f hx hy]
  simp only [Category.assoc]
  rfl

/-- The opposite Q-realization projection `joinMappingChainRightOpArrow4` is strictly natural. -/
theorem joinMappingChainRightOpArrow4_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    rightMappingRealization.{u}.map
        (SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq)) ≫
        joinMappingChainRightOpArrow4 p' q' =
      joinMappingChainRightOpArrow4 p q ≫
        SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq) :=
  coherentRightMappingProjection.{u}.naturality
    (SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq))

/-- Arrow 3 is strictly natural in simultaneous changes of `(K, L, C, p, q)`. -/
theorem joinMappingChainArrow3_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    SSet.sd.{u}.map (joinRightMappingChange p q a b c hp hq) ≫
        joinMappingChainArrow3 p' q' =
      joinMappingChainArrow3 p q ≫ joinMappingChainMiddleChange p q a b c hp hq := by
  dsimp only [joinMappingChainArrow3]
  rw [← Category.assoc, sdOpNatIso.{u}.hom.naturality (joinRightMappingChange p q a b c hp hq),
    Category.assoc]
  dsimp only [Functor.comp_map]
  rw [← Category.assoc (SSet.sd.{u}.map _),
    sdToRightMappingRealization.{u}.naturality
      (SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq)),
    Category.assoc, joinMappingChainRightOpArrow3_naturality p q a b c hp hq]
  simp only [Category.assoc]

/-- Arrow 4 is strictly natural in simultaneous changes of `(K, L, C, p, q)`. -/
theorem joinMappingChainArrow4_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    SSet.sd.{u}.map (joinRightMappingChange p q a b c hp hq) ≫
        joinMappingChainArrow4 p' q' =
      joinMappingChainArrow4 p q ≫ joinRightMappingChange p q a b c hp hq :=
  sdLastVertex.{u}.naturality (joinRightMappingChange p q a b c hp hq)

/-! ### Geometric weak equivalences of all four arrows -/

/-- Arrow 1 is a geometric weak equivalence unconditionally. -/
theorem joinMappingChainArrow1_geometricWeakEquivalence :
    simplicialGeometricWeakEquivalences (joinMappingChainArrow1 p q) :=
  coherentRightMappingProjection_geometricWeakEquivalence (joinLeftMapping p q)

/-- Arrow 2 is a geometric weak equivalence whenever `C` is a quasicategory. -/
theorem joinMappingChainArrow2_geometricWeakEquivalence [C.Quasicategory] :
    simplicialGeometricWeakEquivalences (joinMappingChainArrow2 p q) := by
  have : (joinMappingBridge p q).Quasicategory := quasicategory_joinMappingBridge p q
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _)
    (forall_simplicialGeometricWeakEquivalences_rightMappingComparison
      (joinMappingBridge p q)
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q))

/-- The opposite Q-realization map `joinMappingChainRightOpArrow3` is a geometric weak equivalence
whenever `C` is a quasicategory. -/
theorem joinMappingChainRightOpArrow3_geometricWeakEquivalence [C.Quasicategory] :
    simplicialGeometricWeakEquivalences (joinMappingChainRightOpArrow3 p q) := by
  have : (joinMappingBridge p q).Quasicategory := quasicategory_joinMappingBridge p q
  have : (joinMappingBridge p q).op.Quasicategory := quasicategory_op
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (forall_simplicialGeometricWeakEquivalences_rightMappingComparison
        (joinMappingBridge p q).op
        (SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p q))
        (SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p q)))
      (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _))

/-- The opposite Q-realization projection `joinMappingChainRightOpArrow4` is a geometric weak
equivalence unconditionally. -/
theorem joinMappingChainRightOpArrow4_geometricWeakEquivalence :
    simplicialGeometricWeakEquivalences (joinMappingChainRightOpArrow4 p q) :=
  coherentRightMappingProjection_geometricWeakEquivalence (joinRightMapping p q).op

/-- Arrow 3 is a geometric weak equivalence whenever `C` is a quasicategory. -/
theorem joinMappingChainArrow3_geometricWeakEquivalence [C.Quasicategory] :
    simplicialGeometricWeakEquivalences (joinMappingChainArrow3 p q) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_sdToRightMappingRealization _)
      (joinMappingChainRightOpArrow3_geometricWeakEquivalence p q))

/-- Arrow 4 is a geometric weak equivalence unconditionally. -/
theorem joinMappingChainArrow4_geometricWeakEquivalence :
    simplicialGeometricWeakEquivalences (joinMappingChainArrow4 p q) :=
  simplicialGeometricWeakEquivalences_sdLastVertex (joinRightMapping p q)

/-! ### Induced isomorphism in `KanHomotopyCategory` -/

open KanHomotopyCategory

/-- Canonical isomorphism `X ≅ toKanHomotopyCategory.obj X.obj` for any Kan homotopy type `X`. -/
def kanObjUnitIso (X : KanHomotopyCategory.{u}) :
    X ≅ toKanHomotopyCategory.obj X.obj := by
  let i := classOf (X := X) (Y := replacementClassObj X.obj) (kanReplacementUnit.app X.obj)
  have : IsIso i := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_kanReplacementUnit X.obj)
  exact @asIso _ _ _ _ i this

theorem kanObjUnitIso_naturality {X Y : KanHomotopyCategory.{u}} (f : X.obj ⟶ Y.obj) :
    classOf (X := X) (Y := Y) f ≫ (kanObjUnitIso Y).hom =
      (kanObjUnitIso X).hom ≫ toKanHomotopyCategory.map f := by
  dsimp only [kanObjUnitIso, asIso_hom]
  exact congrArg (classOf (X := X) (Y := replacementClassObj Y.obj))
    (kanReplacementUnit.naturality f)

/-- The isomorphism `kanJoinLeftMapping p q ≅ kanJoinRightMapping p q` in `KanHomotopyCategory`
induced by the four-arrow weak-equivalence chain of HTT Remark 4.1.1.6. -/
def joinMappingFourArrowIso [C.Quasicategory] :
    kanJoinLeftMapping p q ≅ kanJoinRightMapping p q := by
  haveI : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow1_geometricWeakEquivalence p q)
  haveI : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow2 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow2_geometricWeakEquivalence p q)
  haveI : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow3_geometricWeakEquivalence p q)
  haveI : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow4 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow4_geometricWeakEquivalence p q)
  exact kanObjUnitIso (kanJoinLeftMapping p q) ≪≫
    (asIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p q))).symm ≪≫
    asIso (toKanHomotopyCategory.map (joinMappingChainArrow2 p q)) ≪≫
    (asIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p q))).symm ≪≫
    asIso (toKanHomotopyCategory.map (joinMappingChainArrow4 p q)) ≪≫
    (kanObjUnitIso (kanJoinRightMapping p q)).symm

/-- Explicit formula for the underlying morphism of `joinMappingFourArrowIso`. -/
theorem joinMappingFourArrowIso_hom [C.Quasicategory]
    [IsIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p q))]
    [IsIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p q))] :
    (joinMappingFourArrowIso p q).hom =
      (kanObjUnitIso (kanJoinLeftMapping p q)).hom ≫
        inv (toKanHomotopyCategory.map (joinMappingChainArrow1 p q)) ≫
        toKanHomotopyCategory.map (joinMappingChainArrow2 p q) ≫
        inv (toKanHomotopyCategory.map (joinMappingChainArrow3 p q)) ≫
        toKanHomotopyCategory.map (joinMappingChainArrow4 p q) ≫
        (kanObjUnitIso (kanJoinRightMapping p q)).inv := by
  dsimp only [joinMappingFourArrowIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]

/-- The four-arrow chain isomorphism in `KanHomotopyCategory` is natural in simultaneous
changes of `(K, L, C, p, q)`. -/
theorem joinMappingFourArrowIso_naturality [C.Quasicategory] [C'.Quasicategory]
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C') {p' : K' ⟶ C'} {q' : L' ⟶ C'}
    (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    classOf (X := kanJoinLeftMapping p q) (Y := kanJoinLeftMapping p' q')
        (joinLeftMappingChange p q a b c hp hq) ≫ (joinMappingFourArrowIso p' q').hom =
      (joinMappingFourArrowIso p q).hom ≫
        classOf (X := kanJoinRightMapping p q) (Y := kanJoinRightMapping p' q')
          (joinRightMappingChange p q a b c hp hq) := by
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow1_geometricWeakEquivalence p q)
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p' q')) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow1_geometricWeakEquivalence p' q')
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow2 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow2_geometricWeakEquivalence p q)
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow2 p' q')) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow2_geometricWeakEquivalence p' q')
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow3_geometricWeakEquivalence p q)
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p' q')) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow3_geometricWeakEquivalence p' q')
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow4 p q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow4_geometricWeakEquivalence p q)
  have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow4 p' q')) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (joinMappingChainArrow4_geometricWeakEquivalence p' q')
  let e1 := asIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p q))
  let e1' := asIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p' q'))
  let e2 := asIso (toKanHomotopyCategory.map (joinMappingChainArrow2 p q))
  let e2' := asIso (toKanHomotopyCategory.map (joinMappingChainArrow2 p' q'))
  let e3 := asIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p q))
  let e3' := asIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p' q'))
  let e4 := asIso (toKanHomotopyCategory.map (joinMappingChainArrow4 p q))
  let e4' := asIso (toKanHomotopyCategory.map (joinMappingChainArrow4 p' q'))
  have h1 : toKanHomotopyCategory.map (joinLeftMappingChange p q a b c hp hq) ≫ e1'.inv =
      e1.inv ≫ toKanHomotopyCategory.map
        (rightMappingRealization.{u}.map (joinLeftMappingChange p q a b c hp hq)) := by
    apply (cancel_epi e1.hom).1
    apply (cancel_mono e1'.hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    simp only [e1, e1', asIso_hom, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map
      (joinMappingChainArrow1_naturality p q a b c hp hq).symm
  have h2 : toKanHomotopyCategory.map
        (rightMappingRealization.{u}.map (joinLeftMappingChange p q a b c hp hq)) ≫ e2'.hom =
      e2.hom ≫ toKanHomotopyCategory.map (joinMappingChainMiddleChange p q a b c hp hq) := by
    simp only [e2, e2', asIso_hom, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map
      (joinMappingChainArrow2_naturality p q a b c hp hq)
  have h3 : toKanHomotopyCategory.map (joinMappingChainMiddleChange p q a b c hp hq) ≫ e3'.inv =
      e3.inv ≫ toKanHomotopyCategory.map
        (SSet.sd.{u}.map (joinRightMappingChange p q a b c hp hq)) := by
    apply (cancel_epi e3.hom).1
    apply (cancel_mono e3'.hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    simp only [e3, e3', asIso_hom, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map
      (joinMappingChainArrow3_naturality p q a b c hp hq).symm
  have h4 : toKanHomotopyCategory.map
        (SSet.sd.{u}.map (joinRightMappingChange p q a b c hp hq)) ≫ e4'.hom =
      e4.hom ≫ toKanHomotopyCategory.map (joinRightMappingChange p q a b c hp hq) := by
    simp only [e4, e4', asIso_hom, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map
      (joinMappingChainArrow4_naturality p q a b c hp hq)
  have hR : toKanHomotopyCategory.map (joinRightMappingChange p q a b c hp hq) ≫
        (kanObjUnitIso (kanJoinRightMapping p' q')).inv =
      (kanObjUnitIso (kanJoinRightMapping p q)).inv ≫
        classOf (X := kanJoinRightMapping p q) (Y := kanJoinRightMapping p' q')
          (joinRightMappingChange p q a b c hp hq) := by
    apply (cancel_epi (kanObjUnitIso (kanJoinRightMapping p q)).hom).1
    apply (cancel_mono (kanObjUnitIso (kanJoinRightMapping p' q')).hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact (kanObjUnitIso_naturality (X := kanJoinRightMapping p q)
      (Y := kanJoinRightMapping p' q') (joinRightMappingChange p q a b c hp hq)).symm
  dsimp only [joinMappingFourArrowIso, Iso.trans_hom, Iso.symm_hom]
  change classOf (X := kanJoinLeftMapping p q) (Y := kanJoinLeftMapping p' q')
      (joinLeftMappingChange p q a b c hp hq) ≫
      (kanObjUnitIso (kanJoinLeftMapping p' q')).hom ≫
      e1'.inv ≫ e2'.hom ≫ e3'.inv ≫ e4'.hom ≫
      (kanObjUnitIso (kanJoinRightMapping p' q')).inv =
    ((kanObjUnitIso (kanJoinLeftMapping p q)).hom ≫
      e1.inv ≫ e2.hom ≫ e3.inv ≫ e4.hom ≫
      (kanObjUnitIso (kanJoinRightMapping p q)).inv) ≫
      classOf (X := kanJoinRightMapping p q) (Y := kanJoinRightMapping p' q')
        (joinRightMappingChange p q a b c hp hq)
  rw [← Category.assoc, kanObjUnitIso_naturality,
    Category.assoc, ← Category.assoc _ e1'.inv, h1,
    Category.assoc, Category.assoc, ← Category.assoc _ e2'.hom, h2,
    Category.assoc, Category.assoc, ← Category.assoc _ e3'.inv, h3,
    Category.assoc, Category.assoc, ← Category.assoc _ e4'.hom, h4,
    Category.assoc, Category.assoc, hR]
  simp only [Category.assoc]

end FourArrowChain

end

end HigherToposTheory
