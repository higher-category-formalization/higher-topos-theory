module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter6.FiberwiseEquivalences
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.LargeSheafificationFibers
public import HigherToposTheory.Chapter6.PullbackObjects
public import HigherToposTheory.Chapter6.ToposRepresentability
public import HigherToposTheory.Chapter7.YonedaPathComponents

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Étale representability transport and generator test (toward HTT Lemma 6.3.5.25)

This module formalizes the local representability, pullback-pasting transport, objectwise fiber
identification, and generator test steps toward
[HTT Lemma 6.3.5.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(April 9, 2017, printed pp. 630–631) on the mounted `LTop` / `lTopSheaves` / `largeSheaves` API.

Given a morphism `α : F ⟶ G` in `Shv̂(LTopᵒᵖ) = lTopSheaves.{u}` that is universal
(`IsUniversalLTopSheafMorphism.{u} α`, HTT Definition 6.3.5.22) and has essentially `u`-small
homotopy fibers at every ∞-topos in `LTop.{u}` (`HasEssentiallySmallFibersOnLTop.{u} α`):

1. **Local representability of the fiber sheaf `W = F_X ×_{G_X} 1`**:
   For every ∞-topos `X`, final object `t` of `largeSheaves.{u} X`, and section `η : t ⟶ G_X`,
   every pullback square computing `W = F_X ×_{G_X} t` has essentially `u`-small values at every
   vertex of `X` (`isEssentiallySmallSpace_fiberSheaf_eval`), hence `W` is represented by an
   object `U : X _⦋0⦌` (`exists_representingObject_of_fiberPullbackSquare`). We also realize every
   component of `G_X(t_X)` at a final object `t_X` of `X` by a section out of `j_X(t_X)`
   (`exists_section_of_component`).
2. **Pullback-pasting transport along every geometric morphism `f : Y ⟶ X`**:
   Writing `L = (largeGeometricMorphism f).inverseImage`, `R = largeDirectImage f`, and
   `θ = lTopBaseChangeComparison f`, pasting `s ≫ L` with `inducedLTopSquare f α` proves that
   `L W` is the pullback of `α_Y` along `θ_G ∘ Lη` (`exists_transportedPullbackSquare`) and is
   represented by `f^* U` (`nonempty_iso_transportedRepresenting`). We also package comparison on
   a common cospan (`exists_comparison_of_commonCospan`) and invertibility of any coherent
   pullback comparison (`isIso_of_coherentPullbackComparison`).
3. **Objectwise fiber identification with `Map_Y(V, f^* U)`**:
   Evaluating the transported pullback square at any vertex `V : Y _⦋0⦌` exhibits
   `(evalLargeSheaf Y V) (L W)` as the homotopy fiber of `α(χ_Y V)` over the evaluated transported
   section, and identifies it objectwise in `spaces.{u + 1}.HomotopyCategory` with
   `rightMappingSpace V (f^* U)` (`exists_objectwiseFiberIso_rightMappingSpace`).
4. **The generator test**:
   Writing `E_U(B) = π₀(B(U))` (`evalLargeSheafπ₀ X U`), `E_U ∘ R = E_{f^* U}` strictly
   (`largeDirectImage_comp_evalLargeSheafπ₀`). Given a corepresenting generator `q ∈ E_U(W)` and a
   counit `ε` witnessing `lTopBaseChangeComparison_adjunct f`, the transported element
   `r = E_U(unit_W)(q) ∈ E_{f^* U}(L W)` corepresents `E_{f^* U}` on `ho(largeSheaves Y)`, makes
   the unique homotopy-category map `j_Y(f^* U) ⟶ L W` carrying the Yoneda generator to `r` an
   isomorphism, and satisfies
   `E_{f^* U}(θ_F ∘ Lv)(r) = E_U(D_{f, F})(E_U(v) q)`
   (`exists_transportedGenerator_corepresentable_and_tautological`), where `E_U(D_{f, F})` agrees
   with `F` evaluated on the `etaleSliceComparison f` edge at `U`
   (`directImageComparison_evalLargeSheaf_edge`).

## Attribution

- **u9lyfish**: the native pullback-pasting transport (`transport`), common-cospan and coherent
  pullback comparisons (`compare_sides`, `compare_coherent`), objectwise fiber identification
  (`at_original_arrow`), and generator test (`tautological`, `direct_at`) follow the verified route
  posted on Hub `#3650`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8131242486
- **Yonoha**: the local-fiber representability and moving-mate receiver architecture follows the
  analysis posted on Hub `#3650`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8031619232
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint leftCylinderEndpoint exists_edge_of_homotopyCategory_hom
   rightMappingSpace rightMappingSpace_kanComplex toKanHomotopyCategory
   isIso_toKanHomotopyCategory_map_iff_of_kan HasSimplicialHomotopyInverse
   kanComplex_standardPoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (compStruct_of_homMk_comp_eq)
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
  (IsCartesianHom isCartesianHom_homMk_iff isCartesianHom_of_isIso
   sourceMap homEdge homEdge_yoneda homEdge_naturality)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentabilityTransport

noncomputable section

/-! ### Section 1: Evaluation functors, small-fiber predicate, and terminal large sheaves -/

/-- Source vertex of a 1-simplex `e : Δ[1] ⟶ C`. -/
abbrev edgeSrc {C : SSet.{u + 2}} (e : (Δ[1] : SSet.{u + 2}) ⟶ C) : C _⦋0⦌ :=
  C.δ (1 : Fin 2) (SSet.yonedaEquiv e)

/-- Target vertex of a 1-simplex `e : Δ[1] ⟶ C`. -/
abbrev edgeTgt {C : SSet.{u + 2}} (e : (Δ[1] : SSet.{u + 2}) ⟶ C) : C _⦋0⦌ :=
  C.δ (0 : Fin 2) (SSet.yonedaEquiv e)

/-- The edge in `largeSheaves.{u} X` obtained by restricting `α : Δ[1] ⟶ lTopSheaves.{u}` along
`lTopSheafRestriction.{u} hX`. -/
@[expose] def lTopEdgeRestricted (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (largeSheaves.{u} X : SSet.{u + 2}).Edge
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeSrc α))
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α)) :=
  (SSet.Edge.mk' (SSet.yonedaEquiv α)).map (lTopSheafRestriction.{u} hX)

/-- The edge in `spaces.{u + 1}` obtained by evaluating a morphism `α : Δ[1] ⟶ lTopSheaves.{u}`
at an ∞-topos vertex `Z : LTop.{u} _⦋0⦌`. -/
@[expose] def lTopEdgeAt (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    spaces.{u + 1}.Edge
      ((lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌) (edgeSrc α))
      ((lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt α)) :=
  (SSet.Edge.mk' (SSet.yonedaEquiv α)).map (lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1})

/-- **Small-fiber hypothesis of HTT Lemma 6.3.5.25.** A morphism `α : Δ[1] ⟶ lTopSheaves.{u}` has
essentially `u`-small homotopy fibers on `LTop.{u}` if for every vertex `Z ∈ LTop.{u}` and every
base point `b` in the target space `G(Z)`, the homotopy fiber of `α(Z)` over `b` is essentially
`u`-small (`HasEssentiallySmallFiberAt`). -/
@[expose] def HasEssentiallySmallFibersOnLTop
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) : Prop :=
  ∀ (Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (b : (spaces.vertexEquiv
      ((lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt α))).obj _⦋0⦌),
    HasEssentiallySmallFiberAt.{u} (spacesHom (lTopEdgeAt.{u} α Z)).hom b

theorem hasEssentiallySmallFibersOnLTop_iff_cardinalSmall
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    HasEssentiallySmallFibersOnLTop.{u} α ↔
      ∀ Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        HasEssentiallyCardinalSmallFibers Cardinal.univ.{u, u + 1} (lTopEdgeAt.{u} α Z) := by
  refine forall_congr' fun Z ↦ ?_
  exact (hasEssentiallyCardinalSmallFibers_univ_iff_forall_hasEssentiallySmallFiberAt
    (lTopEdgeAt.{u} α Z)).symm

/-- Evaluation of large-space sheaves on `X` at a vertex `v : X _⦋0⦌`. -/
@[expose] def evalLargeSheaf (X : SSet.{u + 1}) (v : X _⦋0⦌) :
    (largeSheaves.{u} X : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (largeSheaves.{u} X).ι ≫ evalAtVertex (printedYonedaEvaluationVertex v) spaces.{u + 1}

/-- The `π₀`-evaluation functor `E_v(B) = π₀(B(v))` on `ho(largeSheaves X)`. -/
@[expose] def evalLargeSheafπ₀ (X : SSet.{u + 1}) (v : X _⦋0⦌) :
    SSet.HomotopyCategory (largeSheaves.{u} X : SSet.{u + 2}) ⥤ Type (u + 1) :=
  SSet.mapHomotopyCategory (evalLargeSheaf.{u} X v) ⋙ spacesπ₀.{u + 1}

/-- The Yoneda object `j_X(U) = (smallToLargeSheaves X)(U)` in `largeSheaves.{u} X`. -/
abbrev smallToLargeSheavesObj (X : SSet.{u + 1}) [X.Quasicategory] (U : X _⦋0⦌) :
    (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌ :=
  (smallToLargeSheaves.{u} X).app (op ⦋0⦌) (ULift.up U)

/-- The opposite-lifted vertex of `X` in `((SSet.uliftFunctor X).op)_0`, matching the domain of
`etaleSliceFunctor`. -/
abbrev etaleSliceVertex {X : SSet.{u + 1}} (v : X _⦋0⦌) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (ULift.up v)

private theorem pre_comp_evalAtVertex_local {A B D : SSet.{u + 2}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (pre f).app D ≫ evalAtVertex a D = evalAtVertex (f.app (op ⦋0⦌) a) D := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre f).app D), uncurry_pre_app, uncurry_id_eq_ev,
    ← Category.assoc]
  have h : lift (SSet.const a) (𝟙 ((ihom B).obj D)) ≫ (f ▷ (ihom B).obj D) =
      lift (SSet.const (f.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj D)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [h, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the restriction `F_X` at `v : X _⦋0⦌` strictly equals evaluating `F` at the slice
object `χ_X(v) ∈ LTop.{u}`. -/
@[reassoc]
theorem lTopSheafRestriction_comp_evalLargeSheaf {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (v : X _⦋0⦌) :
    lTopSheafRestriction.{u} hX ≫ evalLargeSheaf.{u} X v =
      lTopSheaves.{u}.ι ≫
        evalAtVertex ((etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex v))
          spaces.{u + 1} := by
  dsimp only [evalLargeSheaf]
  rw [← Category.assoc, lTopSheafRestriction_ι, Category.assoc]
  exact congrArg (lTopSheaves.{u}.ι ≫ ·)
    (pre_comp_evalAtVertex_local (etaleSliceFunctor hX) (etaleSliceVertex v))

/-- Strict identity `f̂_* ≫ ev_v = ev_{f^* v}` on `largeSheaves`. -/
@[reassoc]
theorem largeDirectImage_comp_evalLargeSheaf {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (v : X _⦋0⦌) :
    largeDirectImage.{u} f ≫ evalLargeSheaf.{u} X v =
      evalLargeSheaf.{u} Y (f.inverseImage.app (op ⦋0⦌) v) := by
  dsimp only [evalLargeSheaf]
  rw [← Category.assoc, largeDirectImage_ι, Category.assoc]
  exact congrArg ((largeSheaves.{u} Y).ι ≫ ·)
    (pre_comp_evalAtVertex_local
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map f.inverseImage))
      (printedYonedaEvaluationVertex v))

/-- Strict functor identity `E_v ∘ R = E_{f^* v}` on `ho(largeSheaves)`. -/
theorem largeDirectImage_comp_evalLargeSheafπ₀ {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (v : X _⦋0⦌) :
    SSet.mapHomotopyCategory (largeDirectImage.{u} f) ⋙ evalLargeSheafπ₀.{u} X v =
      evalLargeSheafπ₀.{u} Y (f.inverseImage.app (op ⦋0⦌) v) := by
  dsimp only [evalLargeSheafπ₀]
  rw [← Functor.assoc]
  have hmap : SSet.mapHomotopyCategory (largeDirectImage.{u} f) ⋙
      SSet.mapHomotopyCategory (evalLargeSheaf.{u} X v) =
      SSet.mapHomotopyCategory (largeDirectImage.{u} f ≫ evalLargeSheaf.{u} X v) := by
    change ((SSet.hoFunctor.map (largeDirectImage.{u} f)).toFunctor ⋙
      (SSet.hoFunctor.map (evalLargeSheaf.{u} X v)).toFunctor) =
      (SSet.hoFunctor.map (largeDirectImage.{u} f ≫ evalLargeSheaf.{u} X v)).toFunctor
    rw [SSet.hoFunctor.map_comp]
    rfl
  rw [hmap, largeDirectImage_comp_evalLargeSheaf]

/-- `evalLargeSheaf X v` preserves all `(u + 1)`-small limit diagrams. -/
theorem isLimitDiagram_comp_evalLargeSheaf (X : SSet.{u + 1}) (v : X _⦋0⦌)
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K]
    {q : simplicialLeftCone K ⟶ (largeSheaves.{u} X : SSet.{u + 2})} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ evalLargeSheaf.{u} X v) :=
  (isLimitDiagram_largeSheaves_iff q).1 hq (printedYonedaEvaluationVertex v)

/-- `evalLargeSheaf X v` is left exact. -/
theorem isLeftExact_evalLargeSheaf (X : SSet.{u + 1}) (v : X _⦋0⦌) :
    IsLeftExact (evalLargeSheaf.{u} X v) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_largeSheaves X) _).2 fun K _ q hq ↦ ?_
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ inferInstance
  exact isLimitDiagram_comp_evalLargeSheaf X v hq

/-- `evalLargeSheaf X v` preserves pullback squares. -/
theorem isPullbackSquare_comp_evalLargeSheaf (X : SSet.{u + 1}) (v : X _⦋0⦌)
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hs : IsPullbackSquare s) :
    IsPullbackSquare (s ≫ evalLargeSheaf.{u} X v) :=
  isPullbackSquare_postcomp_of_isLeftExact (isLeftExact_evalLargeSheaf X v) hs

/-- `evalLargeSheaf X v` preserves final objects. -/
theorem isFinal_evalLargeSheaf (X : SSet.{u + 1}) (v : X _⦋0⦌)
    {t : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (ht : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) t) :
    IsFinal spaces.{u + 1} ((evalLargeSheaf.{u} X v).app (op ⦋0⦌) t) :=
  (isLeftExact_evalLargeSheaf X v).isFinal_image ht

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv
    {A B : SSet.{u + 2}} (G : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B G)) =
      fst A (Δ[0] : SSet.{u + 2}) ≫ G := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀
  have h : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B G) = e.inv ≫ curry' G := by
    simp [SSet.functionSpaceVertexEquiv, e]
  rw [h, uncurry_natural_left, curry', uncurry_curry]
  have hcomp : A ◁ e.inv ≫ (ρ_ A).hom = fst A (Δ[0] : SSet.{u + 2}) := by
    change A ◁ e.inv ≫ fst A (𝟙_ SSet.{u + 2}) = fst A (Δ[0] : SSet.{u + 2})
    exact whiskerLeft_fst A e.inv
  rw [← Category.assoc, hcomp]

private theorem isSquareWithSides_postcomp {C D : SSet.{u + 2}} (F : C ⟶ D)
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : C.Edge x a} {xb : C.Edge x b} {ac : C.Edge a c} {bc : C.Edge b c}
    (hsq : IsSquareWithSides s xa xb ac bc) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← hsq.left, SSet.yonedaEquiv_symm_comp]; rfl
  · rw [← Category.assoc, ← hsq.top, SSet.yonedaEquiv_symm_comp]; rfl
  · rw [← Category.assoc, ← hsq.bottom, SSet.yonedaEquiv_symm_comp]; rfl
  · rw [← Category.assoc, ← hsq.right, SSet.yonedaEquiv_symm_comp]; rfl

/-- The constant large-space sheaf on `X` with value `onePointSpace.{u + 1}`. -/
@[expose] def terminalLargeSheaf (X : SSet.{u + 1}) : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌ :=
  ⟨SSet.functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) spaces.{u + 1}
      (SSet.const (spaces.ofKan onePointSpace.{u + 1})),
    (mem_largeSheaves_obj_zero X _).2 (by
      change LargeUniverseToposSheaves.PreservesSmallLimits.{u}
        ((SSet.functionSpaceVertexEquiv _ _).symm
          (SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan onePointSpace.{u + 1}))))
      rw [Equiv.symm_apply_apply]
      exact preservesSmallLimits_const_of_isFinal.{u, u + 2}
        (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj X)
        (isFinal_onePointSpace.{u + 1}))⟩

/-- `terminalLargeSheaf X` is a final object of `largeSheaves.{u} X`. -/
theorem isFinal_terminalLargeSheaf (X : SSet.{u + 1}) :
    IsFinal (largeSheaves.{u} X : SSet.{u + 2}) (terminalLargeSheaf.{u} X) := by
  let K : SSet.{u + 2} := (⊥ : (Δ[0] : SSet.{u + 2}).Subcomplex)
  have hKInit : Limits.IsInitial K := SSet.Subcomplex.isInitialBot
  let q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
    SSet.const (terminalLargeSheaf.{u} X)
  have hlim : IsLimitDiagram q := by
    apply isLimitDiagram_largeSheaves_of_evaluation
    intro x
    apply (isLimitDiagram_iff_isFinal_of_isInitial hKInit _).2
    have h1 : (SSet.const (terminalLargeSheaf.{u} X) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
        (largeSheaves.{u} X).ι ≫ evalAtVertex x spaces.{u + 1} =
        SSet.const (spaces.ofKan onePointSpace.{u + 1}) := by
      rw [← Category.assoc, comp_evalAtVertex]
      have hconst : (SSet.const (terminalLargeSheaf.{u} X) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
          (largeSheaves.{u} X).ι =
          SSet.yonedaEquiv.symm
            (SSet.functionSpaceVertexEquiv _ _
              (SSet.const (spaces.ofKan onePointSpace.{u + 1}))) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
        rfl
      rw [hconst, uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, ← Category.assoc,
        lift_fst, SSet.comp_const]
    have hptEq : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫
        q ≫ (largeSheaves.{u} X).ι ≫ evalAtVertex x spaces.{u + 1}) =
        spaces.ofKan onePointSpace.{u + 1} := by
      have hq' : simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q =
          SSet.const (terminalLargeSheaf.{u} X) := SSet.comp_const _ _
      rw [← Category.assoc, hq', h1, SSet.yonedaEquiv_const]
    rw [hptEq]
    exact isFinal_onePointSpace.{u + 1}
  have hfin := (isLimitDiagram_iff_isFinal_of_isInitial hKInit q).1 hlim
  have hq' : simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q =
      SSet.const (terminalLargeSheaf.{u} X) := SSet.comp_const _ _
  rw [hq', SSet.yonedaEquiv_const] at hfin
  exact hfin

/-! ### Section 2: Local fiber pullback `W = F_X ×_{G_X} 1` and representability by `U ∈ X` -/

private theorem isEssentiallySmallSpace_of_isFinal_spaces {z : spaces.{u + 1} _⦋0⦌}
    (hz : IsFinal spaces.{u + 1} z) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv z).obj := by
  obtain ⟨Z, rfl⟩ := spaces.vertexEquiv.symm.surjective z
  change IsFinal spaces.{u + 1} (spaces.ofKan Z) at hz
  obtain ⟨e_hom, h1, h0⟩ := hz.exists_hom (spaces.ofKan onePointSpace.{u + 1})
  let e : spaces.{u + 1}.Edge (spaces.ofKan onePointSpace.{u + 1}) (spaces.ofKan Z) :=
    SSet.Edge.mk e_hom h1 h0
  have heIso : IsIso (homMk e) := by
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      isFinal_onePointSpace.{u + 1}).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz).isTerminal_homotopyCategory
    exact isIso_of_isTerminal t₁ t₂ (homMk e)
  obtain ⟨f, hf⟩ : ∃ f : onePointSpace.{u + 1} ⟶ Z, e = spacesEdgeOfHom f :=
    ⟨_, (spacesEdgeOfHom_spacesHom e).symm⟩
  have hheq : HasSimplicialHomotopyInverse f.hom := by
    have : onePointSpace.{u + 1}.obj.KanComplex := onePointSpace.{u + 1}.property
    have : Z.obj.KanComplex := Z.property
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom]
    change IsTruncatedMorphism (-2) (spacesEdgeOfHom f)
    rw [← hf, isTruncatedMorphism_neg_two_iff_isIso]
    exact heIso
  have hptSmall : IsEssentiallySmallSpace.{u} (onePointSpace.{u + 1}.obj) := by
    refine ⟨onePointSpace.{u + 1}.obj, fun _ ↦ ?_, onePointSpace.{u + 1}.property,
      𝟙 _, simplicialGeometricWeakEquivalences.of_isIso _⟩
    exact ⟨PUnit.{u + 1}, ⟨Equiv.punitEquivPUnit⟩⟩
  rw [Equiv.apply_symm_apply]
  exact hptSmall.of_we (simplicialGeometricWeakEquivalences_of_homotopyInverse hheq)

/-- **Local fiber pullback existence.** For any `α : Δ[1] ⟶ lTopSheaves.{u}`, any ∞-topos `X`,
any vertex `t` of `largeSheaves.{u} X`, and any section `η : Edge t G_X`, there exists a
pullback square `s : Δ[1] ⊗ Δ[1] ⟶ largeSheaves.{u} X` computing the fiber sheaf
`W = F_X ×_{G_X} t` over `η`. -/
theorem exists_fiberPullbackSquare
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {t : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (η : (largeSheaves.{u} X : SSet.{u + 2}).Edge t
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))) :
    ∃ (W : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌)
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} X : SSet.{u + 2}))
      (p : (largeSheaves.{u} X : SSet.{u + 2}).Edge W t)
      (v : (largeSheaves.{u} X : SSet.{u + 2}).Edge W
        ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeSrc α))),
      IsPullbackSquare s ∧
        IsSquareWithSides s p v η (lTopEdgeRestricted.{u} α hX) := by
  have hCart : IsCartesianFibration (arrowEndpoint (largeSheaves.{u} X : SSet.{u + 2}) 1) :=
    isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op
      (admitsFiniteColimits_op_largeSheaves X)
  obtain ⟨W, p, v, s, hs, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides hCart η (lTopEdgeRestricted.{u} α hX)
  exact ⟨W, s, p, v, hs, hsq⟩

/-- **Pointwise smallness of the local fiber sheaf `W = F_X ×_{G_X} 1`.**
If `α` has essentially `u`-small homotopy fibers on `LTop.{u}`, then for every pullback square `s`
of `α_X` along a section `η : t ⟶ G_X` out of a final object `t` of `largeSheaves.{u} X`, every
value `W(x)` (`x : X _⦋0⦌`) is an essentially `u`-small space. -/
theorem isEssentiallySmallSpace_fiberSheaf_eval
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hSmall : HasEssentiallySmallFibersOnLTop.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {W t : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (ht : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) t)
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hs : IsPullbackSquare s)
    {p : (largeSheaves.{u} X : SSet.{u + 2}).Edge W t}
    {v : (largeSheaves.{u} X : SSet.{u + 2}).Edge W
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeSrc α))}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge t
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (hsq : IsSquareWithSides s p v η (lTopEdgeRestricted.{u} α hX))
    (x : X _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv ((evalLargeSheaf.{u} X x).app (op ⦋0⦌) W)).obj := by
  let ev := evalLargeSheaf.{u} X x
  let αX := lTopEdgeRestricted.{u} α hX
  let Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
    (etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex x)
  have hsEv : IsPullbackSquare (s ≫ ev) := isPullbackSquare_comp_evalLargeSheaf X x hs
  have hsqEv : IsSquareWithSides (s ≫ ev) (p.map ev) (v.map ev) (η.map ev) (αX.map ev) :=
    isSquareWithSides_postcomp ev hsq
  have htSmall : IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv (ev.app (op ⦋0⦌) t)).obj :=
    isEssentiallySmallSpace_of_isFinal_spaces (isFinal_evalLargeSheaf X x ht)
  have hEdgeEq : (αX.map ev).edge = (lTopEdgeAt.{u} α Z).edge := by
    dsimp only [αX, lTopEdgeRestricted, lTopEdgeAt, ev, Z]
    rw [SSet.Edge.map_edge, SSet.Edge.map_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge,
      ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc,
      lTopSheafRestriction_comp_evalLargeSheaf hX x]
  have hFib : ∀ b : (spaces.vertexEquiv (ev.app (op ⦋0⦌)
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α)))).obj _⦋0⦌,
      HasEssentiallySmallFiberAt.{u} (spacesHom (αX.map ev)).hom b := by
    have key : ∀ {a₁ b₁ a₂ b₂ : spaces.{u + 1} _⦋0⦌}
        (e₁ : spaces.{u + 1}.Edge a₁ b₁) (e₂ : spaces.{u + 1}.Edge a₂ b₂),
        e₁.edge = e₂.edge →
        (∀ y, HasEssentiallySmallFiberAt.{u} (spacesHom e₂).hom y) →
        ∀ y, HasEssentiallySmallFiberAt.{u} (spacesHom e₁).hom y := by
      intro a₁ b₁ a₂ b₂ e₁ e₂ he h₂
      have ha : a₁ = a₂ := e₁.src_eq.symm.trans ((congrArg (spaces.{u + 1}.δ 1) he).trans e₂.src_eq)
      have hb : b₁ = b₂ := e₁.tgt_eq.symm.trans ((congrArg (spaces.{u + 1}.δ 0) he).trans e₂.tgt_eq)
      subst ha; subst hb
      rw [SSet.Edge.ext he]
      exact h₂
    exact key (αX.map ev) (lTopEdgeAt.{u} α Z) hEdgeEq (hSmall Z)
  exact hsEv.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt hsqEv htSmall fun _ ↦ hFib _

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_printedCovariantYonedaRestriction_op_printedYonedaPresheaf
    {X : SSet.{u + 1}} [X.Quasicategory] (U : X _⦋0⦌) :
    AreHomotopic (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U : X.op _⦋0⦌))
      (printedYonedaPresheaf U) := by
  let Uf := SSet.uliftFunctor.{u + 2, u + 1}
  let e : X.op.op ≅ X := SSet.opFunctorCompOpFunctorIso.app X
  have : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : X.op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hAdj : IsQuasicategoryLeftAdjoint e.hom e.inv := isQuasicategoryLeftAdjoint_of_iso e
  have h1 := hAdj.areHomotopic_printedYonedaPresheaf U
  have hinv_comp : (SSet.opFunctorCompOpFunctorIso.app X.op).inv ≫ SSet.opFunctor.map e.hom =
      𝟙 X.op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  have h2 := h1.comp_left ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctorCompOpFunctorIso.app X.op).inv)
  have hLhsEq : (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctorCompOpFunctorIso.app X.op).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map e.hom) ≫ printedYonedaPresheaf U =
      printedYonedaPresheaf U := by
    rw [← Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, hinv_comp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  rw [hLhsEq] at h2
  have hEq : Uf.map (SSet.opFunctorCompOpFunctorIso.app X.op).inv ≫
      printedYonedaPresheaf (e.inv.app (op ⦋0⦌) U) =
      printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U : X.op _⦋0⦌) :=
    (printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf
      (SSet.opObjEquiv.symm U : X.op _⦋0⦌)).symm
  rw [hEq] at h2
  exact h2.symm

/-- **Representability of a pointwise-small large sheaf on an ∞-topos `X`.**
Any `W : (largeSheaves.{u} X) _⦋0⦌` whose values `(evalLargeSheaf X x) W` are essentially `u`-small
for all `x : X _⦋0⦌` is isomorphic in `(largeSheaves.{u} X).HomotopyCategory` to `j_X(U)` for some
`U : X _⦋0⦌`. -/
theorem exists_representingObject_of_essentiallySmall_largeSheaf
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (W : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌)
    (hSmall : ∀ x : X _⦋0⦌,
      IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv ((evalLargeSheaf.{u} X x).app (op ⦋0⦌) W)).obj) :
    let : X.Quasicategory := hX.quasicategory
    ∃ U : X _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk W ≅
        SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U)) := by
  let : X.Quasicategory := hX.quasicategory
  let isoOp := ToposRepresentability.uliftOpIso.{u + 1, u + 2} X
  let F : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⟶ spaces.{u + 1} :=
    isoOp.inv ≫ presheafMap X W.val
  have hLimW : LargeUniverseToposSheaves.PreservesSmallLimits.{u} (presheafMap X W.val) :=
    (mem_largeSheaves_obj_zero X W.val).1 W.property
  have hLim : LargeUniverseToposSheaves.PreservesSmallLimits.{u} F := by
    have : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff X).2 inferInstance
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff X.op).2 inferInstance
    intro K _ q hq
    have hqIso : IsLimitDiagram (q ≫ isoOp.inv) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso isoOp.inv) q).2 hq
    exact (congrArg IsLimitDiagram (Category.assoc q isoOp.inv (presheafMap X W.val))).mp
      (hLimW (q ≫ isoOp.inv) hqIso)
  have hVal (y : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌) :
      (evalLargeSheaf.{u} X (SSet.opObjEquiv y.down)).app (op ⦋0⦌) W =
        (presheafMap X W.val).app (op ⦋0⦌) y := by
    have hy : printedYonedaEvaluationVertex (SSet.opObjEquiv y.down) = y := by
      apply ULift.ext; exact Equiv.symm_apply_apply SSet.opObjEquiv y.down
    change (evalAtVertex (printedYonedaEvaluationVertex (SSet.opObjEquiv y.down))
      spaces.{u + 1}).app (op ⦋0⦌) W.val = _
    rw [hy]
    have hpt : (SSet.yonedaEquiv.symm W.val) ≫ evalAtVertex y spaces.{u + 1} =
        SSet.const ((presheafMap X W.val).app (op ⦋0⦌) y) := by
      rw [comp_evalAtVertex]
      have hw : W.val = SSet.functionSpaceVertexEquiv _ _ (presheafMap X W.val) :=
        (Equiv.apply_symm_apply _ _).symm
      conv_lhs => rw [hw]
      rw [uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    have hev := congrArg SSet.yonedaEquiv hpt
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at hev
    exact hev
  obtain ⟨U, hU⟩ := exists_representingObject_largeSpaceSheaf_of_essentiallySmall hX F hLim
    fun x ↦ by
      let y := isoOp.inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up x))
      exact (hVal y) ▸ hSmall (SSet.opObjEquiv y.down)
  have hIsoF : isoOp.hom ≫ F = presheafMap X W.val := by
    dsimp only [F]; rw [Iso.hom_inv_id_assoc]
  rw [hIsoF] at hU
  have hHom : AreHomotopic (presheafMap X W.val) (printedYonedaPresheaf U) :=
    hU.trans (areHomotopic_printedCovariantYonedaRestriction_op_printedYonedaPresheaf U)
  have hIsoPresheaf : Nonempty (SSet.HomotopyCategory.mk W.val ≅
      SSet.HomotopyCategory.mk (printedYonedaVertex U)) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hHom
    have hw : SSet.functionSpaceVertexEquiv _ _ (presheafMap X W.val) = W.val :=
      Equiv.apply_symm_apply _ _
    have hu : SSet.functionSpaceVertexEquiv _ _ (printedYonedaPresheaf U) = printedYonedaVertex U :=
      (printedYonedaPresheaf_asVertex U).symm
    rw [hw, hu] at hHom
    exact hHom
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFF : SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι :=
    isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hFF.ordinary
  obtain ⟨e⟩ := hIsoPresheaf
  have hTarget : (SSet.mapHomotopyCategory (largeSheaves.{u} X).ι).obj
      (SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U)) =
      SSet.HomotopyCategory.mk (printedYonedaVertex U) :=
    congrArg SSet.HomotopyCategory.mk
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (smallToLargeSheaves_ι X) (op ⦋0⦌))
        (ULift.up U : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌))
  exact ⟨U, ⟨ff.preimageIso (e ≪≫ eqToIso hTarget.symm)⟩⟩

/-- **Steps 2–3 of HTT Lemma 6.3.5.25.** For any `α : Δ[1] ⟶ lTopSheaves.{u}` with essentially
`u`-small homotopy fibers on `LTop.{u}`, any ∞-topos `X`, any final object `t` of
`largeSheaves.{u} X`, and any pullback square `s` of `α_X` along a section `η : t ⟶ G_X`, the
fiber sheaf `W` is represented by an object `U : X _⦋0⦌`. -/
theorem exists_representingObject_of_fiberPullbackSquare
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hSmall : HasEssentiallySmallFibersOnLTop.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {W t : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (ht : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) t)
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hs : IsPullbackSquare s)
    {p : (largeSheaves.{u} X : SSet.{u + 2}).Edge W t}
    {v : (largeSheaves.{u} X : SSet.{u + 2}).Edge W
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeSrc α))}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge t
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (hsq : IsSquareWithSides s p v η (lTopEdgeRestricted.{u} α hX)) :
    let : X.Quasicategory := hX.quasicategory
    ∃ U : X _⦋0⦌,
      Nonempty (SSet.HomotopyCategory.mk W ≅
        SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U)) :=
  exists_representingObject_of_essentiallySmall_largeSheaf hX W
    (isEssentiallySmallSpace_fiberSheaf_eval hSmall hX ht hs hsq)

/-! ### Section 3: Yoneda corepresentation on `largeSheaves` and realizing components by sections -/

/-- **Yoneda lemma on path components in `largeSheaves.{u} X`.**
The Yoneda image `j_X(U) = smallToLargeSheavesObj X U` corepresents the `π₀`-evaluation functor
`evalLargeSheafπ₀ X U` on `ho(largeSheaves X)`. -/
theorem nonempty_corepresentableBy_smallToLargeSheaves
    {X : SSet.{u + 1}} [X.Quasicategory] (U : X _⦋0⦌) :
    Nonempty ((evalLargeSheafπ₀.{u} X U).CorepresentableBy
      (SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U))) := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex (A := X) U
  have hFF : SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι :=
    isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hFF.ordinary
  have hObj : (SSet.mapHomotopyCategory (largeSheaves.{u} X).ι).obj
      (SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U)) =
      SSet.HomotopyCategory.mk (printedYonedaVertex U) :=
    congrArg SSet.HomotopyCategory.mk
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (smallToLargeSheaves_ι X) (op ⦋0⦌))
        (ULift.up U : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌))
  have hFunc : evalLargeSheafπ₀.{u} X U =
      SSet.mapHomotopyCategory (largeSheaves.{u} X).ι ⋙
        (SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}) ⋙
          spacesπ₀.{u + 1}) := by
    dsimp only [evalLargeSheafπ₀, evalLargeSheaf]
    rw [← Functor.assoc]
    have hmap : SSet.mapHomotopyCategory ((largeSheaves.{u} X).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}) =
        SSet.mapHomotopyCategory (largeSheaves.{u} X).ι ⋙
          SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1}) := by
      change (SSet.hoFunctor.map ((largeSheaves.{u} X).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex U) spaces.{u + 1})).toFunctor = _
      rw [SSet.hoFunctor.map_comp]; rfl
    rw [hmap]
  refine ⟨{
    homEquiv {B} :=
      (ff.homEquiv.trans (Iso.homCongr (eqToIso hObj) (Iso.refl _))).trans
        (Y.homEquiv.trans (Equiv.cast (congrArg (fun F ↦ F.obj B) hFunc.symm)))
    homEquiv_comp {B C} g f := by
      have hnat := Y.homEquiv_comp
        ((SSet.mapHomotopyCategory (largeSheaves.{u} X).ι).map g)
        ((eqToIso hObj).inv ≫ (SSet.mapHomotopyCategory (largeSheaves.{u} X).ι).map f)
      have hcast : ∀ {F₁ F₂ : SSet.HomotopyCategory (largeSheaves.{u} X : SSet.{u + 2}) ⥤
          Type (u + 1)} (h : F₁ = F₂) (k : B ⟶ C) (x : F₁.obj B),
          cast (congrArg (fun F ↦ F.obj C) h) (F₁.map k x) =
            F₂.map k (cast (congrArg (fun F ↦ F.obj B) h) x) := by
        rintro F₁ _ rfl _ _; rfl
      simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
        Functor.FullyFaithful.homEquiv_apply, Equiv.cast_apply]
      rw [Functor.map_comp, ← Category.assoc, hnat]
      exact hcast hFunc.symm g _ }⟩

/-- If `W` is isomorphic in `ho(largeSheaves X)` to `j_X(U)`, then `W` corepresents
`evalLargeSheafπ₀ X U` via a universal generator `q ∈ E_U(W)`. -/
theorem nonempty_corepresentableBy_of_iso_smallToLargeSheaves
    {X : SSet.{u + 1}} [X.Quasicategory] {W : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {U : X _⦋0⦌}
    (e : SSet.HomotopyCategory.mk W ≅ SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U)) :
    Nonempty ((evalLargeSheafπ₀.{u} X U).CorepresentableBy (SSet.HomotopyCategory.mk W)) := by
  obtain ⟨Y⟩ := nonempty_corepresentableBy_smallToLargeSheaves U
  refine ⟨{
    homEquiv {B} := (Iso.homCongr e (Iso.refl B)).trans Y.homEquiv
    homEquiv_comp {B C} g f := by
      simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
      rw [← Category.assoc]
      exact Y.homEquiv_comp g (e.inv ≫ f) }⟩

/-- If `tX` is a final object of an ∞-topos `X`, then `j_X(tX)` is a final object of
`largeSheaves.{u} X`. -/
theorem isFinal_smallToLargeSheavesObj {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : X _⦋0⦌} (htX : IsFinal X tX) :
    let : X.Quasicategory := hX.quasicategory
    IsFinal (largeSheaves.{u} X : SSet.{u + 2}) (smallToLargeSheavesObj.{u} X tX) := by
  let : X.Quasicategory := hX.quasicategory
  have htLift : IsFinal ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) (ULift.up tX) :=
    (isFinal_ulift_iff.{u + 1, u + 2} (x := tX)).2 htX
  exact (isLeftExact_smallToLargeSheaves X hX.admitsFiniteColimits_op).isFinal_image htLift

/-- **Realizing components by sections (`on_points`).**
For any ∞-topos `X`, final object `tX` of `X`, and sheaf `B : (largeSheaves.{u} X) _⦋0⦌`,
every path component `c ∈ E_{tX}(B) = π₀(B(tX))` is realized by a section edge
`η : Edge (j_X(tX)) B` out of the final sheaf `j_X(tX)` carrying the Yoneda generator to `c`. -/
theorem exists_section_of_component
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : X _⦋0⦌} (htX : IsFinal X tX)
    (B : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌) :
    let : X.Quasicategory := hX.quasicategory
    IsFinal (largeSheaves.{u} X : SSet.{u + 2}) (smallToLargeSheavesObj.{u} X tX) ∧
      ∃ q : (evalLargeSheafπ₀.{u} X tX).obj
          (SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X tX)),
        ∀ c : (evalLargeSheafπ₀.{u} X tX).obj (SSet.HomotopyCategory.mk B),
          ∃ η : (largeSheaves.{u} X : SSet.{u + 2}).Edge (smallToLargeSheavesObj.{u} X tX) B,
            (evalLargeSheafπ₀.{u} X tX).map (homMk η) q = c := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨Y⟩ := nonempty_corepresentableBy_smallToLargeSheaves tX
  refine ⟨isFinal_smallToLargeSheavesObj hX htX, Y.homEquiv (𝟙 _), fun c ↦ ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : (largeSheaves.{u} X : SSet.{u + 2}).Edge
      (smallToLargeSheavesObj.{u} X tX) B, homMk η = Y.homEquiv.symm c :=
    exists_edge_of_homotopyCategory_hom (Y.homEquiv.symm c)
  refine ⟨η, ?_⟩
  rw [hη, ← Y.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-! ### Section 4: Pullback-pasting transport, common-cospan comparison, and fiber equivalence -/

private theorem arrowVertex_ext_local {C : SSet.{u + 2}}
    {v w : ((ihom (Δ[1] : SSet.{u + 2})).obj C) _⦋0⦌}
    (h : (arrowVertexEdge v).edge = (arrowVertexEdge w).edge) : v = w := by
  rw [arrowVertexEdge_edge_eq, arrowVertexEdge_edge_eq] at h
  exact (arrowVertexEquiv C).injective (SSet.yonedaEquiv.injective h)

/-- The sides of `inducedLTopSquare.{u} f α`:
left = `L(α_X)`, top = `θ_F`, bottom = `θ_G`, right = `α_Y`. -/
theorem isSquareWithSides_inducedLTopSquare
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    let L := (largeGeometricMorphism.{u} f).inverseImage
    IsSquareWithSides
      (inducedLTopSquare.{u} f α)
      ((lTopEdgeRestricted.{u} α f.targetTopos).map L)
      (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeSrc α))
      (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeTgt α))
      (lTopEdgeRestricted.{u} α f.sourceTopos) := by
  intro L
  have hLeft : SSet.ι₀ ≫ inducedLTopSquare.{u} f α =
      α ≫ lTopSheafRestriction.{u} f.targetTopos ≫ L := inducedLTopSquare_top f α
  have hRight : SSet.ι₁ ≫ inducedLTopSquare.{u} f α =
      α ≫ lTopSheafRestriction.{u} f.sourceTopos := inducedLTopSquare_bottom f α
  have hEnd (i : Fin 2) (v : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌)
      (hv : SSet.const v = stdSimplex.δ (i.rev) ≫ α) :
      leftCylinderEndpoint i (Δ[1] : SSet.{u + 2}) ≫ inducedLTopSquare.{u} f α =
        SSet.yonedaEquiv.symm (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) v).edge := by
    rw [homEdge_yoneda]
    change leftCylinderEndpoint i (Δ[1] : SSet.{u + 2}) ≫
        (α ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ (lTopBaseChangeComparisonHomotopy.{u} f).h = _
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst, leftCylinderEndpoint, lift_fst_assoc]
      have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ i.rev := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.ext; intro j; fin_cases i <;> rfl
      rw [hδ, Category.assoc, ← hv, SSet.comp_const]
    · simp [leftCylinderEndpoint]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change SSet.yonedaEquiv.symm ((lTopEdgeRestricted.{u} α f.targetTopos).map L).edge =
      SSet.ι₀ ≫ inducedLTopSquare.{u} f α
    rw [hLeft]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.Edge.map_edge, lTopEdgeRestricted, SSet.Edge.map_edge,
      SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]
  · change SSet.yonedaEquiv.symm
        (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeSrc α)).edge =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ inducedLTopSquare.{u} f α
    refine (hEnd 0 (edgeSrc α) ?_).symm
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp]; rfl
  · change SSet.yonedaEquiv.symm
        (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeTgt α)).edge =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ inducedLTopSquare.{u} f α
    refine (hEnd 1 (edgeTgt α) ?_).symm
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp]; rfl
  · change SSet.yonedaEquiv.symm (lTopEdgeRestricted.{u} α f.sourceTopos).edge =
      SSet.ι₁ ≫ inducedLTopSquare.{u} f α
    rw [hRight]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, lTopEdgeRestricted, SSet.Edge.map_edge, SSet.Edge.mk'_edge,
      ← SSet.yonedaEquiv_comp]

/-- **Pullback pasting of adjacent squares in any quasicategory `C`.**
Given two pullback squares `s₁` and `s₂` sharing a middle vertical edge `bc : b ⟶ c`, there is an
outer pullback square `sq` whose left edge is `s₁`'s left edge, right edge is `s₂`'s right edge,
and whose top/bottom edges represent the homotopy-category composites `xb ≫ by'` and `ac ≫ cd`. -/
theorem exists_pastedPullbackSquare {C : SSet.{u + 2}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C}
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂)
    {x a b c y d : C _⦋0⦌}
    {xa : C.Edge x a} {xb : C.Edge x b} {ac : C.Edge a c} {bc : C.Edge b c}
    {by' : C.Edge b y} {cd : C.Edge c d} {yd : C.Edge y d}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc by' cd yd) :
    ∃ (sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C)
      (xy : C.Edge x y) (ad : C.Edge a d),
      IsPullbackSquare sq ∧
        IsSquareWithSides sq xa xy ad yd ∧
        homMk xy = homMk xb ≫ homMk by' ∧
        homMk ad = homMk ac ≫ homMk cd := by
  let : ((ihom (Δ[1] : SSet.{u + 2})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory Δ[1] C
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨z₀, z₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = z₀ := arrowVertex_ext_local (h₁₃.symm.trans h₂₀)
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₁
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    rw [hF₂, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₂
  obtain ⟨F₃, hF₃⟩ := exists_edge_of_homotopyCategory_hom (homMk F₁ ≫ homMk F₂)
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hF₃.symm
  have hC₃ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₃.edge) := by
    have h := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
      (SSet.yonedaEquiv.symm t.simplex) (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]; exact hC₂)).1 (by
          rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]; exact hC₁)
    rwa [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁] at h
  let sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C := uncurry (SSet.yonedaEquiv.symm F₃.edge)
  have hsqPb : IsPullbackSquare sq :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare (SSet.yonedaEquiv.symm F₃.edge)).1 hC₃
  have hSrc0 : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x :=
    (arrowVertexEdge v₀).src_eq.symm.trans ((congrArg (C.δ 1) h₁₀.symm).trans xa.src_eq)
  have hSrc1 : (arrowEndpoint C 1).app (op ⦋0⦌) v₀ = a :=
    (arrowVertexEdge v₀).tgt_eq.symm.trans ((congrArg (C.δ 0) h₁₀.symm).trans xa.tgt_eq)
  have hTgt0 : (arrowEndpoint C 0).app (op ⦋0⦌) z₁ = y :=
    (arrowVertexEdge z₁).src_eq.symm.trans ((congrArg (C.δ 1) h₂₃.symm).trans yd.src_eq)
  have hTgt1 : (arrowEndpoint C 1).app (op ⦋0⦌) z₁ = d :=
    (arrowVertexEdge z₁).tgt_eq.symm.trans ((congrArg (C.δ 0) h₂₃.symm).trans yd.tgt_eq)
  let xy : C.Edge x y :=
    SSet.Edge.mk (F₃.map (arrowEndpoint C 0)).edge
      ((F₃.map (arrowEndpoint C 0)).src_eq.trans hSrc0)
      ((F₃.map (arrowEndpoint C 0)).tgt_eq.trans hTgt0)
  let ad : C.Edge a d :=
    SSet.Edge.mk (F₃.map (arrowEndpoint C 1)).edge
      ((F₃.map (arrowEndpoint C 1)).src_eq.trans hSrc1)
      ((F₃.map (arrowEndpoint C 1)).tgt_eq.trans hTgt1)
  have hSides : IsSquareWithSides sq xa xy ad yd :=
    (isSquareWithSides_uncurry_edge F₃).of_edge_eq h₁₀ rfl rfl h₂₃
  have hComp0 : homMk xy = homMk xb ≫ homMk by' := by
    have hC := SSet.Edge.CompStruct.map t (arrowEndpoint C 0)
    have hC' : SSet.Edge.CompStruct xb by' xy :=
      SSet.Edge.CompStruct.mk hC.simplex
        (hC.d₂.trans h₁₁.symm) (hC.d₀.trans h₂₁.symm) hC.d₁
    exact (SSet.HomotopyCategory.homMk_comp_homMk hC').symm
  have hComp1 : homMk ad = homMk ac ≫ homMk cd := by
    have hC := SSet.Edge.CompStruct.map t (arrowEndpoint C 1)
    have hC' : SSet.Edge.CompStruct ac cd ad :=
      SSet.Edge.CompStruct.mk hC.simplex
        (hC.d₂.trans h₁₂.symm) (hC.d₀.trans h₂₂.symm) hC.d₁
    exact (SSet.HomotopyCategory.homMk_comp_homMk hC').symm
  exact ⟨sq, xy, ad, hsqPb, hSides, hComp0, hComp1⟩

/-- **Pullback-pasting transport (`transport`).**
Let `α : Δ[1] ⟶ lTopSheaves.{u}` be universal (`IsUniversalLTopSheafMorphism.{u} α`),
`f : GeometricMorphism.{u, u + 1} Y X`, and `L = (largeGeometricMorphism.{u} f).inverseImage`.
Given any pullback square `s` in `largeSheaves.{u} X` exhibiting `W` as the pullback of `α_X` along
`η : t ⟶ G_X` with `t` final, pasting `s ≫ L` with `inducedLTopSquare.{u} f α` produces a pullback
square `sq` in `largeSheaves.{u} Y` exhibiting `L W` as the pullback of `α_Y` along
`botComp : L t ⟶ G_Y` with `L t` final, `homMk topComp = homMk (v.map L) ≫ homMk θ_F`, and
`homMk botComp = homMk (η.map L) ≫ homMk θ_G`. -/
theorem exists_transportedPullbackSquare
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {W t : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (ht : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) t)
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hs : IsPullbackSquare s)
    {p : (largeSheaves.{u} X : SSet.{u + 2}).Edge W t}
    {v : (largeSheaves.{u} X : SSet.{u + 2}).Edge W
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeSrc α))}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge t
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    (hsq : IsSquareWithSides s p v η (lTopEdgeRestricted.{u} α f.targetTopos)) :
    let L := (largeGeometricMorphism.{u} f).inverseImage
    ∃ (sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} Y : SSet.{u + 2}))
      (topComp : (largeSheaves.{u} Y : SSet.{u + 2}).Edge (L.app (op ⦋0⦌) W)
        ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) (edgeSrc α)))
      (botComp : (largeSheaves.{u} Y : SSet.{u + 2}).Edge (L.app (op ⦋0⦌) t)
        ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) (edgeTgt α))),
      IsPullbackSquare sq ∧
        IsSquareWithSides sq (p.map L) topComp botComp (lTopEdgeRestricted.{u} α f.sourceTopos) ∧
        IsFinal (largeSheaves.{u} Y : SSet.{u + 2}) (L.app (op ⦋0⦌) t) ∧
        homMk topComp = homMk (v.map L) ≫
          homMk (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeSrc α)) ∧
        homMk botComp = homMk (η.map L) ≫
          homMk (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeTgt α)) := by
  intro L
  have hL : IsLeftExact L := (largeGeometricMorphism.{u} f).leftExact
  have hsL : IsPullbackSquare (s ≫ L) := isPullbackSquare_postcomp_of_isLeftExact hL hs
  have hsLSides := isSquareWithSides_postcomp L hsq
  have hInd : IsPullbackSquare (inducedLTopSquare.{u} f α) :=
    (isUniversalLTopSheafMorphism_iff.{u} α).1 hUniv X Y f
  have hIndSides := isSquareWithSides_inducedLTopSquare.{u} f α
  obtain ⟨sq, topComp, botComp, hPb, hSides, hTop, hBot⟩ :=
    exists_pastedPullbackSquare hsL hInd hsLSides hIndSides
  exact ⟨sq, topComp, botComp, hPb, hSides, hL.isFinal_image ht, hTop, hBot⟩

/-- **Transport of the representing object `U ↦ f^* U`.**
If `W ≅ j_X(U)` in `ho(largeSheaves X)`, then `L W ≅ j_Y(f^* U)` in `ho(largeSheaves Y)`. -/
theorem nonempty_iso_transportedRepresenting
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {W : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌} {U : X _⦋0⦌}
    (hW : let : X.Quasicategory := f.targetTopos.quasicategory
      SSet.HomotopyCategory.mk W ≅ SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U)) :
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    Nonempty (SSet.HomotopyCategory.mk
        (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) W) ≅
      SSet.HomotopyCategory.mk
        (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) U))) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  let L := (largeGeometricMorphism.{u} f).inverseImage
  have hLMap : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ≅
      SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) (smallToLargeSheavesObj.{u} X U)) :=
    (SSet.mapHomotopyCategory L).mapIso hW
  obtain ⟨eSq⟩ := (areHomotopic_smallToLargeSheaves_largeGeometricMorphism.{u} f).nonempty_iso_app
    (ULift.up U)
  exact ⟨hLMap ≪≫ eSq⟩

/-- **Common-cospan pullback comparison (`compare_sides`).**
Given two pullback squares `s₁` and `s₂` in a quasicategory `C` over the exact same cospan
`(ac : a ⟶ c, bc : b ⟶ c)`, there is an equivalence `e : Edge x₁ x₂` between their pullback apexes
commuting with BOTH projections (`homMk e ≫ homMk x₂b = homMk x₁b` and
`homMk e ≫ homMk x₂a = homMk x₁a`). -/
theorem exists_comparison_of_commonCospan {C : SSet.{u + 2}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C}
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂)
    {x₁ x₂ a b c : C _⦋0⦌}
    {x₁a : C.Edge x₁ a} {x₁b : C.Edge x₁ b}
    {x₂a : C.Edge x₂ a} {x₂b : C.Edge x₂ b}
    {ac : C.Edge a c} {bc : C.Edge b c}
    (h₁ : IsSquareWithSides s₁ x₁a x₁b ac bc) (h₂ : IsSquareWithSides s₂ x₂a x₂b ac bc) :
    ∃ e : C.Edge x₁ x₂, IsIso (homMk e) ∧
      homMk e ≫ homMk x₂b = homMk x₁b ∧
      homMk e ≫ homMk x₂a = homMk x₁a := by
  let : ((ihom (Δ[1] : SSet.{u + 2})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory Δ[1] C
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨z₀, z₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = z₁ := arrowVertex_ext_local (h₁₃.symm.trans h₂₃)
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₁
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    rw [hF₂, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]; exact hs₂
  have hedge {v w : ((ihom (Δ[1] : SSet.{u + 2})).obj C) _⦋0⦌} (F : SSet.Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
    (show homMk (SSet.Edge.id a) ≫ homMk ac = homMk ac by
      rw [SSet.HomotopyCategory.homMk_id, Category.id_comp])
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := hC₂.exists_triangle (SSet.yonedaEquiv.symm F₁.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, h₁₂, hedge])
  let D : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C := stdSimplex.δ (2 : Fin 3) ≫ τ
  let FD : SSet.Edge v₀ z₀ :=
    SSet.Edge.mk (SSet.yonedaEquiv D)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]; dsimp only [D]
        rw [← Category.assoc,
          show (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :
              (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) = stdSimplex.δ 1 ≫ stdSimplex.δ 1 from
            CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := 1) le_rfl,
          Category.assoc, hτ₁, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]; dsimp only [D]
        rw [← Category.assoc,
          show (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :
              (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) = stdSimplex.δ 1 ≫ stdSimplex.δ 0 from
            CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (by decide),
          Category.assoc, hτ₀, F₂.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hDc : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm FD.edge) := by
    have hD_eq : SSet.yonedaEquiv.symm FD.edge = D := Equiv.symm_apply_apply SSet.yonedaEquiv D
    rw [hD_eq]
    exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hC₂)).2 (by rw [hτ₁]; exact hC₁)
  have hDp_edge : (FD.map (arrowEndpoint C 1)).edge = (SSet.Edge.id a).edge := by
    rw [SSet.Edge.map_edge]
    change (arrowEndpoint C 1).app (op ⦋1⦌) (SSet.yonedaEquiv D) = _
    rw [← SSet.yonedaEquiv_comp]; dsimp only [D]
    rw [Category.assoc, hτp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
  have hDp_iso : IsIso (homMk (FD.map (arrowEndpoint C 1))) := by
    have key : ∀ {u₁ v₁ u₂ v₂ : C _⦋0⦌} (e₁ : C.Edge u₁ v₁) (e₂ : C.Edge u₂ v₂),
        e₁.edge = e₂.edge → IsIso (homMk e₂) → IsIso (homMk e₁) := by
      intro u₁ v₁ u₂ v₂ e₁ e₂ he h2
      obtain rfl : u₁ = u₂ := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
      obtain rfl : v₁ = v₂ := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
      rwa [SSet.Edge.ext he]
    exact key _ _ hDp_edge (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  have hFD_iso : IsIso (homMk FD) :=
    (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) FD).2 ⟨hDc, hDp_iso⟩
  have hx₁ : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x₁ :=
    (arrowVertexEdge v₀).src_eq.symm.trans ((congrArg (C.δ 1) h₁₀.symm).trans x₁a.src_eq)
  have hx₂ : (arrowEndpoint C 0).app (op ⦋0⦌) z₀ = x₂ :=
    (arrowVertexEdge z₀).src_eq.symm.trans ((congrArg (C.δ 1) h₂₀.symm).trans x₂a.src_eq)
  let e : C.Edge x₁ x₂ :=
    SSet.Edge.mk (FD.map (arrowEndpoint C 0)).edge
      ((FD.map (arrowEndpoint C 0)).src_eq.trans hx₁)
      ((FD.map (arrowEndpoint C 0)).tgt_eq.trans hx₂)
  have he_iso : IsIso (homMk e) := by
    have hm : IsIso (homMk (FD.map (arrowEndpoint C 0))) := by
      change IsIso ((SSet.mapHomotopyCategory (arrowEndpoint C 0)).map (homMk FD))
      infer_instance
    have key : ∀ {u₁ v₁ u₂ v₂ : C _⦋0⦌} (e₁ : C.Edge u₁ v₁) (e₂ : C.Edge u₂ v₂),
        e₁.edge = e₂.edge → IsIso (homMk e₁) → IsIso (homMk e₂) := by
      intro u₁ v₁ u₂ v₂ e₁ e₂ he h1
      obtain rfl : u₁ = u₂ := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
      obtain rfl : v₁ = v₂ := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
      rwa [← SSet.Edge.ext he]
    exact key (FD.map (arrowEndpoint C 0)) e rfl hm
  have hTop : homMk e ≫ homMk x₂b = homMk x₁b := by
    let τ₀ : C _⦋2⦌ := (arrowEndpoint C 0).app (op ⦋2⦌) (SSet.yonedaEquiv τ)
    have hτ₀_d0 : C.δ (0 : Fin 3) τ₀ = x₂b.edge := by
      change C.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, hedge, Equiv.apply_symm_apply, h₂₁]
    have hτ₀_d1 : C.δ (1 : Fin 3) τ₀ = x₁b.edge := by
      change C.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₁, hedge, Equiv.apply_symm_apply, h₁₁]
    have hτ₀_d2 : C.δ (2 : Fin 3) τ₀ = e.edge := by
      change C.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      change SSet.yonedaEquiv (D ≫ arrowEndpoint C 0) = _
      rw [SSet.yonedaEquiv_comp]; rfl
    exact SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk τ₀ hτ₀_d2 hτ₀_d0 hτ₀_d1)
  have hLeft : homMk e ≫ homMk x₂a = homMk x₁a := by
    have hSqD : IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm FD.edge))
        x₁a e (SSet.Edge.id a) x₂a :=
      (isSquareWithSides_uncurry_edge FD).of_edge_eq h₁₀ rfl hDp_edge.symm h₂₀
    have hcomm := hSqD.homMk_comp_eq
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hcomm
    exact hcomm.symm
  exact ⟨e, he_iso, hTop, hLeft⟩

/-- **Coherent pullback comparison (`compare_coherent`).**
In `Fun(Δ¹, C)`, if `F₁ : v₁ ⟶ w₁` and `F₂ : v₂ ⟶ w₂` are `arrowEndpoint 1`-Cartesian (i.e.
pullback squares) and `D : v₁ ⟶ v₂`, `E : w₁ ⟶ w₂` satisfy `F₁ ≫ E = D ≫ F₂` in `ho(Fun(Δ¹, C))`,
then `D` and its pullback-apex component `sourceMap D` are isomorphisms whenever `E` and the
bottom-left component `(arrowEndpoint 1)(D)` are isomorphisms. -/
theorem isIso_of_coherentPullbackComparison {C : SSet.{u + 2}} [C.Quasicategory]
    {v₁ w₁ v₂ w₂ : ((ihom (Δ[1] : SSet.{u + 2})).obj C) _⦋0⦌}
    {F₁ : SSet.HomotopyCategory.mk v₁ ⟶ SSet.HomotopyCategory.mk w₁}
    {F₂ : SSet.HomotopyCategory.mk v₂ ⟶ SSet.HomotopyCategory.mk w₂}
    {D : SSet.HomotopyCategory.mk v₁ ⟶ SSet.HomotopyCategory.mk v₂}
    {E : SSet.HomotopyCategory.mk w₁ ⟶ SSet.HomotopyCategory.mk w₂}
    (hF₁ : IsCartesianHom (arrowEndpoint C 1) F₁)
    (hF₂ : IsCartesianHom (arrowEndpoint C 1) F₂)
    (hSq : F₁ ≫ E = D ≫ F₂)
    (hE : IsIso E)
    (hBot : IsIso ((SSet.mapHomotopyCategory (arrowEndpoint C 1)).map D)) :
    IsIso D ∧ IsIso (sourceMap D) := by
  let : ((ihom (Δ[1] : SSet.{u + 2})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory Δ[1] C
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have hFE : IsCartesianHom (arrowEndpoint C 1) (F₁ ≫ E) :=
    (isCartesianHom_of_isIso hE).comp_iff.2 hF₁
  have hDF₂ : IsCartesianHom (arrowEndpoint C 1) (D ≫ F₂) := hSq ▸ hFE
  have hDcart : IsCartesianHom (arrowEndpoint C 1) D := hF₂.comp_iff.1 hDF₂
  have hDiso : IsIso D := hDcart.isIso hBot
  exact ⟨hDiso, (SSet.mapHomotopyCategory (arrowEndpoint C 0)).map_isIso D⟩

private theorem nonempty_spacesIso_of_kanIso {K₁ K₂ : KanCat.{u + 1}}
    (e : toKanHomotopyCategory.{u + 1}.obj K₁.obj ≅ toKanHomotopyCategory.{u + 1}.obj K₂.obj) :
    Nonempty (SSet.HomotopyCategory.mk (spaces.ofKan K₁) ≅
      SSet.HomotopyCategory.mk (spaces.ofKan K₂)) := by
  have := K₁.property
  have := K₂.property
  obtain ⟨f, hf⟩ :=
    surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory.{u + 1} e.hom
  have hfIso : IsIso (toKanHomotopyCategory.{u + 1}.map f) := hf ▸ inferInstance
  have hfHeq : HasSimplicialHomotopyInverse f :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan f).1 hfIso
  have hEdgeIso : IsIso (homMk (spacesEdgeOfHom (ObjectProperty.homMk f : K₁ ⟶ K₂))) :=
    isIso_homMk_spacesEdgeOfHom (ObjectProperty.homMk f : K₁ ⟶ K₂) hfHeq
  exact ⟨asIso (homMk (spacesEdgeOfHom (ObjectProperty.homMk f : K₁ ⟶ K₂)))⟩

/-- **Objectwise fiber identification (`at_original_arrow`).**
Evaluating the transported pullback square `sq` at any vertex `V : Y _⦋0⦌` gives:
1. a pullback square in `spaces.{u + 1}` exhibiting `(evalLargeSheaf Y V) (L W)` as the homotopy
   fiber of `α(χ_Y V)` over the evaluated transported section `botComp.map (evalLargeSheaf Y V)`
   (whose domain `(evalLargeSheaf Y V) (L t)` is final in `spaces.{u + 1}`), and
2. an objectwise isomorphism in `spaces.{u + 1}.HomotopyCategory` between
   `(evalLargeSheaf Y V) (L W)` and the right mapping space `Map_Y(V, f^* U)`. -/
theorem exists_objectwiseFiberIso_rightMappingSpace
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {W t : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌} {U : X _⦋0⦌}
    (hW : let : X.Quasicategory := f.targetTopos.quasicategory
      SSet.HomotopyCategory.mk W ≅ SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X U))
    {sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} Y : SSet.{u + 2})}
    (hsqPb : IsPullbackSquare sq)
    (hLtFinal : IsFinal (largeSheaves.{u} Y : SSet.{u + 2})
      (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) t))
    (V : Y _⦋0⦌) :
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) U)).KanComplex :=
      rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) U)
    let L := (largeGeometricMorphism.{u} f).inverseImage
    let evV := evalLargeSheaf.{u} Y V
    IsPullbackSquare (sq ≫ evV) ∧
      IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) t)) ∧
      Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) W)) ≅
        SSet.HomotopyCategory.mk
          (spaces.ofKan (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) U))))) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  let fU : Y _⦋0⦌ := f.inverseImage.app (op ⦋0⦌) U
  let : (rightMappingSpace V fU).KanComplex := rightMappingSpace_kanComplex V fU
  let L := (largeGeometricMorphism.{u} f).inverseImage
  let evV := evalLargeSheaf.{u} Y V
  refine ⟨isPullbackSquare_comp_evalLargeSheaf Y V hsqPb,
    isFinal_evalLargeSheaf Y V hLtFinal, ?_⟩
  obtain ⟨eLW⟩ := nonempty_iso_transportedRepresenting f hW
  have hEvIso : SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) W)) ≅
      SSet.HomotopyCategory.mk
        (evV.app (op ⦋0⦌) (smallToLargeSheavesObj.{u} Y fU)) :=
    (SSet.mapHomotopyCategory evV).mapIso eLW
  let fU_lift : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y) _⦋0⦌ := ULift.up fU
  have hEvEq : evV.app (op ⦋0⦌) (smallToLargeSheavesObj.{u} Y fU) =
      (printedYonedaEmbedding Y ≫
        evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌) fU_lift := by
    dsimp only [evV, evalLargeSheaf, smallToLargeSheavesObj, fU_lift]
    have hcomp : smallToLargeSheaves.{u} Y ≫ (largeSheaves.{u} Y).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1} =
        printedYonedaEmbedding Y ≫
          evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1} := by
      rw [← Category.assoc, smallToLargeSheaves_ι]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) fU_lift
  obtain ⟨eKan⟩ := kanIso_rightMappingSpace_printedYonedaEvaluation (X := Y) V fU
  let K₁ : KanCat.{u + 1} := spaces.vertexEquiv
    ((printedYonedaEmbedding Y ≫
      evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌) fU_lift)
  let K₂ : KanCat.{u + 1} := KanCat.of (rightMappingSpace V fU)
  obtain ⟨eSp⟩ := nonempty_spacesIso_of_kanIso (K₁ := K₁) (K₂ := K₂) eKan.symm
  have hOfKan : spaces.ofKan K₁ = evV.app (op ⦋0⦌) (smallToLargeSheavesObj.{u} Y fU) := by
    dsimp only [K₁]
    rw [spaces.ofKan_vertexEquiv, hEvEq]
  exact ⟨hEvIso ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hOfKan.symm) ≪≫ eSp⟩

/-! ### Section 5: The generator test (`E_{f^* U}(θ_F ∘ Lv)(r) = E_U(D_{f, F})(E_U(v) q)`) -/

set_option backward.isDefEq.respectTransparency false in
/-- Natural adjunction unit morphisms in `ho(C)` extracted from any counit homotopy `ε : R ≫ L ⟹ 𝟙 D`
whose adjunct map `g ↦ L(g) ≫ ε_b` is bijective on homotopy-category Hom sets. -/
theorem exists_adjunctionUnit_of_counit
    {C D : SSet.{u + 2}} [C.Quasicategory] [D.Quasicategory]
    (L : C ⟶ D) (R : D ⟶ C)
    (ε : SSet.Homotopy (R ≫ L) (𝟙 D))
    (hBij : ∀ (a : C _⦋0⦌) (b : D _⦋0⦌),
      Function.Bijective
        fun g : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b) ↦
          ((SSet.mapHomotopyCategory L).map g ≫ homMk (homEdge ε b) :
            SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b)) :
    ∃ unit : ∀ a : C _⦋0⦌,
        SSet.HomotopyCategory.mk a ⟶
          SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) a)),
      (∀ a, (SSet.mapHomotopyCategory L).map (unit a) ≫
          homMk (homEdge ε (L.app (op ⦋0⦌) a)) = 𝟙 _) ∧
      (∀ {a b} (k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b),
        (SSet.mapHomotopyCategory L).map
            (unit a ≫ (SSet.mapHomotopyCategory R).map k) ≫ homMk (homEdge ε b) = k) ∧
      (∀ {a b}, Function.Bijective
        (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b ↦
          unit a ≫ (SSet.mapHomotopyCategory R).map k)) ∧
      (∀ {a₁ a₂} (v : SSet.HomotopyCategory.mk a₁ ⟶ SSet.HomotopyCategory.mk a₂),
        unit a₁ ≫ (SSet.mapHomotopyCategory R).map ((SSet.mapHomotopyCategory L).map v) =
          v ≫ unit a₂) := by
  have hEx (a : C _⦋0⦌) :
      ∃ u : SSet.HomotopyCategory.mk a ⟶
          SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) a)),
        (SSet.mapHomotopyCategory L).map u ≫ homMk (homEdge ε (L.app (op ⦋0⦌) a)) = 𝟙 _ :=
    (hBij a (L.app (op ⦋0⦌) a)).2 (𝟙 _)
  choose unit hTri using hEx
  have hεNat : ∀ {b₁ b₂ : D _⦋0⦌}
      (k : SSet.HomotopyCategory.mk b₁ ⟶ SSet.HomotopyCategory.mk b₂),
      (SSet.mapHomotopyCategory L).map ((SSet.mapHomotopyCategory R).map k) ≫
        homMk (homEdge ε b₂) = homMk (homEdge ε b₁) ≫ k := by
    intro b₁ b₂ k
    obtain ⟨ke, rfl⟩ : ∃ ke : D.Edge b₁ b₂, homMk ke = k :=
      exists_edge_of_homotopyCategory_hom k
    have hnat := (homEdge_naturality ε ke).symm
    have h1 : ke.map (𝟙 D) = ke := SSet.Edge.ext rfl
    have h2 : homMk (ke.map (R ≫ L)) =
        (SSet.mapHomotopyCategory L).map ((SSet.mapHomotopyCategory R).map (homMk ke)) := rfl
    rw [h1, h2] at hnat
    exact hnat.symm
  have hAdjInv : ∀ {a b}
      (k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b),
      (SSet.mapHomotopyCategory L).map
          (unit a ≫ (SSet.mapHomotopyCategory R).map k) ≫ homMk (homEdge ε b) = k := by
    intro a b k
    rw [Functor.map_comp, Category.assoc, hεNat k, ← Category.assoc, hTri a, Category.id_comp]
  have hBijInv : ∀ {a b}, Function.Bijective
      (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b ↦
        unit a ≫ (SSet.mapHomotopyCategory R).map k) := by
    intro a b
    let fwd : (SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b)) →
        (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b) :=
      fun g ↦ (SSet.mapHomotopyCategory L).map g ≫ homMk (homEdge ε b)
    let bwd : (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b) →
        (SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b)) :=
      fun k ↦ unit a ≫ (SSet.mapHomotopyCategory R).map k
    have hLeft : Function.LeftInverse fwd bwd := fun k ↦ hAdjInv k
    have hRight : Function.RightInverse fwd bwd := fun g ↦ (hBij a b).1 (hAdjInv (fwd g))
    exact (Equiv.mk bwd fwd hLeft hRight).bijective
  have hNat : ∀ {a₁ a₂} (v : SSet.HomotopyCategory.mk a₁ ⟶ SSet.HomotopyCategory.mk a₂),
      unit a₁ ≫ (SSet.mapHomotopyCategory R).map ((SSet.mapHomotopyCategory L).map v) =
        v ≫ unit a₂ := by
    intro a₁ a₂ v
    have hLhs : (SSet.mapHomotopyCategory L).map
        (unit a₁ ≫ (SSet.mapHomotopyCategory R).map ((SSet.mapHomotopyCategory L).map v)) ≫
        homMk (homEdge ε (L.app (op ⦋0⦌) a₂)) = (SSet.mapHomotopyCategory L).map v :=
      hAdjInv ((SSet.mapHomotopyCategory L).map v)
    have hRhs : (SSet.mapHomotopyCategory L).map (v ≫ unit a₂) ≫
        homMk (homEdge ε (L.app (op ⦋0⦌) a₂)) = (SSet.mapHomotopyCategory L).map v := by
      rw [Functor.map_comp, Category.assoc, hTri a₂, Category.comp_id]
    exact (hBij a₁ (L.app (op ⦋0⦌) a₂)).1 (hLhs.trans hRhs.symm)
  exact ⟨unit, hTri, hAdjInv, hBijInv, hNat⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Abstract generator test for an adjunction `L ⊣ R` with strict evaluation compatibility.** -/
theorem exists_transportedGenerator_of_adjunct
    {C D S : SSet.{u + 2}} [C.Quasicategory] [D.Quasicategory]
    (L : C ⟶ D) (R : D ⟶ C)
    (resC : S ⟶ C) (resD : S ⟶ D)
    (Dcomp : SSet.Homotopy resC (resD ≫ R))
    (θ : SSet.Homotopy (resC ≫ L) resD)
    (ε : SSet.Homotopy (R ≫ L) (𝟙 D))
    (hObjAdj : ∀ F : S _⦋0⦌,
      homMk ((homEdge Dcomp F).map L) ≫ homMk (homEdge ε (resD.app (op ⦋0⦌) F)) =
        homMk (homEdge θ F))
    (hBij : ∀ (a : C _⦋0⦌) (b : D _⦋0⦌),
      Function.Bijective
        fun g : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b) ↦
          ((SSet.mapHomotopyCategory L).map g ≫ homMk (homEdge ε b) :
            SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ SSet.HomotopyCategory.mk b))
    {EC : SSet.HomotopyCategory C ⥤ Type (u + 1)}
    {ED : SSet.HomotopyCategory D ⥤ Type (u + 1)}
    (hEq : SSet.mapHomotopyCategory R ⋙ EC = ED)
    {W : C _⦋0⦌} (q : EC.obj (SSet.HomotopyCategory.mk W))
    (hq : ∀ B : C _⦋0⦌,
      Function.Bijective
        (fun h : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk B ↦ EC.map h q)) :
    ∃ r : ED.obj (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W)),
      (∀ B : D _⦋0⦌,
        Function.Bijective
          (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ SSet.HomotopyCategory.mk B ↦
            ED.map k r)) ∧
      (∀ {J : D _⦋0⦌} (Y_rep : ED.CorepresentableBy (SSet.HomotopyCategory.mk J)),
        ∃! φ : SSet.HomotopyCategory.mk J ⟶ SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W),
          ED.map φ (Y_rep.homEquiv (𝟙 _)) = r ∧ IsIso φ) ∧
      (∀ (F : S _⦋0⦌)
         (v : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk (resC.app (op ⦋0⦌) F)),
        ED.map ((SSet.mapHomotopyCategory L).map v ≫ homMk (homEdge θ F)) r =
          cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk (resD.app (op ⦋0⦌) F))) hEq)
            (EC.map (homMk (homEdge Dcomp F)) (EC.map v q))) := by
  obtain ⟨unit, -, hAdjInv, hBijInv, hNat⟩ := exists_adjunctionUnit_of_counit L R ε hBij
  have hCastMap : ∀ {B₁ B₂ : D _⦋0⦌}
      (k : SSet.HomotopyCategory.mk B₁ ⟶ SSet.HomotopyCategory.mk B₂)
      (x : EC.obj (SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) B₁))),
      ED.map k (cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk B₁)) hEq) x) =
      cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk B₂)) hEq)
        (EC.map ((SSet.mapHomotopyCategory R).map k) x) := by
    intro B₁ B₂ k x
    have gen : ∀ {F₁ F₂ : SSet.HomotopyCategory D ⥤ Type (u + 1)} (h : F₁ = F₂)
        (k : SSet.HomotopyCategory.mk B₁ ⟶ SSet.HomotopyCategory.mk B₂)
        (x : F₁.obj (SSet.HomotopyCategory.mk B₁)),
        F₂.map k (cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk B₁)) h) x) =
        cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk B₂)) h) (F₁.map k x) := by
      rintro F₁ _ rfl _ _; rfl
    exact gen hEq k x
  let r : ED.obj (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W)) :=
    cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W))) hEq)
      (EC.map (unit W) q)
  have hEvalK : ∀ {B : D _⦋0⦌}
      (k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ SSet.HomotopyCategory.mk B),
      ED.map k r =
        cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk B)) hEq)
          (EC.map (unit W ≫ (SSet.mapHomotopyCategory R).map k) q) := by
    intro B k
    dsimp only [r]
    rw [hCastMap k _, Functor.map_comp]
    rfl
  have hCorep : ∀ B : D _⦋0⦌,
      Function.Bijective
        (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ SSet.HomotopyCategory.mk B ↦
          ED.map k r) := by
    intro B
    have hFun : (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶
        SSet.HomotopyCategory.mk B ↦ ED.map k r) =
      (Equiv.cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk B)) hEq)) ∘
        (fun g : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) B) ↦
          EC.map g q) ∘
        (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ SSet.HomotopyCategory.mk B ↦
          unit W ≫ (SSet.mapHomotopyCategory R).map k) :=
      funext fun k ↦ hEvalK k
    rw [hFun]
    exact (Equiv.cast _).bijective.comp ((hq (R.app (op ⦋0⦌) B)).comp hBijInv)
  refine ⟨r, hCorep, ?_, ?_⟩
  · intro J Y_rep
    let φ := Y_rep.homEquiv.symm r
    have hφVal : ED.map φ (Y_rep.homEquiv (𝟙 _)) = r := by
      rw [← Y_rep.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    obtain ⟨ψ, hψ⟩ := (hCorep J).2 (Y_rep.homEquiv (𝟙 _))
    have hφψ : φ ≫ ψ = 𝟙 _ := by
      apply Y_rep.homEquiv.injective
      rw [Y_rep.homEquiv_comp, ← Category.id_comp φ, Y_rep.homEquiv_comp, hφVal]
      exact hψ
    have hψφ : ψ ≫ φ = 𝟙 _ := by
      apply (hCorep (L.app (op ⦋0⦌) W)).1
      dsimp only at hψ ⊢
      rw [ED.map_comp, types_comp_apply, hψ, hφVal, ED.map_id]
      rfl
    refine ⟨φ, ⟨hφVal, ⟨⟨ψ, hφψ, hψφ⟩⟩⟩, fun φ' ⟨hφ'Val, _⟩ ↦ ?_⟩
    apply Y_rep.homEquiv.injective
    rw [← Category.id_comp φ', Y_rep.homEquiv_comp, hφ'Val, Equiv.apply_symm_apply]
  · intro F v
    let θF : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) (resC.app (op ⦋0⦌) F)) ⟶
        SSet.HomotopyCategory.mk (resD.app (op ⦋0⦌) F) :=
      homMk (homEdge θ F)
    let DF : SSet.HomotopyCategory.mk (resC.app (op ⦋0⦌) F) ⟶
        SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) (resD.app (op ⦋0⦌) F)) :=
      homMk (homEdge Dcomp F)
    have hCancel : unit (resC.app (op ⦋0⦌) F) ≫ (SSet.mapHomotopyCategory R).map θF = DF :=
      (hBij _ _).1 ((hAdjInv θF).trans (hObjAdj F).symm)
    refine (hEvalK ((SSet.mapHomotopyCategory L).map v ≫ θF)).trans ?_
    refine congrArg (cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk
      (resD.app (op ⦋0⦌) F))) hEq)) ?_
    have hMor : unit W ≫ (SSet.mapHomotopyCategory R).map
        ((SSet.mapHomotopyCategory L).map v ≫ θF) = v ≫ DF := by
      rw [(SSet.mapHomotopyCategory R).map_comp, ← Category.assoc, hNat v, Category.assoc, hCancel]
    rw [hMor, EC.map_comp]
    rfl

/-- **The generator test (`tautological` + corepresentability + unique invertible Yoneda map).**
Let `f : GeometricMorphism.{u, u + 1} Y X`, `U : X _⦋0⦌`, `W : (largeSheaves.{u} X) _⦋0⦌`, and let
`q ∈ E_U(W)` be a universal generator corepresenting `E_U = evalLargeSheafπ₀.{u} X U` on
`ho(largeSheaves X)` (for instance obtained via `nonempty_corepresentableBy_of_iso_smallToLargeSheaves`).
Writing `L = (largeGeometricMorphism.{u} f).inverseImage`, `R = largeDirectImage.{u} f`,
`fU = f.inverseImage.app (op ⦋0⦌) U`, and using the strict equality `E_U ∘ R = E_{fU}`:

There exists an element `r : (evalLargeSheafπ₀.{u} Y fU).obj (mk (L W))` (the image of `q` under
`E_U(unit_W)`) such that:
1. **Corepresentability**: for every `B : (largeSheaves.{u} Y) _⦋0⦌`, evaluation at `r`,
   `k ↦ (evalLargeSheafπ₀.{u} Y fU).map k r`, is a bijection
   `Hom_ho(L W, B) ≃ E_{fU}(B)`.
2. **Unique invertible Yoneda comparison**: for any corepresentation `Y_rep` of
   `evalLargeSheafπ₀.{u} Y fU` by `j_Y(fU)`, there exists a unique morphism
   `φ : mk (j_Y(fU)) ⟶ mk (L W)` in `ho(largeSheaves Y)` sending `Y_rep.homEquiv (𝟙 _)` to `r`,
   and `φ` is an isomorphism (`IsIso φ`).
3. **Tautological generator identity**: for every sheaf `F : (lTopSheaves.{u}) _⦋0⦌` and every
   morphism `v : mk W ⟶ mk (F_X)` in `ho(largeSheaves X)`,
   `E_{fU}(L(v) ≫ θ_F)(r) = E_U(D_{f, F})(E_U(v)(q))`
   (up to the strict identification `E_U(R(F_Y)) = E_{fU}(F_Y)`). -/
theorem exists_transportedGenerator_corepresentable_and_tautological
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌} {W : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (q : (evalLargeSheafπ₀.{u} X U).obj (SSet.HomotopyCategory.mk W))
    (hq : ∀ B : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌,
      Function.Bijective
        (fun h : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk B ↦
          (evalLargeSheafπ₀.{u} X U).map h q)) :
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    let L := (largeGeometricMorphism.{u} f).inverseImage
    let fU := f.inverseImage.app (op ⦋0⦌) U
    let hEq := largeDirectImage_comp_evalLargeSheafπ₀.{u} f U
    ∃ r : (evalLargeSheafπ₀.{u} Y fU).obj (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W)),
      (∀ B : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌,
        Function.Bijective
          (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ SSet.HomotopyCategory.mk B ↦
            (evalLargeSheafπ₀.{u} Y fU).map k r)) ∧
      (∀ Y_rep : (evalLargeSheafπ₀.{u} Y fU).CorepresentableBy
          (SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} Y fU)),
        ∃! φ : SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} Y fU) ⟶
            SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W),
          (evalLargeSheafπ₀.{u} Y fU).map φ (Y_rep.homEquiv (𝟙 _)) = r ∧ IsIso φ) ∧
      (∀ (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌)
         (v : SSet.HomotopyCategory.mk W ⟶
            SSet.HomotopyCategory.mk ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) F)),
        (evalLargeSheafπ₀.{u} Y fU).map
          ((SSet.mapHomotopyCategory L).map v ≫
            homMk (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) F)) r =
          cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk
              ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) F))) hEq)
            ((evalLargeSheafπ₀.{u} X U).map
              (homMk (homEdge (lTopDirectImageComparison.{u} f) F))
              ((evalLargeSheafπ₀.{u} X U).map v q))) := by
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  obtain ⟨ε, -, hObjAdj, hBij⟩ := lTopBaseChangeComparison_adjunct.{u} f
  obtain ⟨r, hCorep, hYon, hTaut⟩ := exists_transportedGenerator_of_adjunct
    (largeGeometricMorphism.{u} f).inverseImage (largeDirectImage.{u} f)
    (lTopSheafRestriction.{u} f.targetTopos) (lTopSheafRestriction.{u} f.sourceTopos)
    (lTopDirectImageComparison.{u} f) (lTopBaseChangeComparisonHomotopy.{u} f) ε
    hObjAdj hBij (largeDirectImage_comp_evalLargeSheafπ₀.{u} f U) q hq
  exact ⟨r, hCorep, fun Y_rep ↦ hYon Y_rep, hTaut⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Direct-image evaluation on the slice comparison edge (`direct_at`).**
For any geometric morphism `f : Y ⟶ X`, sheaf `F : lTopSheaves.{u} _⦋0⦌`, and object `U : X _⦋0⦌`,
evaluating the direct-image comparison edge `homEdge (lTopDirectImageComparison f) F` at `U` yields
the exact same 1-simplex in `spaces.{u + 1}` as applying the functor `F : LTop.{u} ⟶ spaces.{u + 1}`
to the slice-comparison edge `homEdge (etaleSliceComparison f) (etaleSliceVertex U)`. -/
theorem directImageComparison_evalLargeSheaf_edge
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌) (U : X _⦋0⦌) :
    ((homEdge (lTopDirectImageComparison.{u} f) F).map (evalLargeSheaf.{u} X U)).edge =
      ((homEdge (etaleSliceComparison.{u} f) (etaleSliceVertex U)).map
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F.val)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.Edge.map_edge, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, homEdge_yoneda]
  dsimp only [evalLargeSheaf]
  rw [Category.assoc, ← Category.assoc (lTopDirectImageComparison.{u} f).h,
    comp_evalAtVertex, uncurry_lTopDirectImageComparison_h_ι]
  have hF : (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F.val =
      lift (𝟙 (LTop.{u} : SSet.{u + 2})) (SSet.const F.val) ≫
        (ihom.ev (LTop.{u} : SSet.{u + 2})).app spaces.{u + 1} := by
    have hsec : lift (𝟙 (LTop.{u} : SSet.{u + 2})) (SSet.const F.val) =
        lift (𝟙 (LTop.{u} : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from _) ≫
          (LTop.{u} : SSet.{u + 2}) ◁ SSet.yonedaEquiv.symm F.val := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    have hEqV : F.val = SSet.functionSpaceVertexEquiv _ _
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F.val) :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hsec, Category.assoc, ← uncurry_eq]
    conv_rhs => rw [hEqV]
    rw [uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  rw [hF]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev (LTop.{u} : SSet.{u + 2})).app spaces.{u + 1}) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, comp_lift, SSet.comp_const, Category.comp_id]
    rfl
  · simp only [Category.assoc, lift_snd, comp_lift, SSet.comp_const]
    rfl

end

end HigherToposTheory.EtaleRepresentabilityTransport
