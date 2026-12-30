module

public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter2.CartesianFiberSequences
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Colimits of Čech groupoids and maps to monomorphisms

[HTT Proposition 6.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)
(April 9, 2017, printed p. 586). Fix a morphism `p : U → X`, the simplicial object `U•`
underlying a Čech nerve of `p`, and a colimit `V` of `U•`. The proposition identifies the
induced morphism `p₀ : V → X` with a `(-1)`-truncation of `p` in `C_{/X}`. That has two
parts. First, `p₀` is a monomorphism. Second, for every monomorphism `q` into `X`,
precomposition with the map `p → p₀` of `C_{/X}` is an equivalence
`Map_{C/X}(p₀, q) → Map_{C/X}(p, q)`.

This module proves the second part. The induced diagram `U• → V → X` is encoded as a map
`Φ : (N(Δ)ᵒᵖ ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C`. Its restriction to the inner cone `N(Δ)ᵒᵖ ⋆ Δ⁰` is the
colimit cone with cone point `V`, and its outer cone point is `X`. `CechTruncation.overDiagram Φ`
is the same map read as a diagram `N(Δ)ᵒᵖ ⋆ Δ⁰ ⟶ C_{/X}`. Its value at `[0]` is the object
`p` (`CechTruncation.base`) and its cone point is the object `p₀` (`CechTruncation.apex`).
`CechTruncation.exists_of_isColimitDiagram` builds `Φ` from a colimit cone and any cone over the
same diagram. `CechTruncation.simplicialOvercategoryHomEquiv_base` and
`CechTruncation.base_augmented` read `base Φ k` off the outer cone, for instance the cone of an
augmented simplicial object such as a Čech nerve of `p`.

Both mapping spaces above are `(-1)`-truncated when `q` is, so the equivalence amounts to the
statement that one is nonempty exactly when the other is. This is
`CechTruncation.nonempty_edge_apex_iff`, with the monomorphism form
`CechTruncation.nonempty_edge_apex_overcategoryVertex_iff`. The proof follows the source
closely but replaces the lift along `C_{/X/q} → C_{/X}` and the colimit taken over `q` by a
section and the initiality of the colimit cone. The maps from each `U_n → X` to `q` make the
pullback of the right fibration `C_{/X/q} → C_{/X}` to `N(Δ)ᵒᵖ` a right fibration with
contractible fibers. A section of it is a cone over the diagram with cone point `q`, and the
colimit cone maps to it (`nonempty_rightMappingSpace_apex_of_isColimitDiagram`).

This part uses only that `C` is a quasicategory and that `V` is a colimit of `U•`. It holds
for every simplicial object `U•` and every cone over `U•` with apex `X`, so it does not need
the semitopos hypotheses of HTT Definition 6.2.3.1. The first part, that `p₀` is a
monomorphism, is proved downstream. `CechTruncation.isTruncatedObject_apex_of_isCechNerveOf`
(`Chapter6/CechMonomorphism`) derives it from a Cartesian transformation whose source is a colimit
diagram, `Chapter6/CechDecalage` takes the shift of the Čech nerve for it, and
`CechTruncation.isTruncation_of_isCechNerveOf` (`Chapter6/CechShiftedSquares`) states both parts
for every Čech nerve.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse kanComplex_standardPoint)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- A nonempty `(-1)`-truncated right mapping space is contractible. -/
private theorem hasSimplicialHomotopyInverse_rightMappingSpace {D : SSet.{u}} [D.Quasicategory]
    {x y : D _⦋0⦌} (hy : IsHomotopyTruncated (-1) (rightMappingSpace x y))
    (hne : Nonempty ((rightMappingSpace x y) _⦋0⦌)) :
    HasSimplicialHomotopyInverse (terminal.from (rightMappingSpace x y)) := by
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have h2 : IsHomotopyTruncated (-2) (rightMappingSpace x y) :=
    isHomotopyTruncated_neg_two_of_neg_one_of_nonempty hy hne
  have hinv := (isHomotopyTruncated_neg_two_iff (X := rightMappingSpace x y)).1 h2
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have hcomp : terminal.from (rightMappingSpace x y) ≫ e.hom =
      stdSimplex.isTerminalObj₀.from (rightMappingSpace x y) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{u}).KanComplex := isFibrant_of_fibration e.hom
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _)
    e.inv (by rw [Category.id_comp, ← hcomp, Category.assoc, e.hom_inv_id, Category.comp_id]) hinv

/-- A right mapping space has a vertex exactly when there is an edge between its endpoints. -/
theorem nonempty_rightMappingSpace_iff_nonempty_edge {D : SSet.{u}} (x y : D _⦋0⦌) :
    Nonempty ((rightMappingSpace x y) _⦋0⦌) ↔ Nonempty (SSet.Edge x y) :=
  ⟨fun ⟨v⟩ ↦ ⟨LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
      ((rightMappingSpaceIso x y).hom.app _ v)⟩,
    fun ⟨e⟩ ↦ ⟨(rightMappingSpaceIso x y).inv.app _
      ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).symm e)⟩⟩

/-- Let `Ψ : K ⋆ Δ⁰ ⟶ D` be a colimit diagram in a quasicategory and let `y` be a
`(-1)`-truncated object. If every vertex of `K` is sent to an object admitting a morphism to
`y`, then so is the cone point. -/
theorem nonempty_rightMappingSpace_apex_of_isColimitDiagram {K D : SSet.{u}} [D.Quasicategory]
    {Ψ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D} (hΨ : IsColimitDiagram Ψ)
    {y : D _⦋0⦌} (hy : IsTruncatedObject (-1) y)
    (hK : ∀ k : K _⦋0⦌,
      Nonempty ((rightMappingSpace ((simplicialJoinInl K Δ[0] ≫ Ψ).app (op ⦋0⦌) k) y) _⦋0⦌)) :
    Nonempty ((rightMappingSpace (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ Ψ)) y) _⦋0⦌) := by
  let d := simplicialJoinInl K Δ[0] ≫ Ψ
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have hπ' := (isRightFibration_iff_rightFibrations π).1 hπ
  let P := pullback.snd π d
  have hP' : LeanFormalizations.Quasicategories.rightFibrations P :=
    LeanFormalizations.Quasicategories.rightFibrations.pullback_snd π d hπ'
  have hP : IsRightFibration P := (isRightFibration_iff_rightFibrations P).2 hP'
  have hFib : ∀ t : (Δ[0] : SSet.{u}) ⟶ K,
      HasSimplicialHomotopyInverse (terminal.from (pullback P t)) := by
    intro t
    let x := d.app (op ⦋0⦌) (SSet.yonedaEquiv t)
    have htd : t ≫ d = SSet.const x := by
      rw [← SSet.yonedaEquiv_symm_zero]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have hB : HasSimplicialHomotopyInverse (terminal.from (rightMappingSpace x y)) :=
      hasSimplicialHomotopyInverse_rightMappingSpace (hy x) (hK _)
    let φ : pullback P t ≅ rightMappingSpace x y :=
      pullbackLeftPullbackSndIso π d t ≪≫ pullback.congrHom rfl htd
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (pullback P t).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations P hP' t
    have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    have : (⊤_ SSet.{u}).KanComplex :=
      isFibrant_of_fibration (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom
    exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _ φ.inv
      (𝟙 _) (terminalIsTerminal.hom_ext _ _) hB
  have hTriv : trivialKanFibrations P :=
    trivialKanFibrations_of_isRightFibration_of_contractibleFibers P hP hFib
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  -- A section of `P` lifts `d` to the overcategory of `y`, that is, a cone over `d` with apex `y`.
  have : HasLiftingProperty (initial.to K) P :=
    hTriv _ (MorphismProperty.monomorphisms.infer_property (initial.to K))
  let sq : CommSq (initial.to (pullback π d)) (initial.to K) P (𝟙 K) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ P = 𝟙 K := sq.fac_right
  let σ : K ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) :=
    s ≫ pullback.fst π d
  have hσ : σ ≫ π = d := by
    dsimp only [σ]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  let c := simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) K σ
  have hcl : simplicialJoinInl K Δ[0] ≫ c.val = d := by
    rw [← hσ, simplicialOvercategoryProjection_homEquiv]
  -- The colimit vertex admits an edge to the cone with apex `y` in the undercategory of `d`.
  let ψ := (simplicialUndercategoryVertexEquiv d).symm ⟨Ψ, rfl⟩
  let c' := (simplicialUndercategoryVertexEquiv d).symm ⟨c.val, hcl⟩
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hΨ c'
  let ρ := simplicialUndercategoryProjection d
  have hρ (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) (hf : simplicialJoinInl K Δ[0] ≫ f = d) :
      ρ.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩) =
        SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ f) := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  let E := (SSet.Edge.mk e he₁ he₀).map ρ
  have h₁ : ρ.app (op ⦋0⦌) ψ = SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ Ψ) := hρ Ψ rfl
  have h₀ : ρ.app (op ⦋0⦌) c' = y := by
    rw [hρ c.val hcl, c.property, SSet.yonedaEquiv_const]
  let E' : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ Ψ)) y :=
    SSet.Edge.mk E.edge (E.src_eq.trans h₁) (E.tgt_eq.trans h₀)
  exact ⟨(rightMappingSpaceIso _ y).inv.app _
    ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ y).symm E')⟩

namespace CechTruncation

variable {K C : SSet.{u}}

/-- The outer cone point `X` of a diagram `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C`. -/
abbrev target (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInr (simplicialJoin K Δ[0]) Δ[0] ≫ Φ)

/-- The restriction of `Φ` to the outer cone point is the constant map at `X`. -/
theorem simplicialJoinInr_comp_eq_const
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoinInr (simplicialJoin K Δ[0]) Δ[0] ≫ Φ = SSet.const (target Φ) := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- A diagram `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` regarded as a diagram `K ⋆ Δ⁰ ⟶ C_{/X}` over its outer
cone point `X`. -/
def overDiagram (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C) :=
  (simplicialOvercategoryHomEquiv _ _).symm ⟨Φ, simplicialJoinInr_comp_eq_const Φ⟩

/-- The join extension underlying the diagram over `X` is `Φ` itself. -/
theorem simplicialOvercategoryHomEquiv_overDiagram
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryHomEquiv _ _ (overDiagram Φ) = ⟨Φ, simplicialJoinInr_comp_eq_const Φ⟩ :=
  Equiv.apply_symm_apply _ _

/-- Composing the diagram over `X` with the projection `C_{/X} ⟶ C` recovers the inner cone. -/
theorem overDiagram_projection
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    overDiagram Φ ≫ simplicialOvercategoryProjection _ =
      simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ := by
  rw [simplicialOvercategoryProjection_homEquiv, simplicialOvercategoryHomEquiv_overDiagram]

/-- By HTT Proposition 1.2.13.8, the diagram over `X` is a colimit diagram when its inner cone is
one in `C`. -/
theorem isColimitDiagram_overDiagram
    {Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ)) :
    IsColimitDiagram (overDiagram Φ) :=
  isColimitDiagram_of_isColimitDiagram_comp_projection _ _ (by rwa [overDiagram_projection])

/-- The object `p₀ : V → X` of `C_{/X}` given by the inner cone point. -/
abbrev apex (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ overDiagram Φ)

/-- The object of `C_{/X}` given by a vertex `k` of the diagram shape. -/
abbrev base (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) :
    (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (simplicialJoinInl K Δ[0] ≫ overDiagram Φ).app (op ⦋0⦌) k

/-- The object `base Φ k` of `C_{/X}` is the edge `k → X` of the outer cone `c` of `Φ`, read as a
map `Δ⁰ ⋆ Δ⁰ ⟶ C`. -/
theorem simplicialOvercategoryHomEquiv_base
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (hc : simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ = c)
    (k : K _⦋0⦌) :
    (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm (base Φ k))).val =
      simplicialJoinBifunctor.map ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) ≫ c := by
  have hy : SSet.yonedaEquiv.symm (base Φ k) =
      SSet.const k ≫ simplicialJoinInl K Δ[0] ≫ overDiagram Φ := by
    rw [base, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  rw [hy, simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality,
    simplicialOvercategoryHomEquiv_overDiagram, ← hc, ← Category.assoc, ← Functor.map_comp,
    prod_comp, Category.comp_id]

/-- When the outer cone of `Φ` is the cone of an augmented simplicial object `W`, the object
`base Φ k` of `C_{/X}` is the edge of `W` from the vertex `k` to the augmentation. Its source is
the value of `W.forget` at `k`, and its target is the augmentation vertex. -/
theorem base_augmented (Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op
      (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    {W : AugmentedSimplicialObjectIn C}
    (hW : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W)
    (k : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm (base Φ k))).val =
      SSet.const k ≫ W.forget ∧
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
        (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm (base Φ k))).val =
      W.augmentationVertex := by
  rw [simplicialOvercategoryHomEquiv_base Φ hW k]
  constructor
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      augmentedSimplicialObjectConeEquiv_inl]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      augmentedSimplicialObjectConeEquiv_inr]

/-- **The induced diagram exists.** Given a colimit cone `ψ` and any cone `c` over the same
diagram, there is `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` whose inner cone is `ψ` and whose outer cone is `c`.
It comes from an edge from `ψ` to `c` in the undercategory of the diagram. -/
theorem exists_of_isColimitDiagram [C.Quasicategory]
    {ψ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hψ : IsColimitDiagram ψ)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (h : simplicialJoinInl K Δ[0] ≫ c = simplicialJoinInl K Δ[0] ≫ ψ) :
    ∃ Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ = ψ ∧
      simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ = c := by
  let d := simplicialJoinInl K Δ[0] ≫ ψ
  have : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let c' := (simplicialUndercategoryVertexEquiv d).symm ⟨c, h⟩
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hψ c'
  let Θ := (simplicialUndercategoryHomEquiv d Δ[1] (SSet.yonedaEquiv.symm e)).val
  have hface (i : Fin 2) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
      (hf : simplicialJoinInl K Δ[0] ≫ f = d)
      (hi : (simplicialUndercategory d).δ i e =
        (simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩) :
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ Θ = f := by
    rw [← simplicialUndercategoryHomEquiv_naturality]
    have : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e =
        SSet.yonedaEquiv.symm ((simplicialUndercategory d).δ i e) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [this, hi, simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  have hinl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl
  have hinr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl
  refine ⟨(LeanFormalizations.Quasicategories.simplicialJoinAssociator K Δ[0] Δ[0]).hom ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).hom) ≫ Θ, ?_, ?_⟩
  · have h1 :=
      LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator.{u} K Δ[0] Δ[0]
    erw [reassoc_of% h1]
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).hom) ≫ Θ = ψ
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      simplicialJoinStdIso_inl, hinl]
    exact hface 1 ψ rfl he₁
  · have h1 :=
      LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator.{u} K Δ[0] Δ[0]
    erw [reassoc_of% h1]
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).hom) ≫ Θ = c
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      simplicialJoinStdIso_inr, hinr]
    exact hface 0 c h he₀

/-- Each base object maps to the apex in `C_{/X}`. -/
theorem nonempty_edge_base_apex [C.Quasicategory]
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) : Nonempty (SSet.Edge (base Φ k) (apex Φ)) := by
  rw [← nonempty_rightMappingSpace_iff_nonempty_edge]
  let a := simplicialJoinBifunctor.map
    ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ overDiagram Φ
  have h₁ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ a = SSet.const (base Φ k) := by
    dsimp only [a]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, SSet.const_comp]
  have h₂ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ a = SSet.const (apex Φ) := by
    dsimp only [a]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  exact ⟨SSet.yonedaEquiv ((rightMappingSpaceHomEquiv Δ[0] _ _).symm ⟨a, h₁, h₂⟩)⟩

/-- **HTT Proposition 6.2.3.4, universal property, for any diagram shape.** Let
`Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` be a diagram in a quasicategory whose inner cone, with cone point `V`,
is a colimit diagram, and let `X` be its outer cone point. Let `q` be a `(-1)`-truncated object of
`C_{/X}`. If every object of `C_{/X}` given by a vertex of `K` maps to `q`, then so does the
object `V → X`. -/
theorem nonempty_edge_apex_of_forall [C.Quasicategory]
    {Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ))
    {q : (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hq : IsTruncatedObject (-1) q) (hK : ∀ k : K _⦋0⦌, Nonempty (SSet.Edge (base Φ k) q)) :
    Nonempty (SSet.Edge (apex Φ) q) := by
  have := quasicategory_simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)
  rw [← nonempty_rightMappingSpace_iff_nonempty_edge]
  exact nonempty_rightMappingSpace_apex_of_isColimitDiagram (isColimitDiagram_overDiagram hΦ) hq
    (fun k ↦ (nonempty_rightMappingSpace_iff_nonempty_edge _ _).2 (hK k))

/-- The vertex `[n]` of the opposite simplex nerve `N(Δ)ᵒᵖ`. -/
abbrev degreeVertex (n : ℕ) : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
  (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
    (nerveVertex (op ⟨⦋n⦌⟩ : (AsSmall.{u} SimplexCategory)ᵒᵖ))

/-- The vertex `[0]` of `N(Δ)ᵒᵖ` picks out the degree-zero term: `W.forget.degree 0`. -/
theorem const_degreeVertex_zero_comp_forget (W : AugmentedSimplicialObjectIn C) :
    SSet.const (degreeVertex.{u} 0) ≫ W.forget = W.forget.degree 0 := by
  rw [AugmentedSimplicialObjectIn.forget_degree, AugmentedSimplicialObjectIn.forget_eq,
    ← Category.assoc, SSet.const_comp]
  congr 2
  have h : ∀ v, simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌) v =
      (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋0⦌)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) v) := fun v ↦ by
    rw [simplicialObjectAugmentationInclusion_eq]
    rfl
  rw [h]
  have h2 : (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) (degreeVertex.{u} 0) =
      nerveVertex (op ⟨⦋0⦌⟩ : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom_inv_id (op ⦋0⦌)) _
  rw [h2]
  rfl

/-- In `N(Δ)ᵒᵖ` every vertex `[n]` admits an edge to `[0]`, given by a vertex `[0] → [n]`. -/
theorem nonempty_edge_degreeVertex_zero (k : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    Nonempty (SSet.Edge k (degreeVertex 0)) := by
  let e := nerveOpIso (AsSmall.{u} SimplexCategory)
  let j : (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) _⦋0⦌ := e.inv.app (op ⦋0⦌) k
  let c : (AsSmall.{u} SimplexCategory)ᵒᵖ := nerveEquiv j
  let g : AsSmall.up.obj ⦋0⦌ ⟶ c.unop :=
    AsSmall.up.map (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj c.unop) 0)
  let E := (nerve.edgeMk g.op).map e.hom
  have hk : e.hom.app (op ⦋0⦌) (nerveEquiv.symm (op c.unop)) = k := by
    have h1 : nerveEquiv.symm (op c.unop) = j := nerveEquiv.symm_apply_apply j
    rw [h1]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) k
  exact ⟨SSet.Edge.mk E.edge (E.src_eq.trans hk) E.tgt_eq⟩

/-- **HTT Proposition 6.2.3.4, universal property.** Let `U•` be a simplicial object of a
quasicategory `C`, and let `Φ : (N(Δ)ᵒᵖ ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` be a diagram whose inner cone exhibits
`V` as a colimit of `U•`, with outer cone point `X`. Write `p₀ : V → X` and `p : U₀ → X` for the
objects of `C_{/X}` given by the inner cone point and by the vertex `[0]`. For every
`(-1)`-truncated object `q` of `C_{/X}` (that is, every monomorphism into `X`), there is a map
`p₀ → q` in `C_{/X}` exactly when there is a map `p → q`. Since both mapping spaces are
`(-1)`-truncated, they are then both contractible or both empty. -/
theorem nonempty_edge_apex_iff [C.Quasicategory]
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    {q : (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hq : IsTruncatedObject (-1) q) :
    Nonempty (SSet.Edge (apex Φ) q) ↔ Nonempty (SSet.Edge (base Φ (degreeVertex 0)) q) := by
  have := quasicategory_simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ nonempty_edge_apex_of_forall hΦ hq fun k ↦ ?_⟩
  · obtain ⟨g⟩ := nonempty_edge_base_apex Φ (degreeVertex 0)
    exact ⟨g.comp f⟩
  · obtain ⟨g⟩ := nonempty_edge_degreeVertex_zero k
    exact ⟨(g.map (simplicialJoinInl _ Δ[0] ≫ overDiagram Φ)).comp f⟩

/-- **HTT Proposition 6.2.3.4, universal property, for monomorphisms.** In the setting of
`nonempty_edge_apex_iff`, let `q : E → X` be a monomorphism of `C`. Then `p₀ : V → X` maps to `q`
in `C_{/X}` exactly when `p : U₀ → X` does. -/
theorem nonempty_edge_apex_overcategoryVertex_iff [C.Quasicategory]
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    {e : C _⦋0⦌} {q : SSet.Edge e (target Φ)} (hq : IsMonomorphism q) :
    Nonempty (SSet.Edge (apex Φ) (overcategoryVertex q)) ↔
      Nonempty (SSet.Edge (base Φ (degreeVertex 0)) (overcategoryVertex q)) :=
  nonempty_edge_apex_iff hΦ ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) q).1 hq)

end CechTruncation

end

end HigherToposTheory
