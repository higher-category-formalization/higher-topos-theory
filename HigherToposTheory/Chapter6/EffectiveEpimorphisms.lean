module

public import HigherToposTheory.Chapter6.LeftExactAt
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter4.PointwiseKanExtensionUniqueness
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter1.UniqueHornHomotopyCategory
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Effective epimorphisms

[HTT §6.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604) (April 9, 2017,
PDF pp. 604–606, printed pp. 586–588), together with the notion of a simplicial resolution
introduced before Remark 6.1.4.4 (PDF p. 575, printed p. 557).

- `IsSimplicialResolution V`: the augmented simplicial object `V` is a colimit diagram.
- `augmentationEdge`: the edge `[0] → [-1]` of `N(Δ_+)ᵒᵖ`. A Čech nerve of a morphism
  `f : c → d` (`IsCechNerveOf V f`) is a Čech nerve that carries this edge to `f`.
- **Definition of effective epimorphisms** (after Corollary 6.2.3.5, using its condition (2)):
  `IsEffectiveEpimorphism f` says that some Čech nerve of `f` is a simplicial resolution.
  Pointwise right Kan extensions of the same diagram are homotopic, by the uniqueness part of
  HTT Proposition 4.3.2.15 (`PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension.areHomotopic`
  in `HigherToposTheory.Chapter4.PointwiseKanExtensionUniqueness`).
  Hence every Čech nerve of an effective epimorphism is a simplicial resolution
  (`IsEffectiveEpimorphism.isSimplicialResolution`, `isEffectiveEpimorphism_iff_forall`).
- `IsCechNerveOf.exists_of_areHomotopic`: Čech nerves can be moved along an equivalence of
  morphisms in `Fun(Δ¹, C)`, so `IsEffectiveEpimorphism` is invariant under such equivalences
  (`IsEffectiveEpimorphism.of_areHomotopic`).
- **Proposition 6.2.3.7**:
  (1) `isEffectiveEpimorphism_of_isIso`;
  (2) `isEffectiveEpimorphism_iff_of_homMk_eq`;
  (3) `IsEffectiveEpimorphism.map`, whose hypotheses match the printed ones, and the variant
  `IsEffectiveEpimorphism.map_of_isLeftExact` for left exact functors.
  The printed statement of (3) types the functor as `Y → X` but applies it to a morphism of `X`
  and concludes in `Y`; the functor here goes from the ∞-category of `f` to the other one.

The printed proposition assumes that the ∞-categories are semitopoi. The statements here assume
only that they are ∞-categories, together with the hypotheses that the proof uses: in (3),
left exactness at the two objects of `f` and preservation of colimit diagrams indexed by
`N(Δ)ᵒᵖ`. A left exact functor between presentable ∞-categories that preserves small colimits
satisfies these hypotheses, so the printed (3) follows from `IsEffectiveEpimorphism.map`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (exists_coherentCylinder_of_functionSpaceIsoClass_eq)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Čech nerves as right Kan extensions -/

/-- Two pointwise right Kan extensions of the same restriction have homotopic opposites, by
`PointwiseKanExtension.IsPointwiseRelativeRightKanExtension.areHomotopic_op` over the terminal
base. -/
theorem IsPointwiseRightKan.areHomotopic_op {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {F F' : B ⟶ C}
    (hF : IsPointwiseRightKan P F) (hF' : IsPointwiseRightKan P F')
    (h : (fullSubcategory B P).ι ≫ F = (fullSubcategory B P).ι ≫ F') :
    AreHomotopic (SSet.opFunctor.map F) (SSet.opFunctor.map F') := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) :=
    (quasicategory_iff_innerFibration C).1 inferInstance
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
        SSet.opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        have h1 := SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u})
        exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
  have hp : SSet.categoricalFibrations (SSet.opFunctor.map (terminal.from C)) := by
    have h1 : SSet.categoricalFibrations (terminal.from C.op) :=
      (SSet.quasicategory_iff_categoricalFibrations_terminal_from
        C.op).1 inferInstance
    have h2 : SSet.opFunctor.map (terminal.from C) =
        terminal.from C.op ≫ hTerm.from (⊤_ SSet.{u}) := hTerm.hom_ext _ _
    have : IsIso (hTerm.from (⊤_ SSet.{u})) := isIso_of_isTerminal terminalIsTerminal hTerm _
    rw [h2]
    exact SSet.categoricalFibrations.comp_mem _ _ h1 (SSet.categoricalFibrations.of_isIso _)
  rw [isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension] at hF hF'
  rw [h] at hF
  exact hF.areHomotopic_op hp hF'

/-! ### The augmentation edge of `N(Δ_+)ᵒᵖ` -/

/-- The augmentation edge `[0] → [-1]` of `N(Δ_+)ᵒᵖ`, opposite to the unique map `∅ → [0]`. -/
@[expose] def augmentationEdge : augmentedSimplicialObjectIndex.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op

/-- The augmentation edge as a map `Δ¹ ⟶ N(Δ_+)ᵒᵖ`. -/
abbrev augmentationEdgeMap : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
  SSet.yonedaEquiv.symm augmentationEdge

/-- The source of the augmentation edge is the vertex `[0]`. -/
theorem augmentationEdge_δ_one :
    augmentedSimplicialObjectIndex.{u}.δ 1 augmentationEdge = augmentedSimplexVertex 0 :=
  ComposableArrows.ext₀ rfl

/-- The target of the augmentation edge is the vertex `[-1]`. -/
theorem augmentationEdge_δ_zero :
    augmentedSimplicialObjectIndex.{u}.δ 0 augmentationEdge = augmentedEmptyVertex :=
  ComposableArrows.ext₀ rfl

private abbrev AugIdx := (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ

private theorem augmentationEdge_obj_degree (k : Fin 2) :
    augmentedSimplexDegree ((AsSmall.down).obj (augmentationEdge.{u}.obj k).unop) ≤ 0 := by
  fin_cases k
  · change ((0 : ℕ) : ℤ) ≤ 0
    simp
  · change (-1 : ℤ) ≤ 0
    omega

/-- The augmentation edge lies in `N(Δ_+^{≤ 0})ᵒᵖ`. -/
theorem augmentationEdge_mem :
    augmentationEdge.{u} ∈ (truncatedAugmentedSimplexIndex.{u} 0).obj (op ⦋1⦌) := by
  intro v
  exact augmentationEdge_obj_degree (v.toOrderHom 0)

private theorem range_augmentationEdgeMap_le :
    Subcomplex.range augmentationEdgeMap.{u} ≤ truncatedAugmentedSimplexIndex.{u} 0 := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  exact augmentationEdge_mem

/-- The augmentation edge as a map into `N(Δ_+^{≤ 0})ᵒᵖ`. -/
private def truncatedAugmentationEdgeMap :
    (Δ[1] : SSet.{u}) ⟶ (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}) :=
  Subcomplex.lift augmentationEdgeMap range_augmentationEdgeMap_le

private theorem augDegree_cases (a : AugIdx.{u})
    (ha : augmentedSimplexDegree ((AsSmall.down).obj a.unop) ≤ 0) :
    a = op (AsSmall.up.obj WithInitial.star) ∨ a = op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) := by
  obtain ⟨⟨a⟩⟩ := a
  cases a with
  | star => exact Or.inl rfl
  | of m =>
    right
    have hm : (m.len : ℤ) ≤ 0 := ha
    have hm' : m = ⦋0⦌ := SimplexCategory.ext (by change m.len = 0; omega)
    subst hm'
    rfl

private theorem subsingleton_augIdx_hom (a b : AugIdx.{u})
    (ha : augmentedSimplexDegree ((AsSmall.down).obj a.unop) ≤ 0)
    (hb : augmentedSimplexDegree ((AsSmall.down).obj b.unop) ≤ 0) : Subsingleton (a ⟶ b) := by
  constructor
  intro f g
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  rcases augDegree_cases a ha with rfl | rfl <;> rcases augDegree_cases b hb with rfl | rfl
  · exact WithInitial.starInitial.hom_ext _ _
  · exact (WithInitial.false_of_to_star f.unop.down).elim
  · exact WithInitial.starInitial.hom_ext _ _
  · exact SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)

private theorem surjective_truncatedAugmentationEdgeMap (n : ℕ) :
    Function.Surjective (truncatedAugmentationEdgeMap.{u}.app (op ⦋n⦌)) := by
  classical
  intro x
  let z : ComposableArrows AugIdx.{u} n := x.val
  have hdeg (i : Fin (n + 1)) :
      augmentedSimplexDegree ((AsSmall.down).obj (z.obj i).unop) ≤ 0 :=
    x.property (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
  let φ : Fin (n + 1) → Fin 2 := fun i ↦ if z.obj i = op (AsSmall.up.obj WithInitial.star) then 1 else 0
  have hφ : Monotone φ := by
    intro i j hij
    by_cases hi : z.obj i = op (AsSmall.up.obj WithInitial.star)
    · have hj : z.obj j = op (AsSmall.up.obj WithInitial.star) := by
        rcases augDegree_cases (z.obj j) (hdeg j) with h | h
        · exact h
        · exfalso
          let g : op (AsSmall.up.obj WithInitial.star) ⟶
              op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
            eqToHom hi.symm ≫ z.map (homOfLE hij) ≫ eqToHom h
          exact WithInitial.false_of_to_star g.unop.down
      simp [φ, hi, hj]
    · simp [φ, hi]
  let y : (Δ[1] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨φ, hφ⟩)
  refine ⟨y, Subtype.ext ?_⟩
  change augmentedSimplicialObjectIndex.{u}.map (stdSimplex.objEquiv y).op augmentationEdge = z
  have hobj (i : Fin (n + 1)) :
      (augmentedSimplicialObjectIndex.{u}.map (stdSimplex.objEquiv y).op augmentationEdge).obj i =
        z.obj i := by
    change augmentationEdge.{u}.obj (φ i) = z.obj i
    by_cases hi : z.obj i = op (AsSmall.up.obj WithInitial.star)
    · rw [hi]
      simp only [φ, hi, ite_true]
      rfl
    · rcases augDegree_cases (z.obj i) (hdeg i) with h | h
      · exact absurd h hi
      · rw [h]
        simp only [φ, hi, ite_false]
        rfl
  exact Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hobj i))
    (fun {i j} _ ↦ by
      have := subsingleton_augIdx_hom (z.obj i) (z.obj j) (hdeg i) (hdeg j)
      rw [← hobj i] at this
      exact Subsingleton.elim _ _)) hobj (fun _ ↦ rfl)

private instance epi_truncatedAugmentationEdgeMap : Epi truncatedAugmentationEdgeMap.{u} := by
  rw [NatTrans.epi_iff_epi_app]
  rintro ⟨⟨n⟩⟩
  rw [epi_iff_surjective]
  exact surjective_truncatedAugmentationEdgeMap n

private theorem yonedaEquiv_truncatedAugmentationEdgeMap :
    SSet.yonedaEquiv truncatedAugmentationEdgeMap.{u} = ⟨augmentationEdge, augmentationEdge_mem⟩ := by
  apply Subtype.ext
  change (truncatedAugmentedSimplexIndex.{u} 0).ι.app _ (SSet.yonedaEquiv truncatedAugmentationEdgeMap) = _
  rw [← SSet.yonedaEquiv_comp, truncatedAugmentationEdgeMap, Subcomplex.lift_ι, Equiv.apply_symm_apply]

/-- A diagram on `N(Δ_+^{≤ 0})ᵒᵖ` is determined by its value on the augmentation edge. -/
theorem truncatedAugmentedSimplexIndex_zero_hom_ext {C : SSet.{u}}
    {g g' : (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}) ⟶ C}
    (h : g.app (op ⦋1⦌) ⟨augmentationEdge, augmentationEdge_mem⟩ =
      g'.app (op ⦋1⦌) ⟨augmentationEdge, augmentationEdge_mem⟩) : g = g' := by
  rw [← cancel_epi truncatedAugmentationEdgeMap.{u}]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_truncatedAugmentationEdgeMap]
  exact h

/-- Two augmented simplicial objects with the same augmentation edge have the same restriction to
`N(Δ_+^{≤ 0})ᵒᵖ`. -/
theorem truncatedAugmentedSimplexIndex_zero_ι_comp_eq {C : SSet.{u}}
    {V V' : AugmentedSimplicialObjectIn C}
    (h : V.app (op ⦋1⦌) augmentationEdge = V'.app (op ⦋1⦌) augmentationEdge) :
    (truncatedAugmentedSimplexIndex.{u} 0).ι ≫ V = (truncatedAugmentedSimplexIndex.{u} 0).ι ≫ V' :=
  truncatedAugmentedSimplexIndex_zero_hom_ext h

private instance mono_augmentationEdgeMap : Mono augmentationEdgeMap.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro y y' hyy
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  have hi := congrArg (fun w : ComposableArrows AugIdx.{u} n ↦ w.obj i) hyy
  change augmentationEdge.{u}.obj ((stdSimplex.objEquiv y).toOrderHom i) =
    augmentationEdge.{u}.obj ((stdSimplex.objEquiv y').toOrderHom i) at hi
  generalize (stdSimplex.objEquiv y).toOrderHom i = a at hi
  generalize (stdSimplex.objEquiv y').toOrderHom i = b at hi
  have hdeg := congrArg (fun w : AugIdx.{u} ↦ augmentedSimplexDegree ((AsSmall.down).obj w.unop)) hi
  fin_cases a <;> fin_cases b
  · rfl
  · change ((0 : ℕ) : ℤ) = -1 at hdeg
    omega
  · change (-1 : ℤ) = ((0 : ℕ) : ℤ) at hdeg
    omega
  · rfl

/-! ### Simplicial resolutions and Čech nerves of a morphism -/

/-- **HTT §6.1.4.** An augmented simplicial object is a *simplicial resolution* if it is a colimit
diagram, that is, its value at `[-1]` is a colimit of its underlying simplicial object. -/
@[expose] def IsSimplicialResolution {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) : Prop :=
  IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V)

/-- A simplicial resolution is a geometric realization of its underlying simplicial object. -/
theorem isSimplicialResolution_iff_isGeometricRealization {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) :
    IsSimplicialResolution V ↔ IsGeometricRealization V.forget V :=
  ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩

/-- Homotopic augmented simplicial objects are simplicial resolutions together. -/
theorem IsSimplicialResolution.of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {V V' : AugmentedSimplicialObjectIn C} (hV : IsSimplicialResolution V)
    (h : AreHomotopic V V') : IsSimplicialResolution V' := by
  unfold IsSimplicialResolution at hV ⊢
  rw [augmentedSimplicialObjectConeEquiv_apply] at hV ⊢
  exact (isColimitDiagram_iff_of_areHomotopic (h.comp_left _)).1 hV

/-- Augmented simplicial objects with homotopic opposites are simplicial resolutions together. -/
theorem isSimplicialResolution_iff_of_areHomotopic_op {C : SSet.{u}} [C.Quasicategory]
    {V V' : AugmentedSimplicialObjectIn C}
    (h : AreHomotopic (SSet.opFunctor.map V) (SSet.opFunctor.map V')) :
    IsSimplicialResolution V ↔ IsSimplicialResolution V' := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  unfold IsSimplicialResolution
  rw [isColimitDiagram_iff_isLimitDiagram_opposite, isColimitDiagram_iff_isLimitDiagram_opposite,
    augmentedSimplicialObjectConeEquiv_apply, augmentedSimplicialObjectConeEquiv_apply,
    oppositeCoconeDiagram_postcomp, oppositeCoconeDiagram_postcomp]
  exact isLimitDiagram_iff_of_areHomotopic (h.comp_left _)

/-- Čech nerves are invariant under homotopy of augmented simplicial objects. -/
theorem IsCechNerve.of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {V V' : AugmentedSimplicialObjectIn C} (hV : IsCechNerve V) (h : AreHomotopic V V') :
    IsCechNerve V' :=
  fun x ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left _)).1 (hV x)

/-- `V` is a Čech nerve of the morphism `f : c → d`: it is a Čech nerve (HTT Proposition
6.1.2.11) whose augmentation edge `V₀ → V₋₁` is `f`. -/
@[expose] def IsCechNerveOf {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) : Prop :=
  IsCechNerve V ∧ V.app (op ⦋1⦌) augmentationEdge = f.edge

/-- The augmentation edge of `V`, as a map `Δ¹ ⟶ C`. -/
theorem augmentationEdgeMap_comp {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    augmentationEdgeMap ≫ V = SSet.yonedaEquiv.symm (V.app (op ⦋1⦌) augmentationEdge) := by
  rw [SSet.yonedaEquiv_symm_comp]

/-- The value of a Čech nerve of `f : c → d` at `[0]` is `c`. -/
theorem IsCechNerveOf.degree_zero {C : SSet.{u}} {V : AugmentedSimplicialObjectIn C}
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hV : IsCechNerveOf V f) :
    SSet.yonedaEquiv (V.forget.degree 0) = c := by
  rw [AugmentedSimplicialObjectIn.forget_degree]
  change SSet.yonedaEquiv (SSet.const (augmentedSimplexVertex 0) ≫ V) = c
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← augmentationEdge_δ_one, ← f.src_eq, ← hV.2]
  exact ConcreteCategory.congr_hom (V.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    augmentationEdge

/-- The value of a Čech nerve of `f : c → d` at `[-1]` is `d`. -/
theorem IsCechNerveOf.augmentation {C : SSet.{u}} {V : AugmentedSimplicialObjectIn C}
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hV : IsCechNerveOf V f) :
    V.app (op ⦋0⦌) augmentedEmptyVertex = d := by
  rw [← augmentationEdge_δ_zero, ← f.tgt_eq, ← hV.2]
  exact ConcreteCategory.congr_hom (V.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    augmentationEdge

/-- Two Čech nerves of the same morphism have homotopic opposites. -/
theorem IsCechNerveOf.areHomotopic_op {C : SSet.{u}} [C.Quasicategory]
    {V V' : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {f : SSet.Edge c d}
    (hV : IsCechNerveOf V f) (hV' : IsCechNerveOf V' f) :
    AreHomotopic (SSet.opFunctor.map V) (SSet.opFunctor.map V') := by
  let : (augmentedSimplicialObjectIndex.{u}).Quasicategory := by
    dsimp only [augmentedSimplicialObjectIndex]; infer_instance
  exact IsPointwiseRightKan.areHomotopic_op hV.1 hV'.1
    (truncatedAugmentedSimplexIndex_zero_ι_comp_eq (hV.2.trans hV'.2.symm))

/-- Two Čech nerves of the same morphism are simplicial resolutions together. -/
theorem IsCechNerveOf.isSimplicialResolution_iff {C : SSet.{u}} [C.Quasicategory]
    {V V' : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {f : SSet.Edge c d}
    (hV : IsCechNerveOf V f) (hV' : IsCechNerveOf V' f) :
    IsSimplicialResolution V ↔ IsSimplicialResolution V' :=
  isSimplicialResolution_iff_of_areHomotopic_op (hV.areHomotopic_op hV')

/-! ### Effective epimorphisms -/

/-- **HTT §6.2.3 (definition of effective epimorphisms).** A morphism `f : c → d` of `C` is an
*effective epimorphism* if it has a Čech nerve that is a simplicial resolution of `d`
(condition (2) of HTT Corollary 6.2.3.5). By `isEffectiveEpimorphism_iff_forall`, every Čech
nerve of an effective epimorphism is then a simplicial resolution. -/
@[expose] def IsEffectiveEpimorphism {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) : Prop :=
  ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f ∧ IsSimplicialResolution V

/-- Defining unfolding of `IsEffectiveEpimorphism`. -/
theorem isEffectiveEpimorphism_iff {C : SSet.{u}} {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsEffectiveEpimorphism f ↔
      ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f ∧ IsSimplicialResolution V :=
  Iff.rfl

/-- Every Čech nerve of an effective epimorphism is a simplicial resolution. -/
theorem IsEffectiveEpimorphism.isSimplicialResolution {C : SSet.{u}} [C.Quasicategory]
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f)
    {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerveOf V f) : IsSimplicialResolution V := by
  obtain ⟨W, hW, hres⟩ := hf
  exact (hW.isSimplicialResolution_iff hV).1 hres

/-- Given one Čech nerve of `f`, `f` is an effective epimorphism exactly when that Čech nerve is a
simplicial resolution. -/
theorem IsCechNerveOf.isEffectiveEpimorphism_iff {C : SSet.{u}} [C.Quasicategory]
    {V : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {f : SSet.Edge c d}
    (hV : IsCechNerveOf V f) : IsEffectiveEpimorphism f ↔ IsSimplicialResolution V :=
  ⟨fun hf ↦ hf.isSimplicialResolution hV, fun h ↦ ⟨V, hV, h⟩⟩

/-- If `f` has a Čech nerve, then "some Čech nerve of `f` is a simplicial resolution" and "every
Čech nerve of `f` is a simplicial resolution" are equivalent. -/
theorem isEffectiveEpimorphism_iff_forall {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}
    {f : SSet.Edge c d} (h : ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f) :
    IsEffectiveEpimorphism f ↔
      ∀ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f → IsSimplicialResolution V := by
  refine ⟨fun hf _ hV ↦ hf.isSimplicialResolution hV, fun hall ↦ ?_⟩
  obtain ⟨V, hV⟩ := h
  exact ⟨V, hV, hall V hV⟩

/-! ### Moving Čech nerves along equivalences of morphisms -/

/-- A Čech nerve of `f` can be moved along an equivalence `f ≃ g` in `Fun(Δ¹, C)`: there is a
Čech nerve of `g` homotopic to it. The proof lifts the equivalence along the restriction to the
augmentation edge, which is an isofibration. -/
theorem IsCechNerveOf.exists_of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {V : AugmentedSimplicialObjectIn C} {c d c' d' : C _⦋0⦌} {f : SSet.Edge c d}
    {g : SSet.Edge c' d'} (hV : IsCechNerveOf V f)
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) :
    ∃ V' : AugmentedSimplicialObjectIn C, IsCechNerveOf V' g ∧ AreHomotopic V V' := by
  let A := augmentedSimplicialObjectIndex.{u}
  let e := augmentationEdgeMap.{u}
  let R := (pre e).app C
  have hR := LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono e C
  obtain ⟨-, hlift⟩ := (SSet.quasicategoryIsofibrations_iff R).1 hR
  have hfV : e ≫ V = SSet.yonedaEquiv.symm f.edge := by
    rw [augmentationEdgeMap_comp, hV.2]
  obtain ⟨iso⟩ : Nonempty (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C
      (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)) ≅
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm g.edge))) :=
    Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨k, hk₀, hk₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices iso
  have sq : CommSq (SSet.const (SSet.functionSpaceVertexEquiv A C V)) coherentIso.sourceInclusion R k := by
    constructor
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, hk₀,
      SSet.functionSpaceVertexEquiv_pre, hfV]
  obtain ⟨⟨⟨l, hl₀, hl₁⟩⟩⟩ := hlift.sq_hasLift sq
  obtain ⟨V', hlV'⟩ : ∃ V' : AugmentedSimplicialObjectIn C,
      l.app (op ⦋0⦌) coherentIso.x₁ = SSet.functionSpaceVertexEquiv A C V' :=
    ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  have hlV : l.app (op ⦋0⦌) coherentIso.x₀ = SSet.functionSpaceVertexEquiv A C V := by
    have := congrArg SSet.yonedaEquiv hl₀
    rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at this
    exact this
  have hk1' : R.app (op ⦋0⦌) (l.app (op ⦋0⦌) coherentIso.x₁) = k.app (op ⦋0⦌) coherentIso.x₁ := by
    rw [← hl₁]
    rfl
  have hV'e : e ≫ V' = SSet.yonedaEquiv.symm g.edge := by
    apply (SSet.functionSpaceVertexEquiv _ C).injective
    rw [← SSet.functionSpaceVertexEquiv_pre, ← hk₁, ← hk1', hlV']
  have hVV' : AreHomotopic V V' := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    change Nonempty (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A C V) ≅
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A C V'))
    rw [← hlV, ← hlV']
    let a := coherentIso.hom.map l
    let inv := coherentIso.invStructHom.map l
    exact ⟨⟨HomotopyCategory.homMk a, HomotopyCategory.homMk inv.inv,
      by simpa using HomotopyCategory.homMk_comp_homMk inv.homInvId,
      by simpa using HomotopyCategory.homMk_comp_homMk inv.invHomId⟩⟩
  refine ⟨V', ⟨hV.1.of_areHomotopic hVV', ?_⟩, hVV'⟩
  have h2 := congrArg SSet.yonedaEquiv hV'e
  rw [augmentationEdgeMap_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  exact h2

/-- Effective epimorphisms are invariant under equivalence in `Fun(Δ¹, C)`. -/
theorem IsEffectiveEpimorphism.of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {c d c' d' : C _⦋0⦌} {f : SSet.Edge c d} {g : SSet.Edge c' d'}
    (hf : IsEffectiveEpimorphism f)
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) :
    IsEffectiveEpimorphism g := by
  obtain ⟨V, hV, hres⟩ := hf
  obtain ⟨V', hV', hVV'⟩ := hV.exists_of_areHomotopic h
  exact ⟨V', hV', hres.of_areHomotopic hVV'⟩

/-- Morphisms that are equivalent in `Fun(Δ¹, C)` are effective epimorphisms together. -/
theorem isEffectiveEpimorphism_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {c d c' d' : C _⦋0⦌} {f : SSet.Edge c d} {g : SSet.Edge c' d'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism g :=
  ⟨fun hf ↦ hf.of_areHomotopic h, fun hg ↦ hg.of_areHomotopic h.symm⟩

/-! ### Proposition 6.2.3.7 -/

/-- A square `Δ¹ × Δ¹ ⟶ C` whose edges `{v} × Δ¹` are equivalences exhibits its edges `Δ¹ × {0}`
and `Δ¹ × {1}` as equivalent objects of `Fun(Δ¹, C)`. -/
private theorem areHomotopic_of_square {C : SSet.{u}} [C.Quasicategory]
    (B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hB : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ B)) :
    AreHomotopic (SSet.ι₀ ≫ B) (SSet.ι₁ ≫ B) := by
  have bIso : IsEquivalenceEdge (curry B) := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    rw [uncurry_curry]
    exact hB v
  have hb₀ : edgeSource (curry B) = SSet.functionSpaceVertexEquiv _ C (SSet.ι₀ ≫ B) := by
    rw [← Equiv.symm_apply_eq, curry_vertex]
    rfl
  have hb₁ : edgeTarget (curry B) = SSet.functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ B) := by
    rw [← Equiv.symm_apply_eq, curry_vertex]
    rfl
  obtain ⟨e⟩ := edgeIso_of_invStruct (curry B) ((isIso_homMk_iff_nonempty_invStruct _).1 bIso)
  rw [hb₀, hb₁] at e
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨e⟩)

/-- The map `Δ¹ ⟶ C` of an edge `f` is an equivalence edge when `f` is an equivalence. -/
private theorem isEquivalenceEdge_yonedaEquiv_symm {C : SSet.{u}} [C.Quasicategory]
    {c d : C _⦋0⦌} (f : SSet.Edge c d) (hf : IsIso (HomotopyCategory.homMk f)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C) := by
  unfold IsEquivalenceEdge
  exact isIso_homMk_of_edge_eq f _ (by rw [Equiv.apply_symm_apply, Edge.mk'_edge]) hf

private theorem stdSimplex_one_vertex_cases (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    v = stdSimplex.obj₀Equiv.symm 0 ∨ v = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The constant map at the source of an equivalence `f` is equivalent to `f` in `Fun(Δ¹, C)`. -/
theorem areHomotopic_const_of_isIso {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (hf : IsIso (HomotopyCategory.homMk f)) :
    AreHomotopic (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C) (SSet.yonedaEquiv.symm f.edge) := by
  let fh : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  let z : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hz : z ≫ fh = SSet.const c := by
    rw [SSet.const_comp, ← f.src_eq]
    congr 1
    have := congrArg SSet.yonedaEquiv
      (edgeEndpointPoint_zero (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C))
    rwa [SSet.yonedaEquiv_const, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      at this
  have h₀ : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ intervalMin = z := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h₁ : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ intervalMin = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      intervalMin = z := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      intervalMin = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h := areHomotopic_of_square (intervalMin ≫ fh) (fun v ↦ by
    rcases stdSimplex_one_vertex_cases v with rfl | rfl
    · rw [← Category.assoc, hv₀, hz]
      exact isEquivalenceEdge_const c
    · rw [← Category.assoc, hv₁, Category.id_comp]
      exact isEquivalenceEdge_yonedaEquiv_symm f hf)
  rwa [← Category.assoc, ← Category.assoc, h₀, h₁, hz, Category.id_comp] at h

/-- Two homotopic edges with the same endpoints are equivalent in `Fun(Δ¹, C)`. -/
theorem areHomotopic_of_homMk_eq {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}
    {f g : SSet.Edge c d} (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) :
    AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge) := by
  have maps (p : C.Edge c d) :
      (edgeClassComparison C).map (SSet.HomotopyCategory.homMk p) =
        Truncated.HomotopyCategory₂.homMk p.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ (fun h ↦ h.homotopyCategory₂_fac)
      p.toTruncated
  obtain ⟨t⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp
    ((maps f).symm.trans ((congrArg (edgeClassComparison C).map h).trans (maps g)))
  let σ : Edge.CompStruct f (.id d) g := Edge.CompStruct.ofTruncated t
  let kOrd : Fin 2 × Fin 2 →o Fin 3 :=
    ⟨fun p ↦ if p.1 = 0 then 0 else if p.2 = 0 then 1 else 2, by
      rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
      revert ha hb
      revert a b a' b'
      decide⟩
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    ordinalProductMap kOrd ≫ SSet.yonedaEquiv.symm σ.simplex
  have h₀ : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 2 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have h₁ : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ordinalProductMap kOrd = stdSimplex.δ 1 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hv₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      ordinalProductMap kOrd = stdSimplex.δ 0 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  have hsq := areHomotopic_of_square B (fun v ↦ by
    rcases stdSimplex_one_vertex_cases v with rfl | rfl
    · rw [← Category.assoc, hv₀, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [← Category.assoc, hv₁, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
      exact isEquivalenceEdge_yonedaEquiv_symm (Edge.id d)
        (by rw [HomotopyCategory.homMk_id]; infer_instance))
  rwa [← Category.assoc, ← Category.assoc, h₀, h₁, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, σ.d₁] at hsq

/-- The constant augmented simplicial object at `x` is a simplicial resolution. -/
theorem isSimplicialResolution_const {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsSimplicialResolution (SSet.const x : AugmentedSimplicialObjectIn C) := by
  obtain ⟨V, ⟨hV, hres⟩, -⟩ := isEffectiveGroupoid_const x
  have hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun y ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj y.unop))).op)
      (fun y f ↦ by
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hWCNerve : IsWeaklyContractible (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    isWeaklyContractible_nerve_of_isInitial hInit
  have hWC : IsWeaklyContractible (simplexCategoryNerve.{u}).op := by
    have hIso : (simplexCategoryNerve.{u}).op ≅ nerve (AsSmall.{u} SimplexCategory)ᵒᵖ :=
      (nerveOpIso (AsSmall.{u} SimplexCategory)).symm
    exact (isWeaklyContractible_iff_of_iso hIso).2 hWCNerve
  unfold IsSimplicialResolution
  rw [augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const]
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hWC
    (SSet.const x) (fun e ↦ isIso_homMk_const_edge x e)
    (SSet.const x) (SSet.comp_const _ _)).2
    (fun e ↦ isIso_homMk_const_edge x e)

/-- The constant augmented simplicial object at `x` is a Čech nerve of the identity of `x`. -/
theorem isCechNerveOf_const {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsCechNerveOf (SSet.const x : AugmentedSimplicialObjectIn C) (SSet.Edge.id x) := by
  refine ⟨isCechNerve_const x, ?_⟩
  have hMap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
    ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ 0).op x
  rw [hMap]

/-- **HTT Proposition 6.2.3.7(1)** for identities: the identity of an object is an effective
epimorphism. -/
theorem isEffectiveEpimorphism_id {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsEffectiveEpimorphism (SSet.Edge.id x) :=
  ⟨SSet.const x, isCechNerveOf_const x, isSimplicialResolution_const x⟩

/-- **HTT Proposition 6.2.3.7(1).** Every equivalence is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_isIso {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (hf : IsIso (HomotopyCategory.homMk f)) :
    IsEffectiveEpimorphism f := by
  refine (isEffectiveEpimorphism_id c).of_areHomotopic ?_
  have h : (SSet.yonedaEquiv.symm (SSet.Edge.id c).edge : (Δ[1] : SSet.{u}) ⟶ C) =
      SSet.const c := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  rw [h]
  exact areHomotopic_const_of_isIso f hf

/-- **HTT Proposition 6.2.3.7(2).** Homotopic morphisms are effective epimorphisms together. -/
theorem isEffectiveEpimorphism_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {c d : C _⦋0⦌} {f g : SSet.Edge c d}
    (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism g :=
  isEffectiveEpimorphism_iff_of_areHomotopic (areHomotopic_of_homMk_eq h)

/-- **HTT Proposition 6.2.3.7(3)**, with the hypotheses its proof uses. Let `F : C ⟶ D` be left
exact at the source and target of an effective epimorphism `f` of `C` (Definition 6.1.4.1) and
preserve colimits of simplicial objects. Then `F(f)` is an effective epimorphism of `D`. This is
the form that matches the printed hypotheses: a left exact functor that preserves small colimits
satisfies them. The printed statement gives the functor as `Y → X`; it goes from the
∞-category containing `f`. -/
theorem IsEffectiveEpimorphism.map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f) {F : C ⟶ D}
    (hc : IsLeftExactAt F c) (hd : IsLeftExactAt F d)
    (hF : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F)) :
    IsEffectiveEpimorphism (f.map F) := by
  obtain ⟨V, hV, hres⟩ := hf
  refine ⟨V ≫ F, ⟨?_, ?_⟩, ?_⟩
  · exact isCechNerve_comp_of_isLeftExactAt hV.1 (hV.degree_zero ▸ hc) (hV.augmentation ▸ hd)
  · change F.app (op ⦋1⦌) (V.app (op ⦋1⦌) augmentationEdge) = F.app (op ⦋1⦌) f.edge
    rw [hV.2]
  · unfold IsSimplicialResolution at hres ⊢
    rw [augmentedSimplicialObjectConeEquiv_apply] at hres ⊢
    rw [← Category.assoc]
    exact hF _ hres

/-- A variant of **HTT Proposition 6.2.3.7(3)** for left exact functors. The hypothesis `hcolim`
asks `F` to preserve every colimit diagram indexed by a simplicial set in `SSet.{u}`, which is
stronger than preserving small colimits when `C` and `D` are presentable in a smaller universe.
`IsEffectiveEpimorphism.map` is the form that matches the printed hypotheses. -/
theorem IsEffectiveEpimorphism.map_of_isLeftExact {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {c d : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f)
    {F : C ⟶ D} (hF : IsLeftExact F)
    (hcolim : ∀ {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C),
      IsColimitDiagram q → IsColimitDiagram (q ≫ F)) :
    IsEffectiveEpimorphism (f.map F) :=
  hf.map (hF.isLeftExactAt c) (hF.isLeftExactAt d) (fun q hq ↦ hcolim q hq)

end

end HigherToposTheory
