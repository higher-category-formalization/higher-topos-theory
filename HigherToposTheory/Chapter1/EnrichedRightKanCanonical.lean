module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.EnrichedRightKanHomTest
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory

/-!
# Canonical enriched homotopy right Kan extension Hom test

[HTT Proposition A.3.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=894),
April 9, 2017, printed pp. 876–877.

This module specializes `isHomotopyRightKan_tfae_representedHom` and
`representedHomKanIso_homEquiv` to the canonical right Kan adjunctions `f^* ⊣ f_*`
constructed in HTT Proposition A.3.3.7 (`extensionRightAdjunction`) and the
canonical injective and projective diagram model structures of HTT Proposition
A.3.3.2 (`exists_injectiveEnrichedDiagramModel`, `exists_projectiveEnrichedDiagramModel`).

Under the exact source hypotheses — an excellent model category `V`, a combinatorial
`V`-enriched model category `A`, a functor `f : C ⟶ D` between small `V`-enriched
categories, projectively fibrant diagrams `F` and `G`, and a map `η : G ⟶ f_* F` —
all auxiliary supplied parameters (`adjA`, `adjV`, `HasInjectiveClasses`,
`EnrichedModelTensors`) are discharged canonically.

Because `Functor.IsLeftAdjoint` is a `Prop`, the canonical right Kan extension
`extensionRight` and adjunction `extensionRightAdjunction` depend neither on the
choice of enriched tensors/cotensors nor on the proof of existence. Likewise,
`IsHomotopyRightKan` is independent of the choice of injective model structure
instance satisfying `HasInjectiveClasses`, and the induced map `η_a : G_a ⟶ f_* F_a`
is independent of the choice of tensors.
-/

@[expose] public section

open CategoryTheory Category Limits MorphismProperty MonoidalCategory MonoidalClosed
  HomotopicalAlgebra HigherToposTheory.EnrichedModel
open scoped MonoidalClosed

universe u v w a h

namespace HigherToposTheory.EnrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Bridges

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [ModelCategory V]

/-- Every closed symmetric excellent model category is a monoidal model category
(HTT Definition A.3.2.16 and Definition A.3.1.2). -/
theorem isMonoidalModelCategory_of_isExcellent (hV : IsExcellentModelCategory V) :
    IsMonoidalModelCategory V where
  tensor := hV.isLeftQuillenBifunctor_tensor
  isCofibrant_unit := hV.allCofibrant (𝟙_ V)
  tensorLeft_isLeftAdjoint a := (ihom.adjunction a).isLeftAdjoint
  tensorRight_isLeftAdjoint a :=
    ((ihom.adjunction a).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight a)).isLeftAdjoint

omit [MonoidalClosed V] in
/-- Every excellent model category is combinatorial (HTT Definition A.3.2.16 (A1)). -/
theorem isCombinatorialModelCategory_of_isExcellent (hV : IsExcellentModelCategory V) :
    IsCombinatorialModelCategory.{w} V where
  isLocallyPresentable := hV.isLocallyPresentable
  exists_generatingCofibrations := hV.exists_cofibrationGenerators
  exists_generatingTrivialCofibrations := hV.exists_trivialCofibrationGenerators

end Bridges

section SelfTensors

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  [ModelCategory V] [hV : IsMonoidalModelCategory V]

/-- In a closed monoidal model category, the self-enriched tensors are model-compatible. -/
theorem isModelCompatible_selfEnrichedTensors :
    (selfEnrichedTensors V).IsModelCompatible :=
  ((selfEnrichedTensors V).isLeftQuillenBifunctor_iff
    (selfEnrichedCotensors hV.tensorRight_isLeftAdjoint)).1
    (isEnrichedModelCategory_self.tensor (selfEnrichedTensors V))

end SelfTensors

section BasicEquivalences

/-- The restriction functor in `EnrichedRightKanHomTest` is definitionally equal to the
canonical restriction functor of HTT Proposition A.3.3.7. -/
theorem homTestRestriction_eq_restriction
    {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C : Type w} [EnrichedCategory V C] {D : Type w} [EnrichedCategory V D]
    (f : EnrichedFunctor V C D) :
    homTestRestriction A f = restriction A f := rfl

/-- Unfolding `IsHomotopyRightKan` on the mate of `η : G ⟶ R.obj F` gives the exact
definition in HTT §A.3.3 (printed p. 876): there exists a weak equivalence `i : F ⟶ F'`
into a fibrant object `F'` such that `η ≫ R.map i` is a weak equivalence. -/
theorem isHomotopyRightKan_symm_iff
    {B' : Type*} [Category* B'] [ModelCategory B']
    {B : Type*} [Category* B] [ModelCategory B]
    {L : B' ⥤ B} {R : B ⥤ B'} (adj : L ⊣ R) {F : B} {G : B'} (η : G ⟶ R.obj F) :
    IsHomotopyRightKan adj ((adj.homEquiv G F).symm η) ↔
      ∃ (F' : B) (_ : IsFibrant F') (i : F ⟶ F'), WeakEquivalence i ∧
        WeakEquivalence (η ≫ R.map i) := by
  unfold IsHomotopyRightKan
  refine exists_congr fun F' ↦ exists_congr fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]

/-- Two model structures on `EnrichedFunctorCategory V C A` with the injective left classes
have the same fibrations. -/
theorem HasInjectiveClasses.fibrations_eq
    {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    {C : Type w} [EnrichedCategory V C]
    (M : ModelCategory (EnrichedFunctorCategory V C A))
    (hM : letI := M; HasInjectiveClasses (V := V) (C := C) (A := A)) :
    (letI := M; fibrations (EnrichedFunctorCategory V C A)) = injectiveFibrations := by
  let := M
  rw [← trivialCofibrations_rlp]
  change (cofibrations (EnrichedFunctorCategory V C A) ⊓
    weakEquivalences (EnrichedFunctorCategory V C A)).rlp = _
  rw [hM.cof, hM.weq]
  rfl

/-- `IsHomotopyRightKan` is independent of the choice of injective model structure instances
satisfying `HasInjectiveClasses`. -/
theorem isHomotopyRightKan_iff_of_hasInjectiveClasses
    {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {L : EnrichedFunctorCategory V D A ⥤ EnrichedFunctorCategory V C A}
    {R : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
    (adj : L ⊣ R)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : L.obj G ⟶ F)
    (MC₁ MC₂ : ModelCategory (EnrichedFunctorCategory V C A))
    (MD₁ MD₂ : ModelCategory (EnrichedFunctorCategory V D A))
    (hC₁ : letI := MC₁; HasInjectiveClasses (V := V) (C := C) (A := A))
    (hC₂ : letI := MC₂; HasInjectiveClasses (V := V) (C := C) (A := A))
    (hD₁ : letI := MD₁; HasInjectiveClasses (V := V) (C := D) (A := A))
    (hD₂ : letI := MD₂; HasInjectiveClasses (V := V) (C := D) (A := A)) :
    (letI := MC₁; letI := MD₁; IsHomotopyRightKan adj η) ↔
      (letI := MC₂; letI := MD₂; IsHomotopyRightKan adj η) := by
  have hfibC :
      ∀ X : EnrichedFunctorCategory V C A,
        (letI := MC₁; IsFibrant X) ↔ (letI := MC₂; IsFibrant X) := by
    intro X
    have h₁ := HasInjectiveClasses.fibrations_eq MC₁ hC₁
    have h₂ := HasInjectiveClasses.fibrations_eq MC₂ hC₂
    have heq : (letI := MC₁; fibrations (EnrichedFunctorCategory V C A)) =
        (letI := MC₂; fibrations (EnrichedFunctorCategory V C A)) := h₁.trans h₂.symm
    constructor <;> intro h
    · let := MC₂
      rw [isFibrant_iff, fibration_iff, ← heq]
      let := MC₁
      exact (fibration_iff _).1 ((isFibrant_iff X).1 h)
    · let := MC₁
      rw [isFibrant_iff, fibration_iff, heq]
      let := MC₂
      exact (fibration_iff _).1 ((isFibrant_iff X).1 h)
  have hweqC :
      ∀ {X Y : EnrichedFunctorCategory V C A} (g : X ⟶ Y),
        (letI := MC₁; WeakEquivalence g) ↔ (letI := MC₂; WeakEquivalence g) := by
    intro X Y g
    have h₁ : (letI := MC₁; weakEquivalences (EnrichedFunctorCategory V C A)) =
        diagramWeakEquivalences := by
      let := MC₁
      exact hC₁.weq
    have h₂ : (letI := MC₂; weakEquivalences (EnrichedFunctorCategory V C A)) =
        diagramWeakEquivalences := by
      let := MC₂
      exact hC₂.weq
    have heq : (letI := MC₁; weakEquivalences (EnrichedFunctorCategory V C A)) =
        (letI := MC₂; weakEquivalences (EnrichedFunctorCategory V C A)) := h₁.trans h₂.symm
    constructor <;> intro h
    · let := MC₂
      rw [weakEquivalence_iff, ← heq]
      let := MC₁
      exact (weakEquivalence_iff g).1 h
    · let := MC₁
      rw [weakEquivalence_iff, heq]
      let := MC₂
      exact (weakEquivalence_iff g).1 h
  have hweqD :
      ∀ {X Y : EnrichedFunctorCategory V D A} (g : X ⟶ Y),
        (letI := MD₁; WeakEquivalence g) ↔ (letI := MD₂; WeakEquivalence g) := by
    intro X Y g
    have h₁ : (letI := MD₁; weakEquivalences (EnrichedFunctorCategory V D A)) =
        diagramWeakEquivalences := by
      let := MD₁
      exact hD₁.weq
    have h₂ : (letI := MD₂; weakEquivalences (EnrichedFunctorCategory V D A)) =
        diagramWeakEquivalences := by
      let := MD₂
      exact hD₂.weq
    have heq : (letI := MD₁; weakEquivalences (EnrichedFunctorCategory V D A)) =
        (letI := MD₂; weakEquivalences (EnrichedFunctorCategory V D A)) := h₁.trans h₂.symm
    constructor <;> intro h
    · let := MD₂
      rw [weakEquivalence_iff, ← heq]
      let := MD₁
      exact (weakEquivalence_iff g).1 h
    · let := MD₁
      rw [weakEquivalence_iff, heq]
      let := MD₂
      exact (weakEquivalence_iff g).1 h
  constructor
  · rintro ⟨F', hF', i, hi, hw⟩
    exact ⟨F', (hfibC F').1 hF', i, (hweqC i).1 hi, (hweqD _).1 hw⟩
  · rintro ⟨F', hF', i, hi, hw⟩
    exact ⟨F', (hfibC F').2 hF', i, (hweqC i).2 hi, (hweqD _).2 hw⟩

/-- A diagram is fibrant in any projective model structure on `EnrichedFunctorCategory V C A`
if and only if it is objectwise fibrant in `A`. -/
theorem isFibrant_projective_iff
    {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    {C : Type w} [EnrichedCategory V C]
    (hT : Nonempty (EnrichedTensors V A))
    [ModelCategory (EnrichedFunctorCategory V C A)]
    (hfib : fibrations (EnrichedFunctorCategory V C A) = projectiveFibrations)
    (F : EnrichedFunctorCategory V C A) :
    IsFibrant F ↔ ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x) := by
  obtain ⟨T⟩ := hT
  let (B : A) : (eCoyoneda V B).IsRightAdjoint := (T.tensorParameterAdjunction B).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) V A :=
    ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
  have heval (x : C) :
      PreservesLimitsOfShape (Discrete PEmpty.{1})
        (evaluation (V := V) (C := C) (A := A) x) :=
    evaluation_preservesLimitsOfShape x
  rw [isFibrant_iff, fibration_iff, hfib]
  refine forall_congr' fun x ↦ ?_
  let : PreservesLimitsOfShape (Discrete PEmpty.{1})
      (evaluation (V := V) (C := C) (A := A) x) := heval x
  let e : (evaluation (V := V) (C := C) (A := A) x).obj (⊤_ EnrichedFunctorCategory V C A) ≅
      ⊤_ A :=
    PreservesTerminal.iso (evaluation x)
  have hcomp : component (terminal.from F) x ≫ e.hom = terminal.from (F.toEnrichedFunctor.obj x) :=
    terminal.hom_ext _ _
  rw [isFibrant_iff, fibration_iff, ← hcomp]
  exact ((fibrations A).cancel_right_of_respectsIso (component (terminal.from F) x) e.hom).symm

end BasicEquivalences

section CanonicalStructures

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [ModelCategory V] [hVm : IsMonoidalModelCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]

/-- Existence of the canonical injective model structure on `EnrichedFunctorCategory V C A`
from combinatoriality of `A`, enriched model compatibility, and cofibrancy of all objects of `V`
(HTT Proposition A.3.3.2). -/
theorem exists_injectiveEnrichedDiagramModel_of_combinatorial
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    ∃ M : ModelCategory (EnrichedFunctorCategory V C A),
      letI := M
      HasInjectiveClasses (V := V) (C := C) (A := A) ∧
      fibrations (EnrichedFunctorCategory V C A) = injectiveFibrations ∧
      IsCombinatorialModelCategory.{w} (EnrichedFunctorCategory V C A) := by
  have := hA_comb.isLocallyPresentable
  obtain ⟨T⟩ := hA_enr.tensored
  obtain ⟨S⟩ := hA_enr.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff S).1 (hA_enr.tensor T)
  obtain ⟨I, J, _, _, _, _, hI, hJ⟩ := hA_comb.exists_generators
  obtain ⟨M, K, L, hK, hL, hLP, hC, hW, hF, hCK, hTL⟩ :=
    exists_injectiveEnrichedDiagramModel (C := C) T S hVcof hT I J hI hJ
  exact ⟨M, ⟨hC, hW⟩, hF, ⟨hLP, ⟨K, hK, hCK⟩, ⟨L, hL, hTL⟩⟩⟩

/-- Existence of the canonical projective model structure on `EnrichedFunctorCategory V C A`
from combinatoriality of `A`, enriched model compatibility, and cofibrancy of all objects of `V`
(HTT Proposition A.3.3.2). -/
theorem exists_projectiveEnrichedDiagramModel_of_combinatorial
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    ∃ M : ModelCategory (EnrichedFunctorCategory V C A),
      letI := M
      cofibrations (EnrichedFunctorCategory V C A) = projectiveCofibrations ∧
      weakEquivalences (EnrichedFunctorCategory V C A) = diagramWeakEquivalences ∧
      fibrations (EnrichedFunctorCategory V C A) = projectiveFibrations ∧
      IsCombinatorialModelCategory.{w} (EnrichedFunctorCategory V C A) := by
  have := hA_comb.isLocallyPresentable
  obtain ⟨T⟩ := hA_enr.tensored
  obtain ⟨S⟩ := hA_enr.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff S).1 (hA_enr.tensor T)
  obtain ⟨I, J, _, _, _, _, hI, hJ⟩ := hA_comb.exists_generators
  obtain ⟨M, hLP, hC, hW, hF, hCK, hTL⟩ :=
    exists_projectiveEnrichedDiagramModel (C := C) T S hVcof hT I J hI hJ
  exact ⟨M, hC, hW, hF, ⟨hLP, ⟨_, inferInstance, hCK⟩, ⟨_, inferInstance, hTL⟩⟩⟩

/-- The canonical injective model structure on `EnrichedFunctorCategory V C A` (HTT A.3.3.2). -/
@[instance_reducible]
def canonicalInjectiveDiagramModel
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    ModelCategory (EnrichedFunctorCategory V C A) :=
  (exists_injectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose

theorem canonicalInjectiveDiagramModel_hasInjectiveClasses
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    letI := canonicalInjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
    HasInjectiveClasses (V := V) (C := C) (A := A) :=
  (exists_injectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose_spec.1

theorem canonicalInjectiveDiagramModel_fibrations
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    letI := canonicalInjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
    fibrations (EnrichedFunctorCategory V C A) = injectiveFibrations :=
  (exists_injectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose_spec.2.1

theorem canonicalInjectiveDiagramModel_isCombinatorial
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    letI := canonicalInjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
    IsCombinatorialModelCategory.{w} (EnrichedFunctorCategory V C A) :=
  (exists_injectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose_spec.2.2

/-- The canonical projective model structure on `EnrichedFunctorCategory V C A` (HTT A.3.3.2). -/
@[instance_reducible]
def canonicalProjectiveDiagramModel
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    ModelCategory (EnrichedFunctorCategory V C A) :=
  (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose

theorem canonicalProjectiveDiagramModel_fibrations
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A) :
    letI := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
    fibrations (EnrichedFunctorCategory V C A) = projectiveFibrations :=
  (exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C) hVcof hA_comb hA_enr).choose_spec.2.2.1

theorem canonicalProjectiveDiagramModel_isFibrant_iff
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (F : EnrichedFunctorCategory V C A) :
    (letI := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr; IsFibrant F) ↔
      ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x) := by
  let := canonicalProjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
  exact isFibrant_projective_iff hA_enr.tensored
    (canonicalProjectiveDiagramModel_fibrations hVcof hA_comb hA_enr) F

/-- The restriction functor `f^* : A^D ⥤ A^C` is a left adjoint for every combinatorial
`V`-enriched model category `A` (HTT Proposition A.3.3.7). -/
theorem restriction_isLeftAdjoint_of_combinatorial
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D) :
    (restriction A f).IsLeftAdjoint := by
  have := hA_comb.isLocallyPresentable
  exact restriction_isLeftAdjoint hA_enr.tensored.some hA_enr.cotensored.some f

/-- The canonical enriched right Kan extension `f_* : A^C ⥤ A^D` from HTT Proposition A.3.3.7,
depending only on `IsCombinatorialModelCategory` and `IsEnrichedModelCategory`.
By proof irrelevance of `Functor.IsLeftAdjoint`, this is definitionally equal to
`extensionRight T S f` for every choice of tensors `T` and cotensors `S`. -/
def canonicalExtensionRight
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D) :
    EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A :=
  letI := restriction_isLeftAdjoint_of_combinatorial hA_comb hA_enr f
  (restriction A f).rightAdjoint

/-- The canonical restriction–right Kan adjunction `f^* ⊣ f_*` from HTT Proposition A.3.3.7.
Definitionally equal to `extensionRightAdjunction T S f` for every `T` and `S`. -/
def canonicalExtensionRightAdjunction
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D) :
    restriction A f ⊣ canonicalExtensionRight hA_comb hA_enr f :=
  letI := restriction_isLeftAdjoint_of_combinatorial hA_comb hA_enr f
  Adjunction.ofIsLeftAdjoint _

theorem canonicalExtensionRight_eq_extensionRight
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (f : EnrichedFunctor V C D) :
    letI := hA_comb.isLocallyPresentable
    canonicalExtensionRight hA_comb hA_enr f = extensionRight T S f := rfl

theorem canonicalExtensionRightAdjunction_eq_extensionRightAdjunction
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (f : EnrichedFunctor V C D) :
    letI := hA_comb.isLocallyPresentable
    canonicalExtensionRightAdjunction hA_comb hA_enr f = extensionRightAdjunction T S f := rfl

end CanonicalStructures

section RepresentedHomMap

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- The canonical induced map `η_a : G_a ⟶ f_* F_a` on represented Hom diagrams
determined by `η : G ⟶ R.obj F`. It is independent of any choice of enriched tensors. -/
def representedHomKanMap (a : A) {f : EnrichedFunctor V C D}
    {R : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
    {S : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adjA : restriction A f ⊣ R) (adjV : restriction V f ⊣ S)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : G ⟶ R.obj F) :
    (representedHom a).obj G ⟶ S.obj ((representedHom a).obj F) :=
  adjV.homEquiv _ _ (representedHomKanTransformation a ((adjA.homEquiv G F).symm η))

/-- The canonical induced map `η_a : G_a ⟶ f_* F_a` factors as `(representedHom a).map η`
followed by the canonical mate isomorphism `(f_* F)_a ≅ f_* (F_a)` for every choice of tensors. -/
theorem representedHomKanMap_eq (T : EnrichedTensors V A) (a : A) {f : EnrichedFunctor V C D}
    {R : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A}
    {S : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adjA : restriction A f ⊣ R) (adjV : restriction V f ⊣ S)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : G ⟶ R.obj F) :
    representedHomKanMap a adjA adjV η =
      (representedHom a).map η ≫ (representedHomKanIso T a adjA adjV).hom.app F := by
  have h := representedHomKanIso_homEquiv T a adjA adjV ((adjA.homEquiv G F).symm η)
  change adjV.homEquiv _ _ (representedHomKanTransformation a ((adjA.homEquiv G F).symm η)) =
    (representedHom a).map (adjA.homEquiv G F ((adjA.homEquiv G F).symm η)) ≫
      (representedHomKanIso T a adjA adjV).hom.app F at h
  rw [Equiv.apply_symm_apply] at h
  exact h

end RepresentedHomMap

section CanonicalSpecialization

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  [ModelCategory V] [hVm : IsMonoidalModelCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]

/-- Specialization of `representedHomKanIso_homEquiv` to the canonical right Kan adjunctions
of HTT Proposition A.3.3.7. -/
theorem representedHomKanIso_extensionRight_homEquiv
    (hV_comb : IsCombinatorialModelCategory.{w} V)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (T : EnrichedTensors V A) (a : A) (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : (restriction A f).obj G ⟶ F) :
    let adjA := canonicalExtensionRightAdjunction hA_comb hA_enr f
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    adjV.homEquiv _ _ (representedHomKanTransformation a η) =
      (representedHom a).map (adjA.homEquiv G F η) ≫
        (representedHomKanIso T a adjA adjV).hom.app F :=
  representedHomKanIso_homEquiv T a
    (canonicalExtensionRightAdjunction hA_comb hA_enr f)
    (canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f) η

/-- Canonical specialization of HTT Proposition A.3.3.12 for any four injective diagram
model structures satisfying `HasInjectiveClasses`, using the canonical A.3.3.7 right
adjoints for both `A` and `V`. -/
theorem isHomotopyRightKan_tfae_canonical_of_hasInjectiveClasses
    (hV_comb : IsCombinatorialModelCategory.{w} V)
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    [ModelCategory (EnrichedFunctorCategory V C A)]
    [ModelCategory (EnrichedFunctorCategory V D A)]
    [ModelCategory (EnrichedFunctorCategory V C V)]
    [ModelCategory (EnrichedFunctorCategory V D V)]
    (hCA : HasInjectiveClasses (V := V) (C := C) (A := A))
    (hDA : HasInjectiveClasses (V := V) (C := D) (A := A))
    (hCV : HasInjectiveClasses (V := V) (C := C) (A := V))
    (hDV : HasInjectiveClasses (V := V) (C := D) (A := V))
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : G ⟶ (canonicalExtensionRight hA_comb hA_enr f).obj F)
    (hF : ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x))
    (hG : ∀ x : D, IsFibrant (G.toEnrichedFunctor.obj x)) :
    let adjA := canonicalExtensionRightAdjunction hA_comb hA_enr f
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    List.TFAE [
      IsHomotopyRightKan adjA ((adjA.homEquiv G F).symm η),
      ∀ (a : A) [IsCofibrant a],
        IsHomotopyRightKan adjV ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η)),
      ∀ (a : A) [IsCofibrant a] [IsFibrant a],
        IsHomotopyRightKan adjV ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η))] := by
  obtain ⟨T⟩ := hA_enr.tensored
  obtain ⟨S⟩ := hA_enr.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff S).1 (hA_enr.tensor T)
  let M : EnrichedModelTensors V A := hA_enr.modelTensors T
  have hTFAE := isHomotopyRightKan_tfae_representedHom T M hT hVcof hCA hDA hCV hDV
    (canonicalExtensionRightAdjunction hA_comb hA_enr f)
    (canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f) η hF hG
  dsimp only [representedHomKanMap]
  simp only [Equiv.symm_apply_apply]
  exact hTFAE

/-- Canonical specialization of HTT Proposition A.3.3.12 using the canonical injective
diagram model structures of A.3.3.2 and canonical right Kan adjunctions of A.3.3.7,
under general combinatorial monoidal model hypotheses on `V` (with all objects cofibrant). -/
theorem isHomotopyRightKan_tfae_canonical_general
    (hV_comb : IsCombinatorialModelCategory.{w} V)
    (hVcof : ∀ K : V, IsCofibrant K)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : G ⟶ (canonicalExtensionRight hA_comb hA_enr f).obj F)
    (hF : ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x))
    (hG : ∀ x : D, IsFibrant (G.toEnrichedFunctor.obj x)) :
    letI := canonicalInjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := D) hVcof hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := C) hVcof hV_comb isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hVcof hV_comb isEnrichedModelCategory_self
    let adjA := canonicalExtensionRightAdjunction hA_comb hA_enr f
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    List.TFAE [
      IsHomotopyRightKan adjA ((adjA.homEquiv G F).symm η),
      ∀ (a : A) [IsCofibrant a],
        IsHomotopyRightKan adjV ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η)),
      ∀ (a : A) [IsCofibrant a] [IsFibrant a],
        IsHomotopyRightKan adjV ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η))] := by
  let := canonicalInjectiveDiagramModel (C := C) hVcof hA_comb hA_enr
  let := canonicalInjectiveDiagramModel (C := D) hVcof hA_comb hA_enr
  let := canonicalInjectiveDiagramModel (C := C) hVcof hV_comb isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hVcof hV_comb isEnrichedModelCategory_self
  exact isHomotopyRightKan_tfae_canonical_of_hasInjectiveClasses hV_comb hVcof hA_comb hA_enr
    (canonicalInjectiveDiagramModel_hasInjectiveClasses hVcof hA_comb hA_enr)
    (canonicalInjectiveDiagramModel_hasInjectiveClasses hVcof hA_comb hA_enr)
    (canonicalInjectiveDiagramModel_hasInjectiveClasses hVcof hV_comb isEnrichedModelCategory_self)
    (canonicalInjectiveDiagramModel_hasInjectiveClasses hVcof hV_comb isEnrichedModelCategory_self)
    f η hF hG

end CanonicalSpecialization

section PropositionA3312

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [ModelCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]

/-- **HTT Proposition A.3.3.12** (April 9, 2017, printed pp. 876–877).
Let `V` be an excellent model category, `A` a combinatorial `V`-enriched model category,
and `f : C ⟶ D` a functor between small `V`-enriched categories. Given projectively fibrant
diagrams `F ∈ A^C`, `G ∈ A^D` and a map `η : G ⟶ f_* F` into the canonical right Kan
extension of HTT Proposition A.3.3.7, the following are equivalent:
1. `η` exhibits `G` as a homotopy right Kan extension of `F` in the injective model structure;
2. For every cofibrant `a ∈ A`, the induced map `η_a : G_a ⟶ f_* F_a` exhibits `G_a` as a
   homotopy right Kan extension of `F_a` in `V^D`;
3. For every fibrant-cofibrant `a ∈ A`, the induced map `η_a : G_a ⟶ f_* F_a` exhibits `G_a`
   as a homotopy right Kan extension of `F_a` in `V^D`.

The fibrancy hypotheses `hF` and `hG` are taken in the canonical projective model structure
of HTT Proposition A.3.3.2 (equivalent to objectwise fibrancy by
`canonicalProjectiveDiagramModel_isFibrant_iff`). -/
theorem isHomotopyRightKan_tfae_canonical
    (hV : IsExcellentModelCategory V)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : G ⟶ (letI := isMonoidalModelCategory_of_isExcellent hV
      canonicalExtensionRight hA_comb hA_enr f).obj F)
    (hF : letI := isMonoidalModelCategory_of_isExcellent hV
      letI := canonicalProjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
      IsFibrant F)
    (hG : letI := isMonoidalModelCategory_of_isExcellent hV
      letI := canonicalProjectiveDiagramModel (C := D) hV.allCofibrant hA_comb hA_enr
      IsFibrant G) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjA := canonicalExtensionRightAdjunction hA_comb hA_enr f
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    List.TFAE [
      IsHomotopyRightKan adjA ((adjA.homEquiv G F).symm η),
      ∀ (a : A) [IsCofibrant a],
        IsHomotopyRightKan adjV ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η)),
      ∀ (a : A) [IsCofibrant a] [IsFibrant a],
        IsHomotopyRightKan adjV ((adjV.homEquiv _ _).symm (representedHomKanMap a adjA adjV η))] := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  exact isHomotopyRightKan_tfae_canonical_general hV_comb hV.allCofibrant hA_comb hA_enr f η
    ((canonicalProjectiveDiagramModel_isFibrant_iff hV.allCofibrant hA_comb hA_enr F).1 hF)
    ((canonicalProjectiveDiagramModel_isFibrant_iff hV.allCofibrant hA_comb hA_enr G).1 hG)

/-- Direct fibrant-replacement formulation of **HTT Proposition A.3.3.12** (printed pp. 876–877),
expanding `IsHomotopyRightKan` into the exact composite `η ≫ f_* i` with an injectively fibrant
replacement `i : F ⟶ F'` from HTT §A.3.3. -/
theorem isHomotopyRightKan_tfae_canonical_exists_replacement
    (hV : IsExcellentModelCategory V)
    (hA_comb : IsCombinatorialModelCategory.{w} A)
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A)
    (f : EnrichedFunctor V C D)
    {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
    (η : G ⟶ (letI := isMonoidalModelCategory_of_isExcellent hV
      canonicalExtensionRight hA_comb hA_enr f).obj F)
    (hF : ∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x))
    (hG : ∀ x : D, IsFibrant (G.toEnrichedFunctor.obj x)) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    letI := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
      isEnrichedModelCategory_self
    let adjA := canonicalExtensionRightAdjunction hA_comb hA_enr f
    let adjV := canonicalExtensionRightAdjunction hV_comb isEnrichedModelCategory_self f
    let fA := canonicalExtensionRight hA_comb hA_enr f
    let fV := canonicalExtensionRight hV_comb isEnrichedModelCategory_self f
    List.TFAE [
      ∃ (F' : EnrichedFunctorCategory V C A) (_ : IsFibrant F') (i : F ⟶ F'),
        WeakEquivalence i ∧ WeakEquivalence (η ≫ fA.map i),
      ∀ (a : A) [IsCofibrant a],
        ∃ (F' : EnrichedFunctorCategory V C V) (_ : IsFibrant F')
          (i : (representedHom a).obj F ⟶ F'),
          WeakEquivalence i ∧ WeakEquivalence (representedHomKanMap a adjA adjV η ≫ fV.map i),
      ∀ (a : A) [IsCofibrant a] [IsFibrant a],
        ∃ (F' : EnrichedFunctorCategory V C V) (_ : IsFibrant F')
          (i : (representedHom a).obj F ⟶ F'),
          WeakEquivalence i ∧ WeakEquivalence (representedHomKanMap a adjA adjV η ≫ fV.map i)] := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let hV_comb := isCombinatorialModelCategory_of_isExcellent hV
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hA_comb hA_enr
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  let := canonicalInjectiveDiagramModel (C := D) hV.allCofibrant hV_comb
    isEnrichedModelCategory_self
  have h := isHomotopyRightKan_tfae_canonical_general hV_comb hV.allCofibrant hA_comb hA_enr f η
    hF hG
  simpa only [isHomotopyRightKan_symm_iff] using h

end PropositionA3312

end

end HigherToposTheory.EnrichedFunctorCategory
