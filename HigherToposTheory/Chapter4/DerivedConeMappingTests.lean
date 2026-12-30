module

public import HigherToposTheory.Chapter4.ModelCategoryDerivedCones
public import HigherToposTheory.Chapter1.SimplicialTensorMate
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# The original mapping tests for ordinary derived cones

The homotopy-limit tests in HTT Remark A.3.3.13 use the actual enriched maps
induced by the legs of the supplied cone. Right Quillen functors carry an
injectively fibrant ordinary diagram and its corresponding comparison into the
limit to an injectively fibrant diagram and a comparison into its limit.
-/

public section

open CategoryTheory CategoryTheory.Functor EnrichedOrdinaryCategory Limits
open HomotopicalAlgebra MorphismProperty Opposite SSet

namespace HigherToposTheory

noncomputable section

universe u v w v' w' s

section RightQuillen

variable {J : Type u} [SmallCategory J] {A : Type v} [Category.{w} A] [ModelCategory A]
  {B : Type v'} [Category.{w'} B] [ModelCategory B]
  {L : B ⥤ A} {R : A ⥤ B} {adj : L ⊣ R}

private theorem injectiveFibrations_whiskerRight (h : IsQuillenAdjunction adj)
    {F G : J ⥤ A} {p : F ⟶ G} (hp : injectiveFibrations J A p) :
    injectiveFibrations J B (Functor.whiskerRight p R) := by
  intro X Y i hi
  apply ((adj.whiskerRight J).hasLiftingProperty_iff i p).1
  apply hp
  have hcomp (j : J) : trivialCofibrations B (i.app j) := ⟨hi.1 j, hi.2 j⟩
  exact ⟨fun j ↦ (h.map_trivialCofibration (i.app j) (hcomp j)).1,
    fun j ↦ (h.map_trivialCofibration (i.app j) (hcomp j)).2⟩

/-- A right Quillen functor preserves injective fibrancy of the actual
postcomposed diagram. -/
theorem IsQuillenAdjunction.isInjectivelyFibrant_comp (h : IsQuillenAdjunction adj)
    {F : J ⥤ A} (hF : IsInjectivelyFibrant F) : IsInjectivelyFibrant (F ⋙ R) := by
  let := adj.isRightAdjoint
  let t := (Functor.isTerminalConst J (terminalIsTerminal.isTerminalObj R))
  let p := Functor.whiskerRight ((Functor.isTerminalConst J terminalIsTerminal).from F) R
  have hp := injectiveFibrations_whiskerRight h hF
  let e := Functor.constComp J (⊤_ A) R ≪≫ t.uniqueUpToIso (Functor.isTerminalConst J terminalIsTerminal)
  have he : p ≫ e.hom = (Functor.isTerminalConst J terminalIsTerminal).from (F ⋙ R) :=
    (Functor.isTerminalConst J terminalIsTerminal).hom_ext _ _
  rw [IsInjectivelyFibrant, ← he]
  intro X Y i hi
  let : HasLiftingProperty i p := hp i hi
  infer_instance

variable [HasLimitsOfShape J A] [HasLimitsOfShape J B]

/-- The comparison for an injectively fibrant diagram is preserved by a
right Quillen functor. The induced cone retains the image of every original leg. -/
theorem IsQuillenAdjunction.isHomotopyLimit_mapCone_of_limitComparison (h : IsQuillenAdjunction adj)
    {F : J ⥤ A} (c : Cone F) (hF : IsInjectivelyFibrant F)
    [IsFibrant c.pt] [IsFibrant (limit F)] [WeakEquivalence (limit.lift F c)] :
    IsHomotopyLimit (R.mapCone c) := by
  let := adj.isRightAdjoint
  let e : InjectiveFibrantReplacement (F ⋙ R) :=
    { diagram := F ⋙ R
      hom := 𝟙 _
      weakEquivalence := (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance)
      fibrant := h.isInjectivelyFibrant_comp hF }
  have he : e.comparison (R.mapCone c) = R.map (limit.lift F c) ≫
      (preservesLimitIso R F).hom := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, preservesLimitIso_hom_π, ← R.map_comp, limit.lift_π]
    simp [e, InjectiveFibrantReplacement.comparison, Cone.postcompose]
  let : WeakEquivalence (R.map (limit.lift F c)) := h.map_fibrant_weakEquivalence _
  exact ⟨e, he.symm ▸ inferInstance⟩

end RightQuillen

section OppositeProjective

variable {J : Type u} [SmallCategory J] {A : Type v} [Category.{w} A] [ModelCategory A]
  [ModelCategory (J ⥤ A)]

/-- Passing to the opposite sends an actual projectively cofibrant diagram
to an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_op_of_projectiveCofibrant
    (hF : fibrations (J ⥤ A) = projectiveFibrations J A)
    (hW : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (F : J ⥤ A) [IsCofibrant F] : IsInjectivelyFibrant F.op := by
  let p := (Functor.isInitialConst J initialIsInitial).to F
  let i := NatTrans.op p
  let e := Functor.const.opObjOp (J := J) (⊥_ A)
  have hterm : IsTerminal (Functor.const Jᵒᵖ |>.obj (op (⊥_ A))) :=
    Functor.isTerminalConst Jᵒᵖ initialIsInitial.op
  let e' := e.symm ≪≫ hterm.uniqueUpToIso (Functor.isTerminalConst Jᵒᵖ terminalIsTerminal)
  have he : i ≫ e'.hom = (Functor.isTerminalConst Jᵒᵖ terminalIsTerminal).from F.op :=
    (Functor.isTerminalConst Jᵒᵖ terminalIsTerminal).hom_ext _ _
  rw [IsInjectivelyFibrant, ← he]
  intro X Y f hf
  have hp : Cofibration p := (isCofibrant_iff_of_isInitial p (Functor.isInitialConst J initialIsInitial)).1
    inferInstance
  have hf' : trivialFibrations (J ⥤ A) (NatTrans.unop f) := by
    rw [trivialFibrations, hF, hW]
    exact ⟨fun j ↦ hf.1 (op j), fun j ↦ hf.2 (op j)⟩
  have hl : HasLiftingProperty p (NatTrans.unop f) := hasLiftingProperty_of_wfs _ _
    ((cofibration_iff _).1 hp) hf'
  have hOpp : HasLiftingProperty f i := by
    constructor
    intro a b sq
    have sq' : CommSq (NatTrans.unop b) p (NatTrans.unop f) (NatTrans.unop a) := by
      constructor
      have hh := congrArg NatTrans.unop sq.w
      have hi : NatTrans.unop i = p := by ext j; rfl
      rw [NatTrans.unop_comp, NatTrans.unop_comp, hi] at hh
      exact hh.symm
    let := hl.sq_hasLift sq'
    refine ⟨⟨{ l := NatTrans.op sq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · exact congrArg NatTrans.op sq'.fac_right
    · exact congrArg NatTrans.op sq'.fac_left
  let := hOpp
  infer_instance

end OppositeProjective

section ContravariantHom

variable {A : Type v} [Category.{w} A] [EnrichedOrdinaryCategory SSet.{s} A]

open scoped Simplicial

local instance coneKanModel : ModelCategory SSet.{s} := kanQuillenModelCategory

variable (T : SimplicialTensorCotensor (C := A)) (W : A)

private def oppositeCotensorHomEquiv (K : SSet.{s}) (X : Aᵒᵖ) :
    (op ((T.cotensor.obj (op K)).obj W) ⟶ X) ≃
      (K ⟶ ((eHomFunctor SSet.{s} A).flip.obj W).obj X) :=
  Quiver.Hom.opEquiv.symm.trans (((T.tensorCotensor.adj K).homEquiv X.unop W).symm.trans
    ((T.tensorHom.adj X.unop).homEquiv K W))

private theorem oppositeCotensorHomEquiv_naturality (K : SSet.{s}) (X X' : Aᵒᵖ)
    (g : X ⟶ X') (a : op ((T.cotensor.obj (op K)).obj W) ⟶ X) :
    oppositeCotensorHomEquiv T W K X' (a ≫ g) =
      oppositeCotensorHomEquiv T W K X a ≫ ((eHomFunctor SSet.{s} A).flip.obj W).map g := by
  change (T.tensorHom.adj X'.unop).homEquiv K W
      (((T.tensorCotensor.adj K).homEquiv X'.unop W).symm (g.unop ≫ a.unop)) = _
  rw [Adjunction.homEquiv_naturality_left_symm]
  exact T.tensorHom.homEquiv_naturality_one g.unop _

/-- Regard the actual cotensor of a fixed object as a covariant functor into
the opposite of the ambient category. -/
def SimplicialTensorCotensor.oppositeCotensor : SSet.{s} ⥤ Aᵒᵖ :=
  Adjunction.leftAdjointOfEquiv (G := (eHomFunctor SSet.{s} A).flip.obj W)
    (F_obj := fun K ↦ op ((T.cotensor.obj (op K)).obj W))
    (oppositeCotensorHomEquiv T W) (oppositeCotensorHomEquiv_naturality T W)

/-- The contravariant enriched Hom out of the given opposite category is right
adjoint to the actual cotensor regarded as a functor into that category. -/
def SimplicialTensorCotensor.oppositeCotensorAdjunction :
    T.oppositeCotensor W ⊣ (eHomFunctor SSet.{s} A).flip.obj W :=
  Adjunction.adjunctionOfEquivLeft (G := (eHomFunctor SSet.{s} A).flip.obj W)
    (F_obj := fun K ↦ op ((T.cotensor.obj (op K)).obj W))
    (oppositeCotensorHomEquiv T W) (oppositeCotensorHomEquiv_naturality T W)

variable [ModelCategory A]

private theorem hasLiftingProperty_contravariantHom [IsFibrant W]
    (h : T.IsModelCompatible) {X Y : A} (i : X ⟶ Y)
    {K L : SSet.{s}} (j : K ⟶ L) (hi : Cofibration i) (hj : Mono j)
    (hw : WeakEquivalence i ∨ anodyneExtensions j) :
    HasLiftingProperty j (((eHomFunctor SSet.{s} A).flip.obj W).map i.op) := by
  let := (T.tensorHom.adj X).isRightAdjoint
  let := (T.tensorHom.adj Y).isRightAdjoint
  let P := PushoutObjObj.ofHasPushout T.tensor i j
  let Q := PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{s} A) i (terminal.from W) terminalIsTerminal
  change HasLiftingProperty j Q.π
  apply (T.tensorHom.hasLiftingProperty_iff P Q).1
  exact hasLiftingProperty_of_wfs _ _ (h.2 i j hi hj hw) (mem_fibrations _)

/-- The actual contravariant enriched Hom into a fibrant object is right Quillen.
The comparison on a morphism is precomposition with that morphism. -/
theorem SimplicialTensorCotensor.isQuillenAdjunction_oppositeCotensor [IsFibrant W]
    (h : T.IsModelCompatible) : IsQuillenAdjunction (T.oppositeCotensorAdjunction W) where
  map_cofibration := by
    intro K L j hj
    rw [← trivialFibrations_llp]
    intro X Y p hp
    apply ((T.oppositeCotensorAdjunction W).hasLiftingProperty_iff j p).2
    rw [trivialFibrations_op] at hp
    have hp' : trivialCofibrations A p.unop := hp
    have hj' := (SSet.modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff _).2 hj)
    exact hasLiftingProperty_contravariantHom T W h p.unop j
      ((cofibration_iff _).2 hp'.1) hj' (Or.inl ((weakEquivalence_iff _).2 hp'.2))
  map_trivialCofibration := by
    intro K L j hj
    rw [← fibrations_llp]
    intro X Y p hp
    apply ((T.oppositeCotensorAdjunction W).hasLiftingProperty_iff j p).2
    rw [fibrations_op] at hp
    have hp' : cofibrations A p.unop := hp
    have hj' := (SSet.modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff _).2 hj.1)
    exact hasLiftingProperty_contravariantHom T W h p.unop j
      ((cofibration_iff _).2 hp') hj'
      (Or.inr ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2 ⟨hj', hj.2⟩))

end ContravariantHom

section ModelConeTests

variable {J : Type u} [SmallCategory J] {A : Type v} [Category.{w} A]
  [ModelCategory A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory (J ⥤ A)]

attribute [local instance] coneKanModel

omit [EnrichedOrdinaryCategory SSet.{s} A] in
private theorem isFibrant_op (X : A) [IsCofibrant X] : IsFibrant (op X) :=
  (isFibrant_iff_of_isTerminal (initial.to X).op initialIsInitial.op).2
    ((fibration_iff _).2 ((cofibration_iff (initial.to X)).1 inferInstance))

/-- The ordinary projective model-colimit test implies every original
contravariant enriched Hom test of HTT Remark A.3.3.13. The resulting
simplicial-set cone has apex `Hom(c.pt,W)` and legs induced by the given `c`. -/
theorem isHomotopyLimit_contravariantHom_of_projectiveColimit [HasColimitsOfShape J A]
    [HasLimitsOfShape Jᵒᵖ SSet.{s}]
    (hA : IsSimplicialModelCategory.{s} A)
    (hF : fibrations (J ⥤ A) = projectiveFibrations J A)
    (hW : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    {F : J ⥤ A} [IsCofibrant F] (c : Cocone F) [IsCofibrant c.pt]
    [WeakEquivalence (colimit.desc F c)] (W : A) [IsFibrant W] :
    IsHomotopyLimit (((eHomFunctor SSet.{s} A).flip.obj W).mapCone c.op) := by
  obtain ⟨T, hT⟩ := hA
  let : HasLimitsOfShape Jᵒᵖ Aᵒᵖ := hasLimitsOfShape_opposite_opposite_iff.2 inferInstance
  let : IsCofibrant (colimit F) :=
    (isQuillenAdjunction_colimConst_projective hF hW).isCofibrant_obj F
  let : IsFibrant (op (colimit F)) := isFibrant_op _
  let : IsFibrant (limit F.op) := isFibrant_of_fibration (limitOpIsoOpColimit F).hom
  let : IsFibrant c.op.pt := isFibrant_op _
  have he : limit.lift F.op c.op = (colimit.desc F c).op ≫ (limitOpIsoOpColimit F).inv := by
    apply limit.hom_ext
    intro j
    rw [limit.lift_π, Category.assoc, limitOpIsoOpColimit_inv_comp_π, ← op_comp, colimit.ι_desc]
    rfl
  let : WeakEquivalence (colimit.desc F c).op :=
    (weakEquivalence_iff _).2 ((weakEquivalence_iff (colimit.desc F c)).1 inferInstance)
  have : WeakEquivalence (limit.lift F.op c.op) := he.symm ▸ inferInstance
  exact (T.isQuillenAdjunction_oppositeCotensor W hT).isHomotopyLimit_mapCone_of_limitComparison c.op
    (isInjectivelyFibrant_op_of_projectiveCofibrant hF hW F)

omit [EnrichedOrdinaryCategory SSet.{s} A] in
/-- For a fibrant diagram in the injective model, the comparison of a supplied
homotopy limit cone into the ordinary limit is a weak equivalence. -/
theorem weakEquivalence_limitLift_of_injectiveHomotopyLimit [HasLimitsOfShape J A]
    (hC : cofibrations (J ⥤ A) = injectiveCofibrations J A)
    (hW : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hF : fibrations (J ⥤ A) = injectiveFibrations J A)
    {F : J ⥤ A} [IsFibrant F] (c : Cone F) (hc : IsHomotopyLimit c) :
    WeakEquivalence (limit.lift F c) := by
  obtain ⟨R, hR⟩ := hc
  let : IsFibrant R.diagram := by
    rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst J terminalIsTerminal),
      fibration_iff, hF]
    exact R.fibrant
  let : WeakEquivalence R.hom := (weakEquivalence_iff _).2 (hW ▸ R.weakEquivalence)
  let : WeakEquivalence (limMap R.hom) :=
    (isQuillenAdjunction_constLim_injective hC hW).map_fibrant_weakEquivalence R.hom
  have hcomp : limit.lift F c ≫ limMap R.hom = R.comparison c := by
    apply limit.hom_ext
    intro j
    simp [InjectiveFibrantReplacement.comparison, Cone.postcompose]
  let := hR
  exact weakEquivalence_of_postcomp_of_fac hcomp

/-- The ordinary injective model-limit test implies each original covariant
Hom test of HTT Remark A.3.3.13, and retains the actual legs of the cone. -/
theorem isHomotopyLimit_covariantHom_of_injectiveHomotopyLimit [HasLimitsOfShape J A]
    [HasLimitsOfShape J SSet.{s}]
    (hA : IsSimplicialModelCategory.{s} A)
    (hC : cofibrations (J ⥤ A) = injectiveCofibrations J A)
    (hW : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hF : fibrations (J ⥤ A) = injectiveFibrations J A)
    {F : J ⥤ A} [IsFibrant F] (c : Cone F) [IsFibrant c.pt]
    (hc : IsHomotopyLimit c) (W : A) [IsCofibrant W] :
    IsHomotopyLimit ((enrichedHomFunctor SSet.{s} A W).mapCone c) := by
  obtain ⟨T, hT⟩ := hA
  let : IsFibrant (limit F) := (isQuillenAdjunction_constLim_injective hC hW).isFibrant_obj F
  let : WeakEquivalence (limit.lift F c) := weakEquivalence_limitLift_of_injectiveHomotopyLimit hC hW hF c hc
  have hFI : IsInjectivelyFibrant F := by
    rw [IsInjectivelyFibrant, ← hF, ← fibration_iff]
    exact (isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst J terminalIsTerminal)).1 inferInstance
  exact ((T.enrichedModelTensors hT).tensorHomQuillen W).isHomotopyLimit_mapCone_of_limitComparison c hFI

end ModelConeTests

end

end HigherToposTheory
