module

public import HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter5.Presheaves
import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The pointwise left adjoint to presheaf restriction

Construct the left extension along the lift of the original opposite map.
Every comma shape of the chosen interval replacement is small in the
universe of space values. The resulting adjunction has literal
precomposition as its right adjoint.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed MorphismProperty
open LeanFormalizations.Quasicategories (IsKappaSmall sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}}

/-- The literal opposite map, lifted into the universe of the space classifier. -/
abbrev oppositeLift (f : A ⟶ B) := SSet.uliftFunctor.{u + 1, u}.map (SSet.opFunctor.map f)

/-- Restrict a presheaf by precomposition with the original lifted opposite map. -/
def restrict (f : A ⟶ B) : presheaves B ⟶ presheaves A :=
  (pre (oppositeLift f)).app spaces.{u}

/-- Restriction precomposes the uncurried family along the lifted original opposite map. -/
theorem restrict_uncurry (f : A ⟶ B) {T : SSet.{u + 1}} (a : T ⟶ presheaves B) :
    uncurry (a ≫ restrict f) = oppositeLift f ▷ T ≫ uncurry a := by
  let a' : T ⟶ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj B.op)).obj spaces.{u} := a
  exact MonoidalClosed.uncurry_pre_app (C := SSet.{u + 1}) (f := a') (g := oppositeLift f)

private theorem small_iff_kappaSmall (X : SSet.{u + 1}) :
    FunctorToTypes.Small.{u} X ↔ IsKappaSmall X Cardinal.univ.{u, u + 1} := by
  have small_iff (T : Type (u + 1)) : Small.{u} T ↔ HasCardinalLT T Cardinal.univ.{u, u + 1} := by
    simpa only [HasCardinalLT, Cardinal.lift_id] using
      (Cardinal.small_iff_lift_mk_lt_univ.{u + 1, u} (α := T))
  unfold IsKappaSmall
  rw [← small_iff]
  constructor
  · intro h
    let (n : ℕ) : Small.{u} (X _⦋n⦌) := h _
    apply small_of_injective (f := fun x : X.N ↦ (⟨x.dim, x.simplex⟩ : Σ n, X _⦋n⦌))
    intro x y hxy
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    have hn := congrArg Sigma.fst hxy
    change n = m at hn
    subst m
    have hv : x.val = y.val := heq_iff_eq.1 (Sigma.mk.inj hxy).2
    exact congrArg (fun z : X.nonDegenerate n ↦ SSet.N.mk z.val z.property) (Subtype.ext hv)
  · intro h d
    let := h
    obtain ⟨n, rfl⟩ : ∃ n, op ⦋n⦌ = d := ⟨d.unop.len, rfl⟩
    let (x : X.N) : Small.{u} (⦋n⦌ ⟶ ⦋x.dim⦌) := inferInstance
    apply small_of_surjective
      (f := fun x : Σ x : X.N, (⦋n⦌ ⟶ ⦋x.dim⦌) ↦ X.map x.2.op x.1.simplex)
    intro x
    obtain ⟨m, f, _, y, rfl⟩ := X.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.val y.property, f⟩, rfl⟩

private theorem small_cylinder {V W : SSet.{u + 1}} (f : V ⟶ W)
    [hV : FunctorToTypes.Small.{u} V] [hW : FunctorToTypes.Small.{u} W] :
    FunctorToTypes.Small.{u} (LeftExtensionCylinder f) := by
  intro d
  let := hV d
  let := hW d
  let : Small.{u} ((Δ[1] : SSet.{u + 1}).obj d) :=
    small_of_injective (SSet.stdSimplex.objEquiv (n := ⦋1⦌)).injective
  let : Small.{u} ((V ⊗ (Δ[1] : SSet.{u + 1})).obj d) := by
    change Small.{u} (V.obj d × (Δ[1] : SSet.{u + 1}).obj d)
    infer_instance
  let sq := ((evaluation _ _).obj d).map_isPushout (LeftExtensionCylinder.isPushout f)
  apply small_of_surjective (f := Sum.elim ((LeftExtensionCylinder.prismIn f).app d)
    ((LeftExtensionCylinder.targetIn f).app d))
  intro x
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout sq x
  · exact ⟨Sum.inl y, rfl⟩
  · exact ⟨Sum.inr y, rfl⟩

private theorem small_replacement (X : SSet.{u + 1}) [FunctorToTypes.Small.{u} X] :
    FunctorToTypes.Small.{u} (smallQuasicategoryReplacement X) := by
  let h : Cardinal.IsInaccessible Cardinal.univ.{u, u + 1} := Cardinal.IsInaccessible.univ
  exact (small_iff_kappaSmall _).2
    (isKappaSmall_smallQuasicategoryReplacement h.isRegular h.aleph0_lt
      ((small_iff_kappaSmall X).1 inferInstance))

private theorem small_comma {Q : SSet.{u + 1}} [hQ : FunctorToTypes.Small.{u} Q]
    (P : ObjectProperty Q.HomotopyCategory) (x : Q _⦋0⦌) :
    FunctorToTypes.Small.{u} (PointwiseKanExtension.commaLink P x) := by
  intro d
  let s := SSet.yonedaEquiv.symm x
  let e := simplicialOvercategorySimplexEquiv s d.unop
  let j := simplicialJoinStdIso.{u + 1} d.unop.len 0
  let := hQ (op ⦋d.unop.len + 0 + 1⦌)
  let : Small.{u} ((simplicialOvercategory s).obj d) := by
    change Small.{u} ((simplicialOvercategory s).obj (op d.unop))
    apply small_of_injective (f := fun z ↦ SSet.yonedaEquiv (j.inv ≫ (e z).val))
    intro z w h
    exact e.injective (Subtype.ext ((cancel_epi j.inv).1 (SSet.yonedaEquiv.injective h)))
  let i := pullback.fst (simplicialOvercategoryProjection s) (fullSubcategory Q P).ι
  exact small_of_injective ((mono_iff_injective (i.app d)).1 inferInstance)

set_option maxHeartbeats 1000000 in
open PointwiseKanExtension in
private theorem hasPointwiseExtensions_spaces (Q : SSet.{u + 1}) [Q.Quasicategory]
    [FunctorToTypes.Small.{u} Q] (P : ObjectProperty Q.HomotopyCategory) :
    HasPointwiseExtensions P (terminal.from spaces.{u}) (terminal.from Q) := by
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from spaces.{u}).1 inferInstance
  intro F hF
  apply (exists_pointwiseRelativeLeftKanExtension_iff P F _ _ hp hF).2
  intro x
  let := small_comma P x
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_spaces
    (linkProjection (fullSubcategory Q P).ι (SSet.yonedaEquiv.symm x) ≫ F)
  refine ⟨q, hq, Subsingleton.elim _ _, ?_⟩
  exact (PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp
    (terminal.from spaces.{u}) (q : simplicialJoin (commaLink P x) Δ[0] ⟶ _)).2
    ((isRelativeColimitDiagram_iff_shared (terminal.from spaces.{u}) q).1 ((isRelativeColimitDiagram_terminal_iff q).2 hc))

open PointwiseKanExtension
open LeftKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso terminalSectionSpaceIso_restriction)

private theorem small_ulift (X : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj X) :=
  fun d ↦ Small.mk' (Equiv.ulift : ULift.{u + 1} (X.obj d) ≃ X.obj d)

/-- A coherent family of pointwise extensions on a replacement of the original cylinder. -/
structure PointwiseFamily (f : A ⟶ B) where
  shape : SSet.{u + 1}
  quasicategory : shape.Quasicategory
  time : shape ⟶ Δ[1]
  fromCylinder : LeftExtensionCylinder (oppositeLift f) ⟶ shape
  innerAnodyne : innerAnodyneExtensions fromCylinder
  over : fromCylinder ≫ time = LeftExtensionCylinder.projection (oppositeLift f)
  diagram : presheaves A ⟶ zeroFiberLeftKanDiagrams time spaces.{u}
  restrict_source : diagram ≫ diagramRestriction time spaces.{u} fromCylinder = 𝟙 _

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_pointwiseFamily_spaces (f : A ⟶ B) : Nonempty (PointwiseFamily f) := by
  let δ := oppositeLift f
  let M := LeftExtensionCylinder δ
  let Q := smallQuasicategoryReplacement M
  let k := smallQuasicategoryReplacementUnit M
  have hk := innerAnodyneExtensions_smallQuasicategoryReplacementUnit M
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection δ) k
      (terminal.from (Δ[1] : SSet.{u + 1})) (terminal.from Q) := ⟨Subsingleton.elim _ _⟩
  let : sq.HasLift := (hk _ (mem_innerFibrations _)).sq_hasLift sq
  let p := sq.lift
  have hp : k ≫ p = LeftExtensionCylinder.projection δ := sq.fac_left
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj A.op) := small_ulift _
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj B.op) := small_ulift _
  let : FunctorToTypes.Small.{u} M := small_cylinder δ
  let : FunctorToTypes.Small.{u} Q := small_replacement M
  let P := zeroVertices p
  let j := (fullSubcategory Q P).ι
  let D := spaces.{u}
  let π := terminal.from D
  let G := terminal.from Q
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hπ := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  obtain ⟨s, hs, hImage⟩ := exists_pointwiseKanExtensionSection P π G hπ
    (hasPointwiseExtensions_spaces Q P)
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let e := terminalSectionSpaceIso (D := D) G
  let q := e₀.hom ≫ (pre (sourceComparison k hp)).app D
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hp hk))
  have hrlp : (monomorphisms SSet.{u + 1}).rlp q := by
    change SSet.modelCategoryQuillen.I.rlp q at hq
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨a, _, ha, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let v := a ≫ s ≫ e.hom
  let X := fullSubcategory _ (zeroFiberLeftKanObjects p D)
  let l : presheaves A ⟶ (X : SSet.{u + 1}) :=
    Subcomplex.lift v (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      let y := a.app (op ⦋0⦌) x
      let z := s.app (op ⦋0⦌) y
      have hz : pointwiseExtensionObjects P π G (SSet.HomotopyCategory.mk z) := by
        rw [← hImage]
        exact ⟨SSet.HomotopyCategory.mk y, ⟨Iso.refl _⟩⟩
      have hz' := (mem_pointwiseExtensions_vertex P π G z).1
        ((mem_fullSubcategory_obj_zero _ _).2 hz)
      have he : SSet.functionSpaceVertexEquiv Q D (strictSectionVertexEquiv π G z).val =
          v.app (op ⦋0⦌) x :=
        strictSectionVertex_projection π G z
      change IsLeftKanFromZeroFiber p ((SSet.functionSpaceVertexEquiv Q D).symm
        (v.app (op ⦋0⦌) x))
      rw [← he, Equiv.symm_apply_apply, isLeftKanFromZeroFiber_iff_pointwise]
      exact hz')
  refine ⟨⟨Q, inferInstance, p, k, hk, hp, l, ?_⟩⟩
  change l ≫ (X.ι ≫ (pre k).app D) ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = 𝟙 _
  rw [← Category.assoc l, ← Category.assoc l, Subcomplex.lift_ι, Category.assoc v,
    ← NatTrans.comp_app, ← pre_map, ← sourceComparison_ι k hp, pre_map, NatTrans.comp_app]
  have hr := terminalSectionSpaceIso_restriction (D := D) j G
  change v ≫ ((pre j).app D ≫ (pre (sourceComparison k hp)).app D) = 𝟙 _
  simp only [v, Category.assoc]
  rw [← Category.assoc e.hom, ← hr, Category.assoc, ← Category.assoc s,
    hs, Category.id_comp]
  exact ha

def PointwiseFamily.extension {f : A ⟶ B} (P : PointwiseFamily f) :
    presheaves A ⟶ presheaves B :=
  (P.diagram ≫ cylinderFamily P.time spaces.{u} P.fromCylinder) ≫
    (pre (LeftExtensionCylinder.targetIn (oppositeLift f))).app spaces.{u}

theorem PointwiseFamily.isLeftAdjoint {f : A ⟶ B} (P : PointwiseFamily f) :
    IsQuasicategoryLeftAdjoint P.extension (restrict f) := by
  let := P.quasicategory
  exact leftKanExtension_isLeftAdjoint P.innerAnodyne P.over P.diagram P.restrict_source

open CartesianMonoidalCategory (fst snd lift) in
/-- Reorder the indexing, family and interval variables for restriction to the
original prism of a pointwise extension. -/
def extensionPrismShuffle (K T : SSet.{u + 1}) :
    K ⊗ (T ⊗ (Δ[1] : SSet.{u + 1})) ⟶ (K ⊗ (Δ[1] : SSet.{u + 1})) ⊗ T :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)

open CartesianMonoidalCategory in
@[reassoc]
theorem extensionPrismShuffle_ι₀ (K T : SSet.{u + 1}) :
    (K ◁ (SSet.ι₀ : T ⟶ T ⊗ Δ[1])) ≫ extensionPrismShuffle K T =
      (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ▷ T := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, extensionPrismShuffle, lift_fst, whiskerRight_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.ι₀, SSet.comp_const]
  · simp [extensionPrismShuffle, SSet.ι₀]

open CartesianMonoidalCategory in
@[reassoc]
theorem extensionPrismShuffle_ι₁ (K T : SSet.{u + 1}) :
    (K ◁ (SSet.ι₁ : T ⟶ T ⊗ Δ[1])) ≫ extensionPrismShuffle K T =
      (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ▷ T := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, extensionPrismShuffle, lift_fst, whiskerRight_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.ι₁, SSet.comp_const]
  · simp [extensionPrismShuffle, SSet.ι₁]

/-- The transition of the prescribed coherent family, obtained by currying its
restriction to the original prism of the lifted opposite map. -/
def PointwiseFamily.prismTransition {f : A ⟶ B} (P : PointwiseFamily f) :
    AdjunctionUnitTransformation P.extension (restrict f) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let v := P.diagram ≫ cylinderFamily P.time spaces.{u} P.fromCylinder
  let F := extensionPrismShuffle K (presheaves A) ≫
    LeftExtensionCylinder.prismIn (oppositeLift f) ▷ (presheaves A) ≫ uncurry v
  refine { h := curry F, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · change SSet.ι₀ ≫ curry F = _
    rw [← curry_natural_left]
    dsimp only [F]
    rw [extensionPrismShuffle_ι₀_assoc, ← comp_whiskerRight_assoc,
      ← uncurry_pre_app, curry_uncurry]
    exact P.restrict_source
  · change SSet.ι₁ ≫ curry F = _
    rw [← curry_natural_left]
    dsimp only [F]
    rw [extensionPrismShuffle_ι₁_assoc, ← comp_whiskerRight_assoc,
      LeftExtensionCylinder.timeOne_prismIn, ← uncurry_pre_app, curry_uncurry,
      pre_map, NatTrans.comp_app, ← Category.assoc]
    rfl
  · exact ((Subcomplex.isInitialBot (X := presheaves A)).isInitialObj
      (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _

open CartesianMonoidalCategory in
@[reassoc]
theorem extensionPrismShuffle_naturality (K : SSet.{u + 1})
    {T U : SSet.{u + 1}} (a : T ⟶ U) :
    (K ◁ (a ▷ (Δ[1] : SSet.{u + 1}))) ≫ extensionPrismShuffle K U =
      extensionPrismShuffle K T ≫ ((K ⊗ (Δ[1] : SSet.{u + 1})) ◁ a) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [extensionPrismShuffle, Category.assoc, lift_fst, whiskerLeft_fst]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [extensionPrismShuffle, Category.assoc]

/-- Every parameter restriction computes the transition from the same original
coherent cylinder, by its literal prism inclusion. -/
theorem PointwiseFamily.prismTransition_uncurry {f : A ⟶ B} (P : PointwiseFamily f)
    {T : SSet.{u + 1}} (a : T ⟶ presheaves A) :
    uncurry ((a ▷ (Δ[1] : SSet.{u + 1})) ≫ P.prismTransition.h) =
      extensionPrismShuffle _ T ≫ LeftExtensionCylinder.prismIn (oppositeLift f) ▷ T ≫
        uncurry (a ≫ P.diagram ≫ cylinderFamily P.time spaces.{u} P.fromCylinder) := by
  change uncurry ((a ▷ (Δ[1] : SSet.{u + 1})) ≫ curry
    (extensionPrismShuffle ((SSet.uliftFunctor.{u + 1, u}).obj A.op) (presheaves A) ≫
      LeftExtensionCylinder.prismIn (oppositeLift f) ▷ (presheaves A) ≫
        uncurry (P.diagram ≫ cylinderFamily P.time spaces.{u} P.fromCylinder))) = _
  simp only [uncurry_natural_left, uncurry_curry, extensionPrismShuffle_naturality_assoc,
    whisker_exchange_assoc]

/-- The chosen pointwise left Kan extension along the lifted opposite map. -/
def pushforward (f : A ⟶ B) : presheaves A ⟶ presheaves B :=
  (Classical.choice (exists_pointwiseFamily_spaces f)).extension

/-- The chosen pushforward is left adjoint to literal restriction. -/
theorem pushforward_isLeftAdjoint (f : A ⟶ B) :
    IsQuasicategoryLeftAdjoint (pushforward f) (restrict f) :=
  (Classical.choice (exists_pointwiseFamily_spaces f)).isLeftAdjoint

/-- The chosen left extension preserves any colimit cone that exists. -/
theorem pushforward_preservesColimit (f : A ⟶ B) {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ presheaves A) (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ pushforward f) :=
  (pushforward_isLeftAdjoint f).isColimitDiagram_comp q hq

/-- A unit on the original two presheaf functors. -/
noncomputable def pushforwardUnit (f : A ⟶ B) :
    AdjunctionUnitTransformation (pushforward f) (restrict f) :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (pushforward_isLeftAdjoint f)).choose

theorem pushforwardUnit_isUnit (f : A ⟶ B) : (pushforwardUnit f).IsUnit :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (pushforward_isLeftAdjoint f)).choose_spec

/-- The counit represented as the unit of the opposite adjunction. -/
def pushforwardOppositeUnit (f : A ⟶ B) :
    AdjunctionUnitTransformation (SSet.opFunctor.map (restrict f))
      (SSet.opFunctor.map (pushforward f)) := by
  let : (presheaves A).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (presheaves B).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (pushforward_isLeftAdjoint f).op).choose

/-- The selected opposite transformation satisfies the unit criterion for the opposite adjunction. -/
theorem pushforwardOppositeUnit_isUnit (f : A ⟶ B) :
    let : (presheaves B).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    (pushforwardOppositeUnit f).IsUnit := by
  let : (presheaves A).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (presheaves B).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (pushforward_isLeftAdjoint f).op).choose_spec

/-- The counit obtained by reversing the cylinder of the selected opposite unit
and transporting it along the double-opposite isomorphism. -/
@[no_expose]
def pushforwardCounit (f : A ⟶ B) :
    SSet.Homotopy (restrict f ≫ pushforward f) (𝟙 (presheaves B)) := by
  let X := presheaves B
  let e := SSet.opFunctorCompOpFunctorIso.{u + 1}
  let H := homotopyUnderOpposite (pushforwardOppositeUnit f)
  let T := (e.inv.app X ▷ (Δ[1] : SSet.{u + 1})) ≫ H.h ≫ e.hom.app X
  refine LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder T ?_ ?_
  · change SSet.ι₀ ≫ T = _
    dsimp only [T]
    rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀_assoc H]
    change e.inv.app X ≫ SSet.opFunctor.map
      (SSet.opFunctor.map (restrict f) ≫ SSet.opFunctor.map (pushforward f)) ≫ e.hom.app X = _
    rw [← Functor.map_comp]
    change e.inv.app X ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map
      (restrict f ≫ pushforward f) ≫ e.hom.app X = _
    rw [e.hom.naturality, Functor.id_map, Iso.inv_hom_id_app_assoc]
  · change SSet.ι₁ ≫ T = _
    dsimp only [T]
    rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁_assoc H,
      CategoryTheory.Functor.map_id SSet.opFunctor X.op, Category.id_comp, Iso.inv_hom_id_app]
    rfl

/-- The counit cylinder uses the actual opposite unit cylinder, with the interval reversed. -/
theorem pushforwardCounit_h (f : A ⟶ B) :
    let X := presheaves B
    let I : SSet.{u + 1} := Δ[1]
    let e := SSet.opFunctorCompOpFunctorIso.{u + 1}
    (pushforwardCounit f).h =
      (e.inv.app X ▷ I) ≫
        ((β_ X.op.op I).hom ≫ (LeanFormalizations.Quasicategories.cylinderReverse X.op).hom ≫
          SSet.opFunctor.map ((β_ X.op I).inv ≫ (pushforwardOppositeUnit f).h)) ≫
        e.hom.app X :=
  (rfl)

theorem exists_pushforwardCounit (f : A ⟶ B) :
    Nonempty (SSet.Homotopy (restrict f ≫ pushforward f) (𝟙 (presheaves B))) :=
  ⟨pushforwardCounit f⟩

end

end HigherToposTheory.presheaves
