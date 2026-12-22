module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter5.CocartesianSectionPullback
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter3.MarkedMappingSpaces
public import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.SheafLimits
import LeanFormalizations.Quasicategories.CartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Topos fibrations, equivalences of ∞-topoi, and cofinal restriction of Cartesian sections

This module formalizes:

- [HTT Definition 6.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
  (`IsToposFibration`): a map `p : X ⟶ S` that is both a Cartesian and a coCartesian fibration,
  whose strict fibers are ∞-topoi, and whose associated coCartesian edge functors are left exact.
- [HTT Remark 6.3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=618)
  (`IsInfinityTopos.of_categoricalEquivalences_target`, `GeometricMorphism.ofCategoricalEquivalences`,
  `GeometricMorphism.ofTrivialKanFibrations`, `GeometricMorphism.ofIso`): invariance of ∞-topoi
  under categorical equivalence and geometric morphisms induced by equivalences.
- Full subcategories of Cartesian and coCartesian sections (`cartesianSections`,
  `cocartesianSections`) and Step 1 of
  [HTT Proposition 6.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=624):
  for any Cartesian fibration `p : X ⟶ S` and right-anodyne `i : S' ⟶ S`, restriction on
  Cartesian sections is a trivial Kan fibration
  (`trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne`). In particular, for a
  directed partially ordered set `A` and `α : A`, the upper-set inclusion
  `upperSetInclusion α : nerve {β : A // α ≤ β} ⟶ nerve A` is a cofinal monomorphism
  (`isCofinal_upperSetInclusion`), hence right anodyne, so restriction on Cartesian sections is a
  trivial Kan fibration (`trivialKanFibrations_cartesianSectionsRestriction_upperSet`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
    sectionSpaceRestriction rightAnodyneExtensions)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Topos fibrations (HTT Definition 6.3.1.6) -/

set_option linter.checkUnivs false in
/-- **HTT Definition 6.3.1.6.** A map `p : X ⟶ S` of simplicial sets is a topos fibration if:
1. `p` is both a Cartesian fibration and a coCartesian fibration;
2. every strict fiber `X ×_S {s}` is an ∞-topos;
3. for every edge `e : Δ[1] ⟶ S`, every associated coCartesian pushforward functor
   `X_{e(0)} ⟶ X_{e(1)}` is left exact. -/
structure IsToposFibration {X S : SSet.{max (u + 1) v}} (p : X ⟶ S) : Prop where
  /-- `p` is a Cartesian fibration. -/
  isCartesian : IsCartesianFibration p
  /-- `p` is a coCartesian fibration. -/
  isCocartesian : IsCocartesianFibration p
  /-- Every strict fiber is an ∞-topos. -/
  fiberTopos : ∀ s : S _⦋0⦌,
    IsInfinityTopos.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) s))
  /-- Every coCartesian pushforward along an edge is left exact. -/
  edgeLeftExact : ∀ (e : (Δ[1] : SSet.{max (u + 1) v}) ⟶ S)
    (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1),
    (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F → IsLeftExact F

/-! ### Basic properties and equivalence invariance of ∞-topoi (HTT Remark 6.3.1.3) -/

/-- Every ∞-topos is a quasicategory. -/
theorem IsInfinityTopos.quasicategory {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, ⟨M, -, -⟩, -⟩ := hX
  exact M.targetQuasicategory

private theorem exists_homotopyInverse_cat {P P' : SSet.{w}} [P.Quasicategory] [P'.Quasicategory]
    {e : P ⟶ P'} (he : SSet.categoricalEquivalences e) :
    ∃ s : P' ⟶ P, AreHomotopic (e ≫ s) (𝟙 P) ∧ AreHomotopic (s ≫ e) (𝟙 P') := by
  obtain ⟨s, h, h'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h'⟩

private theorem categoricalEquivalences_of_areHomotopic {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {f g : A ⟶ B} (h : AreHomotopic f g) :
    SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences g := by
  constructor
  · intro hf
    obtain ⟨s, h1, h2⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
    refine (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨s, ?_, ?_⟩
    · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        ((h.symm.comp_right s).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1))
    · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        ((h.symm.comp_left s).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2))
  · intro hg
    obtain ⟨s, h1, h2⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 hg
    refine (SSet.categoricalEquivalences_iff_exists_inverse f).2 ⟨s, ?_, ?_⟩
    · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        ((h.comp_right s).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1))
    · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        ((h.comp_left s).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2))

private theorem isLeftExact_of_categoricalEquivalences {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    IsLeftExact f := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  change IsKappaLeftExact f Cardinal.aleph0.{w}
  rw [isKappaLeftExact_iff_op]
  exact isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
    ((categoricalEquivalences_op_iff f).2 hf)

private theorem isLeftExact_of_isIso {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) [IsIso f] : IsLeftExact f :=
  isLeftExact_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso f)

private theorem isFullyFaithful_comp_of_categoricalEquivalences {A B C : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : SSet.categoricalEquivalences f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  have hfFF : SimplicialMap.IsFullyFaithful f :=
    ((SimplicialFunctor.isGeometricEquivalence_iff (coherentRealization.map f)).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf)).1
  intro x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map f).map x y)) := hfFF x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) := hg _ _
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map (f ≫ g)).map x y))
  rw [coherentRealization.map_comp]
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫
      (coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y)))
  rw [Functor.map_comp]
  infer_instance

private theorem rlp_monomorphisms_of_trivialKan {A B : SSet.{w}} {e : A ⟶ B}
    (he : trivialKanFibrations e) : (monomorphisms SSet.{w}).rlp e := by
  rw [SSet.rlp_monomorphisms]
  exact he

private theorem innerFibration_of_trivialKan {A B : SSet.{w}} {e : A ⟶ B}
    (he : trivialKanFibrations e) : InnerFibration e := by
  rw [innerFibration_iff]
  intro U V i hi
  have hmono : monomorphisms SSet.{w} i := by
    cases hi with
    | intro _ _ _ => exact monomorphisms.infer_property _
  exact rlp_monomorphisms_of_trivialKan he i hmono

/-- `IsInfinityTopos` is invariant under categorical equivalence of quasicategories. -/
theorem IsInfinityTopos.of_categoricalEquivalences_target {X Y : SSet.{max (u + 1) v}}
    [Y.Quasicategory] {e : Y ⟶ X} (he : SSet.categoricalEquivalences e)
    (hX : IsInfinityTopos.{u, v} X) : IsInfinityTopos.{u, v} Y := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, hC, L, R, hAdj, hR, hL, κ, hκ⟩ := hX
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := hκ.sourceQuasicategory
  obtain ⟨e', he1, he2⟩ := exists_homotopyInverse_cat he
  have he'Cat : SSet.categoricalEquivalences e' :=
    SSet.categoricalEquivalences.of_postcomp e' e he
      ((categoricalEquivalences_of_areHomotopic he2).2 (SSet.categoricalEquivalences.id_mem X))
  have hAdjE : IsQuasicategoryLeftAdjoint e' e :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id he2 he1
  have hAdj' : IsQuasicategoryLeftAdjoint (L ≫ e') (e ≫ R) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj hAdjE
  have hR' : SimplicialMap.IsFullyFaithful (e ≫ R) :=
    isFullyFaithful_comp_of_categoricalEquivalences he hR
  have hL' : IsLeftExact (L ≫ e') :=
    hL.comp (isLeftExact_of_categoricalEquivalences he'Cat)
  have hHom : AreHomotopic ((L ≫ e') ≫ (e ≫ R)) (L ≫ R) := by
    have h2 : AreHomotopic (L ≫ (e' ≫ e) ≫ R) (L ≫ 𝟙 X ≫ R) :=
      (he2.comp_right R).comp_left L
    simpa only [Category.assoc, Category.id_comp] using h2
  refine ⟨C, hC, L ≫ e', e ≫ R, hAdj', hR', hL', κ, ?_⟩
  refine ⟨hκ.sourceQuasicategory, hκ.targetQuasicategory, hκ.isRegular,
    hκ.exists_colimit, fun hK c hc ↦ ?_⟩
  exact (isColimitDiagram_comp_iff_of_areHomotopic hHom c).2 (hκ.preserves_colimit hK c hc)

/-- `IsInfinityTopos` is invariant under trivial Kan fibrations. -/
theorem IsInfinityTopos.of_trivialKanFibrations {X Y : SSet.{max (u + 1) v}}
    {e : Y ⟶ X} (he : trivialKanFibrations e) (hX : IsInfinityTopos.{u, v} X) :
    IsInfinityTopos.{u, v} Y := by
  let : X.Quasicategory := hX.quasicategory
  let : InnerFibration e := innerFibration_of_trivialKan he
  let : Y.Quasicategory := SSet.quasicategory_of_innerFibration e
  exact hX.of_categoricalEquivalences_target
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_of_trivialKan he))

/-- `IsInfinityTopos` is invariant under simplicial isomorphism. -/
theorem IsInfinityTopos.of_iso {X Y : SSet.{max (u + 1) v}}
    (e : Y ≅ X) (hX : IsInfinityTopos.{u, v} X) : IsInfinityTopos.{u, v} Y :=
  hX.of_trivialKanFibrations (trivialKanFibrations.of_isIso e.hom)

/-- **HTT Remark 6.3.1.3.** Any categorical equivalence between quasicategories whose target is
an ∞-topos is a geometric morphism of ∞-topoi. -/
def GeometricMorphism.ofCategoricalEquivalences {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] (hY : IsInfinityTopos.{u, v} Y) {e : X ⟶ Y}
    (he : SSet.categoricalEquivalences e) : GeometricMorphism.{u, v} X Y := by
  let : Y.Quasicategory := hY.quasicategory
  let hInv := exists_homotopyInverse_cat he
  let e' := hInv.choose
  have he1 : AreHomotopic (e ≫ e') (𝟙 X) := hInv.choose_spec.1
  have he2 : AreHomotopic (e' ≫ e) (𝟙 Y) := hInv.choose_spec.2
  have he'Cat : SSet.categoricalEquivalences e' :=
    SSet.categoricalEquivalences.of_postcomp e' e he
      ((categoricalEquivalences_of_areHomotopic he2).2 (SSet.categoricalEquivalences.id_mem Y))
  exact
    { sourceTopos := hY.of_categoricalEquivalences_target he
      targetTopos := hY
      pushforward := e
      inverseImage := e'
      adjunction := isQuasicategoryLeftAdjoint_of_areHomotopic_id he2 he1
      leftExact := isLeftExact_of_categoricalEquivalences he'Cat }

@[simp]
theorem GeometricMorphism.ofCategoricalEquivalences_pushforward {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] (hY : IsInfinityTopos.{u, v} Y) {e : X ⟶ Y}
    (he : SSet.categoricalEquivalences e) :
    (GeometricMorphism.ofCategoricalEquivalences hY he).pushforward = e := by rfl

/-- Any trivial Kan fibration into an ∞-topos is a geometric morphism, with a strict section as
its inverse image. -/
def GeometricMorphism.ofTrivialKanFibrations {X Y : SSet.{max (u + 1) v}}
    (hY : IsInfinityTopos.{u, v} Y) {e : X ⟶ Y} (he : trivialKanFibrations e) :
    GeometricMorphism.{u, v} X Y := by
  let : Y.Quasicategory := hY.quasicategory
  let : InnerFibration e := innerFibration_of_trivialKan he
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e
  have hrlp : (monomorphisms SSet.{max (u + 1) v}).rlp e := rlp_monomorphisms_of_trivialKan he
  have := hrlp (initial.to Y) (monomorphisms.infer_property _)
  let sq : CommSq (initial.to X) (initial.to Y) e (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  let s : Y ⟶ X := sq.lift
  have hs : s ≫ e = 𝟙 Y := sq.fac_right
  have heCat : SSet.categoricalEquivalences e :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms hrlp
  have hsCat : SSet.categoricalEquivalences s :=
    SSet.categoricalEquivalences.of_postcomp s e heCat (hs.symm ▸ SSet.categoricalEquivalences.id_mem Y)
  exact
    { sourceTopos := hY.of_trivialKanFibrations he
      targetTopos := hY
      pushforward := e
      inverseImage := s
      adjunction := isQuasicategoryLeftAdjoint_section_trivial he s hs
      leftExact := isLeftExact_of_categoricalEquivalences hsCat }

@[simp]
theorem GeometricMorphism.ofTrivialKanFibrations_pushforward {X Y : SSet.{max (u + 1) v}}
    (hY : IsInfinityTopos.{u, v} Y) {e : X ⟶ Y} (he : trivialKanFibrations e) :
    (GeometricMorphism.ofTrivialKanFibrations hY he).pushforward = e := by rfl

/-- Any simplicial isomorphism into an ∞-topos is a geometric morphism. -/
def GeometricMorphism.ofIso {X Y : SSet.{max (u + 1) v}}
    (hY : IsInfinityTopos.{u, v} Y) (e : X ≅ Y) : GeometricMorphism.{u, v} X Y := by
  let : Y.Quasicategory := hY.quasicategory
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact
    { sourceTopos := hY.of_iso e
      targetTopos := hY
      pushforward := e.hom
      inverseImage := e.inv
      adjunction := isQuasicategoryLeftAdjoint_section_trivial
        (trivialKanFibrations.of_isIso e.hom) e.inv e.inv_hom_id
      leftExact := isLeftExact_of_isIso e.inv }

@[simp]
theorem GeometricMorphism.ofIso_pushforward {X Y : SSet.{max (u + 1) v}}
    (hY : IsInfinityTopos.{u, v} Y) (e : X ≅ Y) :
    (GeometricMorphism.ofIso hY e).pushforward = e.hom := by rfl

set_option backward.isDefEq.respectTransparency false in
private theorem presheaves_exists_isInfinityLimit (C : SSet.{u})
    (K : SSet.{max (u + 1) v}) [K.Finite] (d : K ⟶ PresheafAmbient.presheaves.{u, v} C) :
    ∃ c, IsInfinityLimit d c := by
  let F := IndAmbient.lift.{u + 1, v}
  let P₀ : SSet.{u + 1} := printedPresheaves C
  let P : SSet.{max (u + 1) v} := F.obj P₀
  let : FunctorToTypes.Small.{u + 1} K := inferInstance
  let K₀ : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
  let eK : F.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, v} K
  let : FunctorToTypes.Small.{u} K₀ := fun n ↦
    let : Small.{u} (K.obj n) := inferInstance
    small_of_injective ((eK.app n).toEquiv.injective.comp ULift.up_injective)
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, v}
  let d₀ : K₀ ⟶ P₀ := ff.preimage (eK.hom ≫ d)
  have hd₀ : F.map d₀ = eK.hom ≫ d := ff.map_preimage _
  obtain ⟨c₀, hc₀, hLim₀⟩ :=
    exists_limitDiagram_functorSimplicialSet (A := (SSet.uliftFunctor.{u + 1, u}).obj C.op)
      (D := spaces.{u}) d₀ (fun a ↦ by
        obtain ⟨c, hc, _, hLim⟩ := exists_limitDiagram_spaces (d₀ ≫ evalAtVertex a spaces.{u})
        exact ⟨c, hc, hLim⟩)
  let qOp0 : simplicialRightCone (F.obj K₀.op) ⟶ F.obj P₀.op :=
    IndAmbient.liftCone.{u + 1, v} (oppositeLimitConeDiagram c₀)
  have hqOp0Col : IsColimitDiagram qOp0 :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} (oppositeLimitConeDiagram c₀)).2
      ((isLimitDiagram_iff_isColimitDiagram_opposite c₀).1 hLim₀)
  let eOpK : (F.obj K₀).op ≅ F.obj K₀.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let eOpP : F.obj P₀.op ≅ P.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let eKOp : K.op ≅ F.obj K₀.op := SSet.opFunctor.mapIso eK.symm ≪≫ eOpK
  let qOp : simplicialRightCone K.op ⟶ P.op :=
    simplicialRightConeFunctor.map eKOp.hom ≫ qOp0 ≫ eOpP.hom
  have hqOpCol : IsColimitDiagram qOp := by
    let : P₀.Quasicategory := functorSimplicialSet_quasicategory _ _
    let : P₀.op.Quasicategory := quasicategory_op
    let : (F.obj P₀.op).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P₀.op).2 inferInstance
    let : P.Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P₀).2 inferInstance
    let : P.op.Quasicategory := quasicategory_op
    have h1 : IsColimitDiagram (simplicialRightConeFunctor.map eKOp.hom ≫ qOp0) :=
      ((isCofinal_of_isIso eKOp.hom).isColimitDiagram_reindex_iff qOp0).2 hqOp0Col
    have h2 : IsColimitDiagram ((simplicialRightConeFunctor.map eKOp.hom ≫ qOp0) ≫ eOpP.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eOpP.hom) _).2 h1
    simpa only [qOp, Category.assoc] using h2
  let q : simplicialLeftCone K ⟶ P :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ qOp)
  have hqOp : oppositeLimitConeDiagram q = qOp := by
    change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map q = qOp
    rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage]
    exact Iso.inv_hom_id_assoc (simplicialLeftConeOpIso K) qOp
  have hqLim : IsLimitDiagram q :=
    (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hqOp.symm ▸ hqOpCol)
  have hqBase : simplicialLeftConeDiagram.app K ≫ q = d := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ q) = SSet.opFunctor.map d
    rw [SSet.opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
    change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q = SSet.opFunctor.map d
    rw [hqOp]
    dsimp only [qOp]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app _),
      IndAmbient.liftCone_diagram]
    have h2 : simplicialRightConeDiagram.app K₀.op ≫ oppositeLimitConeDiagram c₀ =
        SSet.opFunctor.map d₀ := by
      rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
        ← SSet.opFunctor.map_comp, hc₀]
    have h2' : F.map (simplicialRightConeDiagram.app K₀.op ≫ oppositeLimitConeDiagram c₀) =
        F.map (SSet.opFunctor.map d₀) := congrArg F.map h2
    rw [h2']
    have hcomm : eOpK.hom ≫ F.map (SSet.opFunctor.map d₀) ≫ eOpP.hom =
        SSet.opFunctor.map (F.map d₀) := by
      ext n x
      rfl
    change (SSet.opFunctor.map eK.inv ≫ eOpK.hom) ≫ F.map (SSet.opFunctor.map d₀) ≫ eOpP.hom = _
    rw [Category.assoc, hcomm, hd₀, SSet.opFunctor.map_comp, ← Category.assoc,
      ← SSet.opFunctor.map_comp, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp]
  exact ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hqBase⟩,
    (isInfinityLimit_iff_isLimitDiagram d _).2 (by simpa only [Equiv.apply_symm_apply] using hqLim)⟩

/-- Every ∞-topos admits all finite limits (`AdmitsFiniteColimits X.op`). -/
theorem IsInfinityTopos.admitsFiniteColimits_op {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : AdmitsFiniteColimits X.op := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, hL, _, hκ⟩ := hX
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := hκ.sourceQuasicategory
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
  obtain ⟨q, hqBase, hqLim⟩ :=
    hAdj.exists_isLimitDiagram_of_leftExact hR hL d (presheaves_exists_isInfinityLimit C K (d ≫ R))
  exact ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hqBase⟩,
    (isInfinityLimit_iff_isLimitDiagram d _).2 (by simpa only [Equiv.apply_symm_apply] using hqLim)⟩

/-! ### Cartesian and coCartesian sections of a fibration -/

section Sections

variable {X S : SSet.{w}} (p : X ⟶ S)

/-- The property on vertices of `sectionSpace p (𝟙 S)` of sending every edge of `S` to a
`p`-Cartesian edge of `X`. -/
@[expose]
def cartesianSectionsProperty : ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory :=
  fun x ↦ ∀ e : (Δ[1] : SSet.{w}) ⟶ S,
    IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p (𝟙 S) (HomotopyCategory.objEquiv x)).val)

/-- The full subcategory of `sectionSpace p (𝟙 S)` spanned by the Cartesian sections of `p`. -/
abbrev cartesianSections : (sectionSpace p (𝟙 S)).Subcomplex :=
  fullSubcategory (sectionSpace p (𝟙 S)) (cartesianSectionsProperty p)

/-- The property on vertices of `sectionSpace p (𝟙 S)` of sending every edge of `S` to a
`p`-coCartesian edge of `X`. -/
@[expose]
def cocartesianSectionsProperty : ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory :=
  fun x ↦ ∀ e : (Δ[1] : SSet.{w}) ⟶ S,
    IsCocartesianEdge p (e ≫ (strictSectionVertexEquiv p (𝟙 S) (HomotopyCategory.objEquiv x)).val)

/-- The full subcategory of `sectionSpace p (𝟙 S)` spanned by the coCartesian sections of `p`. -/
abbrev cocartesianSections : (sectionSpace p (𝟙 S)).Subcomplex :=
  fullSubcategory (sectionSpace p (𝟙 S)) (cocartesianSectionsProperty p)

/-- Evaluation of Cartesian sections at a vertex `s` of the base `S`. -/
@[expose]
def cartesianSectionsEvaluation (s : S _⦋0⦌) :
    (cartesianSections p : SSet.{w}) ⟶ pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s) :=
  (cartesianSections p).ι ≫ strictFiberSectionEvaluation p s

/-- Evaluation of coCartesian sections at a vertex `s` of the base `S`. -/
@[expose]
def cocartesianSectionsEvaluation (s : S _⦋0⦌) :
    (cocartesianSections p : SSet.{w}) ⟶ pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s) :=
  (cocartesianSections p).ι ≫ strictFiberSectionEvaluation p s

theorem mem_cartesianSections_vertex (x : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    x ∈ (cartesianSections p).obj (op ⦋0⦌) ↔
      ∀ e : (Δ[1] : SSet.{w}) ⟶ S,
        IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p (𝟙 S) x).val) :=
  mem_fullSubcategory_obj_zero (cartesianSectionsProperty p) x

theorem mem_cocartesianSections_vertex (x : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    x ∈ (cocartesianSections p).obj (op ⦋0⦌) ↔
      ∀ e : (Δ[1] : SSet.{w}) ⟶ S,
        IsCocartesianEdge p (e ≫ (strictSectionVertexEquiv p (𝟙 S) x).val) :=
  mem_fullSubcategory_obj_zero (cocartesianSectionsProperty p) x

/-- A map `K ⟶ sectionSpace p (𝟙 S)` factors through `cartesianSections p` if and only if for
every vertex `v` of `K` and every edge `e` of `S`, the induced edge of `X` is `p`-Cartesian. -/
theorem range_le_cartesianSections_iff {K : SSet.{w}} (f : K ⟶ sectionSpace p (𝟙 S)) :
    SSet.Subcomplex.range f ≤ cartesianSections p ↔
      ∀ (v : K _⦋0⦌) (e : (Δ[1] : SSet.{w}) ⟶ S),
        IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p (𝟙 S) (f.app (op ⦋0⦌) v)).val) := by
  constructor
  · intro h v e
    exact (mem_cartesianSections_vertex p _).1 (h (op ⦋0⦌) ⟨v, rfl⟩) e
  · intro h
    apply range_le_fullSubcategory_of_vertices
    intro v
    exact h v

private theorem braiding_hom_comp_hom (A B : SSet.{w}) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private def cartesianSectionsToFlatMapOver (hp : IsCartesianFibration p) :
    (cartesianSections p : SSet.{w}) ⟶
      (MarkedSSet.flatMapOver
        (MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S))
        (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{w}) :=
  let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let K := (cartesianSections p : SSet.{w})
  (MarkedSSet.flatMapOverEquiv K Ssharp Xnat).symm
    ⟨{ hom := (β_ K S).hom ≫
          (sectionSpaceHomEquiv p (𝟙 S) K (cartesianSections p).ι).val
       map_mem := by
         intro e he
         change IsCartesianEdge p _
         rcases he.1 with ⟨v, hv⟩
         let eSS : (Δ[1] : SSet.{w}) ⟶ K ⊗ S := e
         have hv' : SSet.const v = eSS ≫ fst K S := hv
         have hsec := (mem_cartesianSections_vertex p v.val).1 v.property (eSS ≫ snd K S)
         have hval : (eSS ≫ snd K S) ≫
             (strictSectionVertexEquiv p (𝟙 S) ((cartesianSections p).ι.app (op ⦋0⦌) v)).val =
             eSS ≫ (β_ K S).hom ≫
               (sectionSpaceHomEquiv p (𝟙 S) K (cartesianSections p).ι).val := by
           rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq,
             ← Category.assoc, ← Category.assoc, ← Category.assoc]
           congr 1
           apply CartesianMonoidalCategory.hom_ext
           · rw [Category.assoc, Category.assoc, braiding_hom_fst, lift_snd, Category.comp_id,
               Category.assoc, braiding_hom_fst]
           · rw [Category.assoc, Category.assoc, braiding_hom_snd, lift_fst, SSet.comp_const,
               Category.assoc, braiding_hom_snd]
             exact hv'
         exact hval ▸ hsec },
     by
       apply MarkedSSet.Hom.ext
       change ((β_ K S).hom ≫
         (sectionSpaceHomEquiv p (𝟙 S) K (cartesianSections p).ι).val) ≫ p =
         snd K S ≫ 𝟙 S
       rw [Category.assoc, (sectionSpaceHomEquiv p (𝟙 S) K _).property,
         braiding_hom_fst_assoc]⟩

private def cartesianSectionsFromFlatMapOver (hp : IsCartesianFibration p) :
    (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S))
      (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{w}) ⟶
      (cartesianSections p : SSet.{w}) :=
  let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let M := (MarkedSSet.flatMapOver Ssharp Xnat : SSet.{w})
  let F : M ⊗ S ⟶ X := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom
  have hF : F ≫ p = snd M S ≫ 𝟙 S :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).2
  let s : M ⟶ sectionSpace p (𝟙 S) :=
    (sectionSpaceHomEquiv p (𝟙 S) M).symm ⟨(β_ S M).hom ≫ F, by
      rw [Category.assoc, hF, braiding_hom_snd_assoc]⟩
  Subcomplex.lift s ((range_le_cartesianSections_iff p s).2 fun v e ↦ by
    have hm := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.map_mem
      (e := lift (SSet.const v) e) ⟨⟨v, by simp⟩, trivial⟩
    change IsCartesianEdge p (lift (SSet.const v) e ≫ F) at hm
    have hval : e ≫ (strictSectionVertexEquiv p (𝟙 S) (s.app (op ⦋0⦌) v)).val =
        lift (SSet.const v) e ≫ F := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      dsimp only [s]
      rw [Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
    exact hval.symm ▸ hm)

private theorem flatMapOverEquiv_comp_parameter_hom {S K L : SSet.{w}}
    (X Y : MarkedSSetOver S) (f : K ⟶ L) (g : L ⟶ (MarkedSSet.flatMapOver X Y : SSet.{w})) :
    (MarkedSSet.flatMapOverEquiv K X Y (f ≫ g)).1.hom =
      (f ▷ X.left.obj) ≫ (MarkedSSet.flatMapOverEquiv L X Y g).1.hom :=
  congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv_comp_parameter X Y f g)

private theorem cartesianSectionsFromFlatMapOver_spec (hp : IsCartesianFibration p) :
    let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
    let M := (MarkedSSet.flatMapOver Ssharp Xnat : SSet.{w})
    (sectionSpaceHomEquiv p (𝟙 S) M
      (cartesianSectionsFromFlatMapOver p hp ≫ (cartesianSections p).ι)).val =
      (β_ S M).hom ≫ (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom := by
  dsimp only [cartesianSectionsFromFlatMapOver]
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
  rfl

private theorem cartesianSectionsToFlatMapOver_spec (hp : IsCartesianFibration p) :
    let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
    (MarkedSSet.flatMapOverEquiv (cartesianSections p : SSet.{w}) Ssharp Xnat
      (cartesianSectionsToFlatMapOver p hp)).1.hom =
      (β_ (cartesianSections p : SSet.{w}) S).hom ≫
        (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
          (cartesianSections p).ι).val := by
  dsimp only [cartesianSectionsToFlatMapOver]
  rw [Equiv.apply_symm_apply]
  rfl

private theorem cartesianSectionsIsoFlatMapOver_hom_inv (hp : IsCartesianFibration p) :
    cartesianSectionsToFlatMapOver p hp ≫ cartesianSectionsFromFlatMapOver p hp = 𝟙 _ := by
  let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let M := (MarkedSSet.flatMapOver Ssharp Xnat : SSet.{w})
  let ev : M ⊗ S ⟶ X := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom
  let evK : (cartesianSections p : SSet.{w}) ⊗ S ⟶ X :=
    (MarkedSSet.flatMapOverEquiv (cartesianSections p : SSet.{w}) Ssharp Xnat
      (cartesianSectionsToFlatMapOver p hp)).1.hom
  apply (cancel_mono (cartesianSections p).ι).1
  rw [Category.assoc, Category.id_comp]
  apply (sectionSpaceHomEquiv p (𝟙 S) _).injective
  apply Subtype.ext
  have h1 : evK = (cartesianSectionsToFlatMapOver p hp ▷ S) ≫ ev := by
    have h := flatMapOverEquiv_comp_parameter_hom Ssharp Xnat
      (cartesianSectionsToFlatMapOver p hp) (𝟙 M)
    rw [Category.comp_id] at h
    exact h
  calc (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
        (cartesianSectionsToFlatMapOver p hp ≫
          cartesianSectionsFromFlatMapOver p hp ≫ (cartesianSections p).ι)).val
      = (S ◁ cartesianSectionsToFlatMapOver p hp) ≫
          (sectionSpaceHomEquiv p (𝟙 S) M
            (cartesianSectionsFromFlatMapOver p hp ≫ (cartesianSections p).ι)).val :=
        sectionSpaceHomEquiv_comp_parameter p (𝟙 S)
          (cartesianSectionsFromFlatMapOver p hp ≫ (cartesianSections p).ι)
          (cartesianSectionsToFlatMapOver p hp)
    _ = (S ◁ cartesianSectionsToFlatMapOver p hp) ≫ (β_ S M).hom ≫ ev :=
        congrArg ((S ◁ cartesianSectionsToFlatMapOver p hp) ≫ ·)
          (cartesianSectionsFromFlatMapOver_spec p hp)
    _ = (β_ S (cartesianSections p : SSet.{w})).hom ≫
          (cartesianSectionsToFlatMapOver p hp ▷ S) ≫ ev :=
        BraidedCategory.braiding_naturality_right_assoc _ _ _
    _ = (β_ S (cartesianSections p : SSet.{w})).hom ≫ evK :=
        congrArg ((β_ S (cartesianSections p : SSet.{w})).hom ≫ ·) h1.symm
    _ = (β_ S (cartesianSections p : SSet.{w})).hom ≫
          (β_ (cartesianSections p : SSet.{w}) S).hom ≫
          (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
            (cartesianSections p).ι).val :=
        congrArg ((β_ S (cartesianSections p : SSet.{w})).hom ≫ ·)
          (cartesianSectionsToFlatMapOver_spec p hp)
    _ = ((β_ S (cartesianSections p : SSet.{w})).hom ≫
          (β_ (cartesianSections p : SSet.{w}) S).hom) ≫
          (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
            (cartesianSections p).ι).val :=
        (Category.assoc _ _ _).symm
    _ = (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
          (cartesianSections p).ι).val := by
        rw [braiding_hom_comp_hom, Category.id_comp]

private theorem cartesianSectionsIsoFlatMapOver_inv_hom (hp : IsCartesianFibration p) :
    cartesianSectionsFromFlatMapOver p hp ≫ cartesianSectionsToFlatMapOver p hp = 𝟙 _ := by
  let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let M := (MarkedSSet.flatMapOver Ssharp Xnat : SSet.{w})
  let ev : M ⊗ S ⟶ X := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom
  let evK : (cartesianSections p : SSet.{w}) ⊗ S ⟶ X :=
    (MarkedSSet.flatMapOverEquiv (cartesianSections p : SSet.{w}) Ssharp Xnat
      (cartesianSectionsToFlatMapOver p hp)).1.hom
  apply (MarkedSSet.flatMapOverEquiv M Ssharp Xnat).injective
  apply Subtype.ext
  apply MarkedSSet.Hom.ext
  let lhs : M ⊗ S ⟶ X := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat
      (cartesianSectionsFromFlatMapOver p hp ≫ cartesianSectionsToFlatMapOver p hp)).1.hom
  have h1 : lhs = (cartesianSectionsFromFlatMapOver p hp ▷ S) ≫ evK :=
    flatMapOverEquiv_comp_parameter_hom Ssharp Xnat
      (cartesianSectionsFromFlatMapOver p hp) (cartesianSectionsToFlatMapOver p hp)
  have hsec := (sectionSpaceHomEquiv_comp_parameter p (𝟙 S)
    (cartesianSections p).ι (cartesianSectionsFromFlatMapOver p hp)).symm
  change lhs = ev
  calc lhs
      = (cartesianSectionsFromFlatMapOver p hp ▷ S) ≫ evK := h1
    _ = (cartesianSectionsFromFlatMapOver p hp ▷ S) ≫
          (β_ (cartesianSections p : SSet.{w}) S).hom ≫
          (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
            (cartesianSections p).ι).val :=
        congrArg ((cartesianSectionsFromFlatMapOver p hp ▷ S) ≫ ·)
          (cartesianSectionsToFlatMapOver_spec p hp)
    _ = (β_ M S).hom ≫ (S ◁ cartesianSectionsFromFlatMapOver p hp) ≫
          (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
            (cartesianSections p).ι).val :=
        BraidedCategory.braiding_naturality_left_assoc _ _ _
    _ = (β_ M S).hom ≫ (β_ S M).hom ≫ ev :=
        congrArg ((β_ M S).hom ≫ ·) (hsec.trans (cartesianSectionsFromFlatMapOver_spec p hp))
    _ = ((β_ M S).hom ≫ (β_ S M).hom) ≫ ev :=
        (Category.assoc _ _ _).symm
    _ = ev := by
        rw [braiding_hom_comp_hom, Category.id_comp]

/-- Identification of `cartesianSections p` with `Map♭_S(S♯, X♮)`. -/
private def cartesianSectionsIsoFlatMapOver (hp : IsCartesianFibration p) :
    (cartesianSections p : SSet.{w}) ≅
      (MarkedSSet.flatMapOver
        (MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S))
        (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{w}) where
  hom := cartesianSectionsToFlatMapOver p hp
  inv := cartesianSectionsFromFlatMapOver p hp
  hom_inv_id := cartesianSectionsIsoFlatMapOver_hom_inv p hp
  inv_hom_id := cartesianSectionsIsoFlatMapOver_inv_hom p hp

private def cartesianSectionsPullbackToFlatMapOver {S' : SSet.{w}} (i : S' ⟶ S)
    (hp : IsCartesianFibration p) :
    (cartesianSections (pullback.snd p i) : SSet.{w}) ⟶
      (MarkedSSet.flatMapOver
        (MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i)
        (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{w}) :=
  let p' := pullback.snd p i
  let S'sharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let K := (cartesianSections p' : SSet.{w})
  (MarkedSSet.flatMapOverEquiv K S'sharp Xnat).symm
    ⟨{ hom := (β_ K S').hom ≫
          (sectionSpaceHomEquiv p' (𝟙 S') K (cartesianSections p').ι).val ≫
          pullback.fst p i
       map_mem := by
         intro e he
         change IsCartesianEdge p _
         rcases he.1 with ⟨v, hv⟩
         let eSS : (Δ[1] : SSet.{w}) ⟶ K ⊗ S' := e
         have hv' : SSet.const v = eSS ≫ fst K S' := hv
         have hsec := (mem_cartesianSections_vertex p' v.val).1 v.property (eSS ≫ snd K S')
         have hval : (eSS ≫ snd K S') ≫
             (strictSectionVertexEquiv p' (𝟙 S') ((cartesianSections p').ι.app (op ⦋0⦌) v)).val =
             eSS ≫ (β_ K S').hom ≫
               (sectionSpaceHomEquiv p' (𝟙 S') K (cartesianSections p').ι).val := by
           rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq,
             ← Category.assoc, ← Category.assoc, ← Category.assoc]
           congr 1
           apply CartesianMonoidalCategory.hom_ext
           · rw [Category.assoc, Category.assoc, braiding_hom_fst, lift_snd, Category.comp_id,
               Category.assoc, braiding_hom_fst]
           · rw [Category.assoc, Category.assoc, braiding_hom_snd, lift_fst, SSet.comp_const,
               Category.assoc, braiding_hom_snd]
             exact hv'
         have hcart := (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p i) _).1 hsec
         have hval' := congrArg (· ≫ pullback.fst p i) hval
         change IsCartesianEdge p (eSS ≫ _)
         simpa only [Category.assoc] using hval' ▸ hcart },
     by
       apply MarkedSSet.Hom.ext
       change ((β_ K S').hom ≫
         (sectionSpaceHomEquiv p' (𝟙 S') K (cartesianSections p').ι).val ≫
         pullback.fst p i) ≫ p = snd K S' ≫ i
       rw [Category.assoc, Category.assoc, pullback.condition,
         ← Category.assoc _ p', (sectionSpaceHomEquiv p' (𝟙 S') K _).property,
         Category.assoc, braiding_hom_fst_assoc, Category.id_comp]⟩

private def cartesianSectionsPullbackFromFlatMapOver {S' : SSet.{w}} (i : S' ⟶ S)
    (hp : IsCartesianFibration p) :
    (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i)
      (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{w}) ⟶
      (cartesianSections (pullback.snd p i) : SSet.{w}) :=
  let p' := pullback.snd p i
  let S'sharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let M := (MarkedSSet.flatMapOver S'sharp Xnat : SSet.{w})
  let F : M ⊗ S' ⟶ X := (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.hom
  have hF : F ≫ p = snd M S' ≫ i :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).2
  let F' : S' ⊗ M ⟶ pullback p i :=
    pullback.lift ((β_ S' M).hom ≫ F) (fst S' M) (by
      rw [Category.assoc, hF, braiding_hom_snd_assoc])
  let s : M ⟶ sectionSpace p' (𝟙 S') :=
    (sectionSpaceHomEquiv p' (𝟙 S') M).symm ⟨F', by
      change F' ≫ pullback.snd p i = fst S' M ≫ 𝟙 S'
      rw [pullback.lift_snd, Category.comp_id]⟩
  Subcomplex.lift s ((range_le_cartesianSections_iff p' s).2 fun v e ↦ by
    have hm := (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.map_mem
      (e := lift (SSet.const v) e) ⟨⟨v, by simp⟩, trivial⟩
    change IsCartesianEdge p (lift (SSet.const v) e ≫ F) at hm
    have hval : (e ≫ (strictSectionVertexEquiv p' (𝟙 S') (s.app (op ⦋0⦌) v)).val) ≫
        pullback.fst p i = lift (SSet.const v) e ≫ F := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      dsimp only [s]
      rw [Equiv.apply_symm_apply]
      dsimp only [F']
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst,
        ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
    exact (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p i) _).2
      (hval.symm ▸ hm))

set_option backward.isDefEq.respectTransparency false in
/-- Identification of `cartesianSections (pullback.snd p i)` with `Map♭_S((S')♯, X♮)`. -/
private def cartesianSectionsPullbackIsoFlatMapOver {S' : SSet.{w}} (i : S' ⟶ S)
    (hp : IsCartesianFibration p) :
    (cartesianSections (pullback.snd p i) : SSet.{w}) ≅
      (MarkedSSet.flatMapOver
        (MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i)
        (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{w}) where
  hom := cartesianSectionsPullbackToFlatMapOver p i hp
  inv := cartesianSectionsPullbackFromFlatMapOver p i hp
  hom_inv_id := by
    let p' := pullback.snd p i
    let S'sharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
    apply (cancel_mono (cartesianSections p').ι).1
    rw [Category.assoc, Category.id_comp]
    apply (sectionSpaceHomEquiv p' (𝟙 S') _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cartesianSectionsPullbackFromFlatMapOver]
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
    dsimp only
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst,
        BraidedCategory.braiding_naturality_right_assoc]
      have h1 : (cartesianSectionsPullbackToFlatMapOver p i hp ▷ S') ≫
          (MarkedSSet.flatMapOverEquiv _ S'sharp Xnat (𝟙 _)).1.hom =
          (MarkedSSet.flatMapOverEquiv _ S'sharp Xnat
            (cartesianSectionsPullbackToFlatMapOver p i hp)).1.hom := by
        have h := congrArg MarkedSSet.Hom.hom
          (MarkedSSet.flatMapOverEquiv_comp_parameter S'sharp Xnat
            (cartesianSectionsPullbackToFlatMapOver p i hp) (𝟙 _))
        rw [Category.comp_id] at h
        exact h.symm
      change (β_ S' _).hom ≫ (cartesianSectionsPullbackToFlatMapOver p i hp ▷ S') ≫
        (MarkedSSet.flatMapOverEquiv _ S'sharp Xnat (𝟙 _)).1.hom = _
      rw [h1]
      dsimp only [cartesianSectionsPullbackToFlatMapOver]
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [← Category.assoc, braiding_hom_comp_hom, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, whiskerLeft_fst]
      simpa using ((sectionSpaceHomEquiv p' (𝟙 S') _ (cartesianSections p').ι).property).symm
  inv_hom_id := by
    let p' := pullback.snd p i
    let S'sharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
    apply (MarkedSSet.flatMapOverEquiv _ S'sharp Xnat).injective
    apply Subtype.ext
    apply MarkedSSet.Hom.ext
    have h1 := congrArg MarkedSSet.Hom.hom
      (MarkedSSet.flatMapOverEquiv_comp_parameter S'sharp Xnat
        (cartesianSectionsPullbackFromFlatMapOver p i hp)
        (cartesianSectionsPullbackToFlatMapOver p i hp))
    rw [h1]
    dsimp only [cartesianSectionsPullbackToFlatMapOver]
    rw [Equiv.apply_symm_apply]
    dsimp only
    change (cartesianSectionsPullbackFromFlatMapOver p i hp ▷ S') ≫ (β_ _ S').hom ≫ _ = _
    rw [BraidedCategory.braiding_naturality_left_assoc]
    rw [← Category.assoc _ _ (pullback.fst p i), ← sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cartesianSectionsPullbackFromFlatMapOver]
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
    dsimp only
    rw [pullback.lift_fst, ← Category.assoc, braiding_hom_comp_hom, Category.id_comp]

/-- Pullback restriction of Cartesian sections along a base change `i : S' ⟶ S`. -/
def cartesianSectionsRestriction {S' : SSet.{w}} (hp : IsCartesianFibration p) (i : S' ⟶ S) :
    (cartesianSections p : SSet.{w}) ⟶ (cartesianSections (pullback.snd p i) : SSet.{w}) :=
  let p' := pullback.snd p i
  let K := (cartesianSections p : SSet.{w})
  let F : S' ⊗ K ⟶ X := (i ▷ K) ≫ (sectionSpaceHomEquiv p (𝟙 S) K (cartesianSections p).ι).val
  let F' : S' ⊗ K ⟶ pullback p i :=
    pullback.lift F (fst S' K) (by
      dsimp only [F]
      rw [Category.assoc, (sectionSpaceHomEquiv p (𝟙 S) K _).property,
        whiskerRight_fst_assoc, Category.comp_id])
  let s : K ⟶ sectionSpace p' (𝟙 S') :=
    (sectionSpaceHomEquiv p' (𝟙 S') K).symm ⟨F', by
      change F' ≫ pullback.snd p i = fst S' K ≫ 𝟙 S'
      rw [pullback.lift_snd, Category.comp_id]⟩
  Subcomplex.lift s ((range_le_cartesianSections_iff p' s).2 fun v e ↦ by
    have hv := (mem_cartesianSections_vertex p v.val).1 v.property (e ≫ i)
    have hval : (e ≫ (strictSectionVertexEquiv p' (𝟙 S') (s.app (op ⦋0⦌) v)).val) ≫
        pullback.fst p i =
        (e ≫ i) ≫ (strictSectionVertexEquiv p (𝟙 S) v.val).val := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      dsimp only [s]
      rw [Equiv.apply_symm_apply]
      dsimp only [F', F]
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst]
      have hv_eq : (strictSectionVertexEquiv p (𝟙 S) v.val).val =
          lift (SSet.const v) (𝟙 S) ≫
            sectionSpaceParameterFamily p (𝟙 S) (cartesianSections p).ι := by
        simpa using strictSectionVertexEquiv_parameter p (𝟙 S) (cartesianSections p).ι v
      rw [hv_eq, sectionSpaceParameterFamily_eq, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
    exact (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p i) _).2
      (hval.symm ▸ hv))

/-- The underlying section family of `cartesianSectionsRestriction` composed with `pullback.fst`
is the pullback of the universal Cartesian section family along `i`. -/
theorem cartesianSectionsRestriction_ι_family {S' : SSet.{w}} (hp : IsCartesianFibration p)
    (i : S' ⟶ S) :
    (sectionSpaceHomEquiv (pullback.snd p i) (𝟙 S') (cartesianSections p : SSet.{w})
      (cartesianSectionsRestriction p hp i ≫ (cartesianSections (pullback.snd p i)).ι)).val ≫
      pullback.fst p i =
      (i ▷ (cartesianSections p : SSet.{w})) ≫
        (sectionSpaceHomEquiv p (𝟙 S) (cartesianSections p : SSet.{w})
          (cartesianSections p).ι).val := by
  dsimp only [cartesianSectionsRestriction]
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Step 1 of HTT Proposition 6.3.3.5 (general right-anodyne form).** For any Cartesian
fibration `p : X ⟶ S` and any right-anodyne map `i : S' ⟶ S`, the restriction map on Cartesian
sections `cartesianSections p ⟶ cartesianSections (pullback.snd p i)` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne
    {S' : SSet.{w}} (hp : IsCartesianFibration p) {i : S' ⟶ S}
    (hi : rightAnodyneExtensions i) :
    trivialKanFibrations (cartesianSectionsRestriction p hp i) := by
  let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
  let S'sharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let f : S'sharp ⟶ Ssharp := Over.homMk (MarkedSSet.sharp.map i) (by
    apply MarkedSSet.Hom.ext
    change i ≫ 𝟙 S = i
    exact Category.comp_id i)
  have htriv : trivialKanFibrations (MarkedSSet.flatMapOverPrecomp f Xnat) :=
    MarkedSSet.trivialKanFibrations_flatMapOverPrecomp_natural f
      (MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne hi) hp
  let eTop := cartesianSectionsIsoFlatMapOver p hp
  let eBot := cartesianSectionsPullbackIsoFlatMapOver p i hp
  have hcomm : cartesianSectionsRestriction p hp i ≫ eBot.hom =
      eTop.hom ≫ MarkedSSet.flatMapOverPrecomp f Xnat := by
    apply (MarkedSSet.flatMapOverEquiv _ S'sharp Xnat).injective
    apply Subtype.ext
    apply MarkedSSet.Hom.ext
    rw [MarkedSSet.flatMapOverEquiv_comp_precomp]
    have hBot := congrArg MarkedSSet.Hom.hom
      (MarkedSSet.flatMapOverEquiv_comp_parameter S'sharp Xnat
        (cartesianSectionsRestriction p hp i) eBot.hom)
    rw [hBot]
    dsimp only [eBot, cartesianSectionsPullbackIsoFlatMapOver, cartesianSectionsPullbackToFlatMapOver,
      eTop, cartesianSectionsIsoFlatMapOver, cartesianSectionsToFlatMapOver]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only
    change (cartesianSectionsRestriction p hp i ▷ S') ≫ (β_ _ S').hom ≫ _ =
      ((cartesianSections p : SSet.{w}) ◁ i) ≫ (β_ _ S).hom ≫ _
    rw [BraidedCategory.braiding_naturality_left_assoc,
      ← Category.assoc _ _ (pullback.fst p i), ← sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cartesianSectionsRestriction]
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
    dsimp only
    rw [pullback.lift_fst, ← Category.assoc, ← Category.assoc]
    congr 1
  exact (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk eTop eBot hcomm.symm)).2 htriv

end Sections

/-! ### Upper-set cofinality for directed posets -/

section UpperSet

variable {A : Type w} [PartialOrder A]

/-- The upper-set subposet `{ β : A // α ≤ β }` above `α`. -/
abbrev UpperSet (α : A) : Type w := { β : A // α ≤ β }

/-- The nerve inclusion `nerve {β : A // α ≤ β} ⟶ nerve A`. -/
@[expose]
def upperSetInclusion (α : A) : nerve (UpperSet α) ⟶ nerve A :=
  nerveMap (Subtype.mono_coe (fun β : A ↦ α ≤ β)).functor

instance mono_upperSetInclusion (α : A) : Mono (upperSetInclusion α) := by
  have : ∀ n, Mono ((upperSetInclusion α).app n) := by
    intro n
    rw [mono_iff_injective]
    intro x y h
    exact ComposableArrows.ext
      (fun i ↦ Subtype.ext (congrArg (fun z : ComposableArrows A n.unop.len ↦ z.obj i) h))
      (fun _ _ ↦ Subsingleton.elim _ _)
  exact NatTrans.mono_of_mono_app (upperSetInclusion α)

/-- For a directed partially ordered set `A` and any `α : A`, the upper-set nerve inclusion
`nerve {β : A // α ≤ β} ⟶ nerve A` is cofinal (HTT Theorem 4.1.3.1). -/
theorem isCofinal_upperSetInclusion [IsDirected A (· ≤ ·)] (α : A) :
    IsCofinal (upperSetInclusion α) := by
  rw [upperSetInclusion, isCofinal_nerveMap_iff]
  intro d
  let F := (Subtype.mono_coe (fun β : A ↦ α ≤ β)).functor
  have : CategoryTheory.IsFiltered (StructuredArrow d F) :=
    { cocone_objs := fun X Y ↦ by
        obtain ⟨γ, hXγ, hYγ⟩ := IsDirected.directed (r := (· ≤ ·)) X.right.val Y.right.val
        let γ' : UpperSet α := ⟨γ, X.right.property.trans hXγ⟩
        let Z : StructuredArrow d F :=
          StructuredArrow.mk (Y := γ') (homOfLE (X.hom.le.trans hXγ))
        refine ⟨Z, StructuredArrow.homMk (homOfLE hXγ) (Subsingleton.elim _ _),
          StructuredArrow.homMk (homOfLE hYγ) (Subsingleton.elim _ _), trivial⟩
      cocone_maps := fun X Y f g ↦ ⟨Y, 𝟙 Y, by
        apply StructuredArrow.hom_ext
        exact Subsingleton.elim _ _⟩
      nonempty := by
        obtain ⟨γ, hαγ, hdγ⟩ := IsDirected.directed (r := (· ≤ ·)) α d
        exact ⟨StructuredArrow.mk (Y := (⟨γ, hαγ⟩ : UpperSet α)) (homOfLE hdγ)⟩ }
  exact isWeaklyContractible_nerve_of_isFiltered

/-- For a directed poset `A`, the upper-set inclusion `nerve {β : A // α ≤ β} ⟶ nerve A` is
right anodyne (HTT Proposition 4.1.1.3(4)). -/
theorem rightAnodyneExtensions_upperSetInclusion [IsDirected A (· ≤ ·)] (α : A) :
    rightAnodyneExtensions (upperSetInclusion α) :=
  (isRightAnodyne_iff_rightAnodyneExtensions _).1
    ((isCofinal_iff_isRightAnodyne_of_mono (upperSetInclusion α)).1
      (isCofinal_upperSetInclusion α))

/-- **Step 1 of HTT Proposition 6.3.3.5 (poset upper-set form).** For any Cartesian fibration
`p : X ⟶ nerve A` over the nerve of a directed poset `A` and any `α : A`, the restriction of
Cartesian sections to `UpperSet α = {β : A // α ≤ β}` is a trivial Kan fibration. -/
theorem trivialKanFibrations_cartesianSectionsRestriction_upperSet [IsDirected A (· ≤ ·)]
    {X : SSet.{w}} {p : X ⟶ nerve A} (hp : IsCartesianFibration p) (α : A) :
    trivialKanFibrations (cartesianSectionsRestriction p hp (upperSetInclusion α)) :=
  trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne p hp
    (rightAnodyneExtensions_upperSetInclusion α)

end UpperSet

end

end HigherToposTheory
