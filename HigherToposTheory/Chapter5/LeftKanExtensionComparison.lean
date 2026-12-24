module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter5.FactorizationLocalization
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import all HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionAdjunction
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Comparison of a left Kan extension with another extension

Let `j : S ⟶ P` be a fully faithful map to a quasicategory, let `G : P ⟶ E` be a left Kan extension
along `j`, and let `h : P ⟶ E` agree with `G` on `S` up to homotopy. We construct the canonical
transformation from `G` to `h` (`LeftKanExtensionComparison.exists_cylinder`). It is an equivalence
at the objects of `S`. The objects at which it is an equivalence are closed under the colimits
which both functors preserve (`LeftKanExtensionComparison.isIsoAt_colimitConeApex`). So `G` and `h`
are homotopic when the objects of `S` generate `P` under such colimits
(`IsGeneratedUnderColimits.areHomotopic`). This argument occurs in HTT Lemma 5.3.5.8 and
Proposition 5.5.8.15.

We write the condition on `G` with the comma cones of `j`, that is, with
`PointwiseKanExtension.linkEvaluation j (SSet.const x)`. It is the condition of HTT Definition
4.3.2.2 for the full subcategory on the image of `j`
(`LeftKanExtensionComparison.isPointwiseLeftKan_range_iff`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension

set_option backward.isDefEq.respectTransparency false

namespace LeftKanExtensionComparison

/-- An edge between two vertices with the same image in the base of a map which is a trivial Kan
fibration on right mapping spaces, lying over the constant edge. -/
private theorem exists_edge_over_const {V W : SSet.{v}} (r : V ⟶ W) {x y : V _⦋0⦌}
    (h : r.app (op ⦋0⦌) x = r.app (op ⦋0⦌) y)
    (hr : trivialKanFibrations (rightMappingSpaceMap r x y)) :
    ∃ ε : (Δ[1] : SSet.{v}) ⟶ V, stdSimplex.δ (1 : Fin 2) ≫ ε = SSet.const x ∧
      stdSimplex.δ (0 : Fin 2) ≫ ε = SSet.const y ∧
        ε ≫ r = SSet.const (r.app (op ⦋0⦌) x) := by
  let e := rightMappingSpaceHomEquiv (Δ[0] : SSet.{v}) (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  let t := e.symm ⟨SSet.const (r.app (op ⦋0⦌) x), SSet.comp_const _ _,
    (SSet.comp_const _ _).trans (congrArg _ h)⟩
  obtain ⟨l, hl⟩ := trivialKanFibrations_surjective_zero hr (SSet.yonedaEquiv t)
  let l' : (Δ[0] : SSet.{v}) ⟶ rightMappingSpace x y := SSet.yonedaEquiv.symm l
  have hl' : l' ≫ rightMappingSpaceMap r x y = t := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hl]
  let F := rightMappingSpaceHomEquiv (Δ[0] : SSet.{v}) x y l'
  have hF : F.val ≫ r = SSet.const (r.app (op ⦋0⦌) x) := by
    rw [← rightMappingSpaceMap_homEquiv, hl', Equiv.apply_symm_apply]
  have h₁ : stdSimplex.δ (1 : Fin 2) =
      simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
    rw [simplicialJoinStdIso_inl, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
  have h₀ : stdSimplex.δ (0 : Fin 2) =
      simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
    rw [simplicialJoinStdIso_inr, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
  refine ⟨(simplicialJoinStdIso 0 0).inv ≫ F.val, ?_, ?_, ?_⟩
  · rw [h₁, Category.assoc, Iso.hom_inv_id_assoc]
    exact F.property.1
  · rw [h₀, Category.assoc, Iso.hom_inv_id_assoc]
    exact F.property.2
  · rw [Category.assoc, hF, SSet.comp_const]

private theorem uncurry_functionSpaceVertex {A B : SSet.{v}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) = fst _ _ ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]

/-- A cylinder restricted to a vertex of its parameter. -/
private theorem lift_const_uncurry {A B K : SSet.{v}} (k : K ⟶ (ihom A).obj B) (t : K _⦋0⦌)
    {f : A ⟶ B} (h : (SSet.const t : (Δ[0] : SSet.{v}) ⟶ K) ≫ k =
      SSet.const (functionSpaceVertexEquiv A B f)) :
    lift (𝟙 A) (SSet.const t) ≫ uncurry k = f := by
  have ht : lift (𝟙 A) (SSet.const t) = lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      A ◁ (SSet.const t : (Δ[0] : SSet.{v}) ⟶ K) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  rw [ht, Category.assoc, ← uncurry_natural_left, h, ← SSet.yonedaEquiv_symm_zero,
    uncurry_functionSpaceVertex, lift_fst_assoc, Category.id_comp]

variable {S P E : SSet.{v}} [P.Quasicategory] [E.Quasicategory] {j : S ⟶ P}

/-- The pointwise left Kan condition along the vertices in the image of a fully faithful map,
tested on the comma cones of this map. -/
theorem isPointwiseLeftKan_range_iff (hj : categoricalEquivalences (toFullVertexImage j))
    (f : P ⟶ E) : FullInclusionKanExtension.IsPointwiseLeftKan
      (fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (j.app (op ⦋0⦌))) f ↔
        ∀ x : P _⦋0⦌, IsColimitDiagram
          (linkEvaluation j (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P) ≫ f) := by
  refine forall_congr' fun x ↦ ?_
  let i := (fullVertexImage j).ι
  let w : (Δ[0] : SSet.{v}) ⟶ P := SSet.const x
  have hw : SSet.yonedaEquiv.symm x = w := SSet.yonedaEquiv_symm_zero x
  let m := linkPostcomp ((Category.comp_id j).trans (toFullVertexImage_ι j).symm)
    (Category.comp_id w)
  have hm : categoricalEquivalences m := categoricalEquivalences_linkPostcomp_over_identity
    (toFullVertexImage j) i (toFullVertexImage_ι j).symm hj w
  have he : simplicialRightConeFunctor.map m ≫ linkEvaluation i w = linkEvaluation j w :=
    (linkPostcomp_evaluation _ _).trans (Category.comp_id _)
  change IsColimitDiagram (linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ f) ↔ _
  rw [hw]
  refine (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ hm)) (linkEvaluation i w ≫ f)).trans ?_
  change IsColimitDiagram (simplicialRightConeFunctor.map m ≫ linkEvaluation i w ≫ f) ↔ _
  rw [← Category.assoc, he]

/-- A transformation of functors on `P`, given by a cylinder, is an equivalence at `x`. -/
@[expose] def IsIsoAt (H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E) (x : P _⦋0⦌) : Prop :=
  IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge H x)))

/-- Let `G` be a left Kan extension along a fully faithful map `j` and let `h` be a functor which
agrees with `G` on the source of `j`. Then there is a transformation from `G` to a functor
homotopic to `h` which is an equivalence on the image of `j`. -/
theorem exists_cylinder (hj : categoricalEquivalences (toFullVertexImage j)) {G h : P ⟶ E}
    (hG : ∀ x : P _⦋0⦌, IsColimitDiagram
      (linkEvaluation j (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P) ≫ G))
    (hh : AreHomotopic (j ≫ h) (j ≫ G)) :
    ∃ H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E, ι₀ ≫ H = G ∧ AreHomotopic h (ι₁ ≫ H) ∧
      ∀ s, IsIsoAt H (j.app (op ⦋0⦌) s) := by
  let Q : ObjectProperty P.HomotopyCategory :=
    fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (j.app (op ⦋0⦌))
  let i := (fullSubcategory P Q).ι
  have hK := (isPointwiseLeftKan_range_iff hj G).2 hG
  have hi : AreHomotopic (i ≫ h) (i ≫ G) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq] at hh ⊢
    refine (hj E).injective ?_
    change functionSpaceIsoClass (toFullVertexImage j ≫ i ≫ h) =
      functionSpaceIsoClass (toFullVertexImage j ≫ i ≫ G)
    rw [toFullVertexImage_ι_assoc, toFullVertexImage_ι_assoc]
    exact hh
  obtain ⟨h', hh', hhh⟩ := exists_homotopic_extension i h hi
  let T := (⊤_ SSet.{v})
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  let p : E ⟶ T := terminal.from E
  let g : P ⟶ T := terminal.from P
  have hp : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      ((isCocartesianFibration_iff_shared p).2
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal p
          terminalIsTerminal)).quasicategoryIsofibrations
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := E) g
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := E) (i ≫ g)
  let r := sectionSpaceRestriction i p g
  have hr : r ≫ e₀.hom = e.hom ≫ (pre i).app E :=
    FullInclusionKanExtension.terminalSectionSpaceIso_restriction i g
  let V (f : P ⟶ E) : (sectionSpace p g) _⦋0⦌ :=
    (strictSectionVertexEquiv p g).symm ⟨f, terminalIsTerminal.hom_ext _ _⟩
  have hV (f : P ⟶ E) : e.hom.app (op ⦋0⦌) (V f) = functionSpaceVertexEquiv P E f := by
    have h := strictSectionVertex_projection p g (V f)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hrV (f : P ⟶ E) : e₀.hom.app (op ⦋0⦌) (r.app (op ⦋0⦌) (V f)) =
      functionSpaceVertexEquiv _ E (i ≫ f) := by
    have h := ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) (V f)
    refine h.trans ?_
    change ((pre i).app E).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (V f)) = _
    rw [hV]
    exact functionSpaceVertexEquiv_pre i f
  have hrr : r.app (op ⦋0⦌) (V G) = r.app (op ⦋0⦌) (V h') := by
    apply (ConcreteCategory.bijective_of_isIso (e₀.hom.app (op ⦋0⦌))).1
    refine (hrV G).trans (Eq.trans ?_ (hrV h').symm)
    rw [hh']
  have htriv := trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise Q p g hp (V G) (V h')
    (by
      have hval : (strictSectionVertexEquiv p g (V G)).val = G :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hval]
      exact ⟨rfl, terminalIsTerminal.hom_ext _ _,
        fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).2 (hK x)⟩)
  obtain ⟨ε, hε₁, hε₀, hεr⟩ := exists_edge_over_const r hrr htriv
  let k : (Δ[1] : SSet.{v}) ⟶ (ihom P).obj E := ε ≫ e.hom
  have hk₁ : (stdSimplex.δ (1 : Fin 2)) ≫ k = SSet.const (functionSpaceVertexEquiv P E G) := by
    rw [← Category.assoc, hε₁, SSet.const_comp]
    exact congrArg _ (hV G)
  have hk₀ : (stdSimplex.δ (0 : Fin 2)) ≫ k = SSet.const (functionSpaceVertexEquiv P E h') := by
    rw [← Category.assoc, hε₀, SSet.const_comp]
    exact congrArg _ (hV h')
  have hki : k ≫ (pre i).app E = SSet.const (functionSpaceVertexEquiv _ E (i ≫ G)) := by
    rw [Category.assoc, ← hr, ← Category.assoc, hεr, SSet.const_comp]
    exact congrArg _ (hrV G)
  refine ⟨uncurry k, ?_, ?_, fun s ↦ ?_⟩
  · exact lift_const_uncurry k _ (by rw [← stdSimplex.δ_one_eq_const]; exact hk₁)
  · have : ι₁ ≫ uncurry k = h' :=
      lift_const_uncurry k _ (by rw [← stdSimplex.δ_zero_eq_const]; exact hk₀)
    rwa [this]
  · let s' := (toFullVertexImage j).app (op ⦋0⦌) s
    have hs : i.app (op ⦋0⦌) s' = j.app (op ⦋0⦌) s :=
      ConcreteCategory.congr_hom (congr_app (toFullVertexImage_ι j) (op ⦋0⦌)) s
    have hu : (i ▷ (Δ[1] : SSet.{v})) ≫ uncurry k = fst _ _ ≫ i ≫ G := by
      rw [← uncurry_pre_app, hki, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]),
        ← SSet.yonedaEquiv_symm_zero, uncurry_natural_left, uncurry_functionSpaceVertex,
        whiskerLeft_fst_assoc]
    have hc : lift (SSet.const (j.app (op ⦋0⦌) s)) (𝟙 (Δ[1] : SSet.{v})) ≫ uncurry k =
        SSet.const ((i ≫ G).app (op ⦋0⦌) s') := by
      have : lift (SSet.const (j.app (op ⦋0⦌) s)) (𝟙 (Δ[1] : SSet.{v})) =
          lift (SSet.const s') (𝟙 _) ≫ (i ▷ (Δ[1] : SSet.{v})) := by
        rw [lift_whiskerRight, SSet.const_comp, hs]
      rw [this, Category.assoc, hu, lift_fst_assoc, SSet.const_comp]
    have h := isEquivalenceEdge_const ((i ≫ G).app (op ⦋0⦌) s')
    rw [← hc] at h
    exact h

/-- The transformation as a functor to the arrow category of `E`. -/
private def arrowFamily (H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E) : P ⟶ (ihom (Δ[1] : SSet.{v})).obj E :=
  curry ((β_ (Δ[1] : SSet.{v}) P).hom ≫ H)

omit [P.Quasicategory] [E.Quasicategory] in
private theorem arrowFamily_endpoint (H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) :
    arrowFamily H ≫ arrowEndpoint E i =
      lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H := by
  rw [arrowFamily, LeanFormalizations.Quasicategories.curry_arrowEndpoint, ← Category.assoc]
  congr 1

omit [P.Quasicategory] [E.Quasicategory] in
private theorem arrowFamily_edge (H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E) (x : P _⦋0⦌) :
    (arrowVertexEdge ((arrowFamily H).app (op ⦋0⦌) x)).edge = cylinderEdge H x := by
  have hx : SSet.yonedaEquiv.symm ((arrowFamily H).app (op ⦋0⦌) x) =
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P) ≫ arrowFamily H := by
    rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry (SSet.yonedaEquiv.symm ((arrowFamily H).app (op ⦋0⦌) x))) = _
  rw [hx, uncurry_natural_left, arrowFamily, uncurry_curry, cylinderEdge, ← Category.assoc,
    ← Category.assoc]
  congr 2

private theorem isIso_mk'_iff {x y : E _⦋0⦌} (e : E.Edge x y) :
    IsIso (HomotopyCategory.homMk (Edge.mk' e.edge)) ↔ IsIso (HomotopyCategory.homMk e) := by
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  exact ⟨fun ⟨a⟩ ↦ ⟨a.ofEq rfl⟩, fun ⟨a⟩ ↦ ⟨a.ofEq rfl⟩⟩

omit [P.Quasicategory] in
private theorem isIsoAt_iff (H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E) (x : P _⦋0⦌) :
    IsIsoAt H x ↔
      IsIso (HomotopyCategory.homMk (arrowVertexEdge ((arrowFamily H).app (op ⦋0⦌) x))) := by
  rw [← isIso_mk'_iff, arrowFamily_edge]
  rfl

omit [P.Quasicategory] in
/-- If both ends of a transformation carry a cone to a colimit cone and the transformation is an
equivalence on the base, then it is an equivalence at the apex. -/
theorem isIsoAt_colimitConeApex {H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E} {K : SSet.{v}}
    {q : simplicialRightCone K ⟶ P} (h₀ : IsColimitDiagram (q ≫ ι₀ ≫ H))
    (h₁ : IsColimitDiagram (q ≫ ι₁ ≫ H))
    (h : ∀ k, IsIsoAt H ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsIsoAt H (colimitConeApex q) := by
  have hq : (arrowFamily H).app (op ⦋0⦌) (colimitConeApex q) =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q ≫ arrowFamily H) := by
    rw [← Category.assoc]
    exact (SSet.yonedaEquiv_comp _ _).symm
  rw [isIsoAt_iff, hq]
  refine isIso_apex_of_isColimitDiagram (q ≫ arrowFamily H) ?_ ?_ fun k ↦ (isIsoAt_iff H _).1 (h k)
  · rw [Category.assoc, arrowFamily_endpoint]
    exact h₀
  · rw [Category.assoc, arrowFamily_endpoint]
    exact h₁

omit [P.Quasicategory] in
/-- The ends of a transformation which is an equivalence at every object are homotopic. -/
theorem areHomotopic_of_forall_isIsoAt {H : P ⊗ (Δ[1] : SSet.{v}) ⟶ E}
    (h : ∀ x, IsIsoAt H x) : AreHomotopic (ι₀ ≫ H) (ι₁ ≫ H) :=
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (functionSpaceIsoClass_eq_of_cylinder H
    fun x ↦ (isIso_homMk_iff_nonempty_invStruct _).1 (h x))

/-- Two left Kan extensions along a fully faithful map `j` with homotopic restrictions along `j`
are homotopic. -/
theorem areHomotopic_of_leftKan (hj : categoricalEquivalences (toFullVertexImage j)) {G h : P ⟶ E}
    (hG : ∀ x : P _⦋0⦌, IsColimitDiagram
      (linkEvaluation j (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P) ≫ G))
    (hG' : ∀ x : P _⦋0⦌, IsColimitDiagram
      (linkEvaluation j (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P) ≫ h))
    (hh : AreHomotopic (j ≫ h) (j ≫ G)) : AreHomotopic G h := by
  obtain ⟨H, rfl, hH, hiso⟩ := exists_cylinder hj hG hh
  refine (areHomotopic_of_forall_isIsoAt fun x ↦ ?_).trans hH.symm
  let w : (Δ[0] : SSet.{v}) ⟶ P := SSet.const x
  have ha : colimitConeApex (linkEvaluation j w) = x := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ linkEvaluation j w) = x
    rw [linkEvaluation_inr]
    exact SSet.yonedaEquiv_const x
  rw [← ha]
  refine isIsoAt_colimitConeApex (hG x) ((isColimitDiagram_comp_iff_of_areHomotopic hH _).1
    (hG' x)) fun k ↦ ?_
  have hb : simplicialRightConeDiagram.app _ ≫ linkEvaluation j w = linkProjection j w ≫ j :=
    linkEvaluation_inl j w
  rw [hb]
  exact hiso _

end LeftKanExtensionComparison

open LeftKanExtensionComparison

/-- The quasicategory `P` is generated by the image of `j` under colimits with shapes in `𝒦`:
every full subcategory of `P` which contains the image of `j` and is stable under these colimits
is all of `P`. -/
@[expose] def IsGeneratedUnderColimits (𝒦 : ObjectProperty SSet.{v}) {S P : SSet.{v}} (j : S ⟶ P) :
    Prop :=
  ∀ T : ObjectProperty P.HomotopyCategory,
    (∀ s, T (HomotopyCategory.mk (j.app (op ⦋0⦌) s))) →
      (∀ K, 𝒦 K → ∀ q : simplicialRightCone K ⟶ P, IsColimitDiagram q →
        (∀ k, T (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
            T (HomotopyCategory.mk (colimitConeApex q))) → ∀ x, T x

/-- **Uniqueness of colimit-preserving extensions.** Let `P` be generated by a fully faithful map
`j` under colimits with shapes in `𝒦`. Let `G` and `h` preserve these colimits and agree on the
source of `j`. If `G` is a left Kan extension along `j`, then `G` and `h` are homotopic. -/
theorem IsGeneratedUnderColimits.areHomotopic {𝒦 : ObjectProperty SSet.{v}} {S P E : SSet.{v}}
    [P.Quasicategory] [E.Quasicategory] {j : S ⟶ P} (hgen : IsGeneratedUnderColimits 𝒦 j)
    (hj : categoricalEquivalences (toFullVertexImage j)) {G h : P ⟶ E}
    (hG : ∀ x : P _⦋0⦌, IsColimitDiagram
      (linkEvaluation j (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P) ≫ G))
    (hGp : PreservesColimitsIndexedBy 𝒦 G) (hhp : PreservesColimitsIndexedBy 𝒦 h)
    (hh : AreHomotopic (j ≫ h) (j ≫ G)) : AreHomotopic G h := by
  obtain ⟨H, rfl, hH, hiso⟩ := exists_cylinder hj hG hh
  refine (areHomotopic_of_forall_isIsoAt fun x ↦ ?_).trans hH.symm
  exact hgen (fun x ↦ IsIsoAt H (HomotopyCategory.objEquiv x)) hiso (fun K hK q hq hk ↦
    isIsoAt_colimitConeApex (hGp hK q hq)
      ((isColimitDiagram_comp_iff_of_areHomotopic hH _).1 (hhp hK q hq)) hk) (HomotopyCategory.mk x)

end

end HigherToposTheory
