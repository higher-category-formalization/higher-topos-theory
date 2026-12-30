module

public import HigherToposTheory.Chapter2.FiberFinalSubcomplex
public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
public import HigherToposTheory.Chapter5.SectionsOverFinitePosets
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity

/-!
# Slices of diagram categories over a finite poset

Let `J : C ⟶ X` be a map of quasicategories, `A` a finite poset and `G : N(A) ⟶ X` a diagram.
Suppose that for each `a` the slice `C ×_X X_{/G a}` is `κ`-filtered. We prove

* `isKappaFiltered_link_diagrams`: the slice of `Fun(N(A), C) ⟶ Fun(N(A), X)` over `G` is
  `κ`-filtered.
* `isColimitDiagram_linkEvaluation_diagrams`: if moreover every `G a` is the colimit of its slice,
  then `G` is the colimit of the slice of the diagram category.

The slices over the values of `G` are, up to equivalence, the fibres of the cocartesian fibration
over `X` whose objects are arrows `J c ⟶ x`, with projection `x`. The slice over `G` is equivalent
to its space of sections over `G`, so the claims follow from the results on such sections.

This is the part of the proof of HTT Proposition 5.3.5.15 which shows that diagrams of Ind-objects
are filtered colimits of diagrams, for an arbitrary map `J`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint sectionSpace functionSpaceDiagramPoint
    sectionSpaceHomEquiv IsKappaSmall)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

open PointwiseKanExtension

noncomputable section

/-! ### Arrows of a functor category -/

section Swap

variable (B X : SSet.{u})

private abbrev swapFactors (U : SSet.{u}) : B ⊗ ((Δ[1] : SSet.{u}) ⊗ U) ⟶ Δ[1] ⊗ (B ⊗ U) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

private abbrev swapFactors' (U : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ (B ⊗ U) ⟶ B ⊗ (Δ[1] ⊗ U) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- A `B`-indexed family of arrows as an arrow of `B`-indexed families. -/
private def diagramOfArrows : (ihom B).obj ((ihom Δ[1]).obj X) ⟶ (ihom Δ[1]).obj ((ihom B).obj X) :=
  curry (curry (swapFactors B _ ≫ uncurry (uncurry (𝟙 _))))

private def arrowsOfDiagram : (ihom Δ[1]).obj ((ihom B).obj X) ⟶ (ihom B).obj ((ihom Δ[1]).obj X) :=
  curry (curry (swapFactors' B _ ≫ uncurry (uncurry (𝟙 _))))

private def arrowDiagramIso :
    (ihom B).obj ((ihom Δ[1]).obj X) ≅ (ihom Δ[1]).obj ((ihom B).obj X) where
  hom := diagramOfArrows B X
  inv := arrowsOfDiagram B X
  hom_inv_id := by
    apply uncurry_injective
    apply uncurry_injective
    rw [arrowsOfDiagram, ← curry_natural_left, uncurry_curry, ← curry_natural_left, uncurry_curry]
    have h : (Δ[1] : SSet.{u}) ◁ B ◁ diagramOfArrows B X ≫ swapFactors' B _ =
      swapFactors' B _ ≫ B ◁ Δ[1] ◁ diagramOfArrows B X := rfl
    rw [reassoc_of% h, ← uncurry_natural_left, ← uncurry_natural_left, Category.comp_id,
      diagramOfArrows, uncurry_curry, uncurry_curry]
    exact (Category.assoc _ _ _).symm.trans (Category.id_comp _)
  inv_hom_id := by
    apply uncurry_injective
    apply uncurry_injective
    rw [diagramOfArrows, ← curry_natural_left, uncurry_curry, ← curry_natural_left, uncurry_curry]
    have h : B ◁ (Δ[1] : SSet.{u}) ◁ arrowsOfDiagram B X ≫ swapFactors B _ =
      swapFactors B _ ≫ Δ[1] ◁ B ◁ arrowsOfDiagram B X := rfl
    rw [reassoc_of% h, ← uncurry_natural_left, ← uncurry_natural_left, Category.comp_id,
      arrowsOfDiagram, uncurry_curry, uncurry_curry]
    exact (Category.assoc _ _ _).symm.trans (Category.id_comp _)

@[reassoc]
private theorem diagramOfArrows_endpoint (i : Fin 2) :
    diagramOfArrows B X ≫ arrowEndpoint _ i = (ihom B).map (arrowEndpoint X i) := by
  apply uncurry_injective
  rw [diagramOfArrows, curry_arrowEndpoint, ← curry_natural_left, uncurry_curry,
    ← Category.id_comp ((ihom B).map _), uncurry_natural_right,
    ← curry_uncurry (uncurry (𝟙 ((ihom B).obj ((ihom Δ[1]).obj X)))), curry_arrowEndpoint,
    uncurry_curry]
  rfl

@[reassoc]
private theorem diagramOfArrows_eval (b : B _⦋0⦌) :
    diagramOfArrows B X ≫ (ihom Δ[1]).map (evalAtVertex b X) = evalAtVertex b _ := by
  apply uncurry_injective
  rw [uncurry_natural_right, diagramOfArrows, uncurry_curry, comp_evalAtVertex, uncurry_curry,
    ← Category.id_comp (evalAtVertex b _), comp_evalAtVertex, uncurry_natural_left]
  rfl

end Swap

/-! ### Slices and arrows with fixed target -/

section Naturality

variable {X Y : SSet.{u}} (f : X ⟶ Y) {σ : (Δ[0] : SSet) ⟶ X} {τ : (Δ[0] : SSet) ⟶ Y}

private theorem uncurry_overcategoryToFixedTargetArrowFiber {T : SSet.{u}}
    (g : T ⟶ simplicialOvercategory σ) :
    uncurry (g ≫ overcategoryToFixedTargetArrowFiber σ ≫ pullback.fst _ _) =
      lift (lift (snd (Δ[1] : SSet.{u}) T) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) T) ≫ fatJoinCylinder T Δ[0] ≫ fatJoinComparison T Δ[0] ≫
          (simplicialOvercategoryHomEquiv σ T g).val := by
  rw [← fatOvercategoryHomEquiv_comparison, ← fatOvercategoryFixedTargetIso_hom_fst]
  dsimp only [overcategoryToFixedTargetArrowFiber]
  simp only [Category.assoc]

private theorem overcategoryMap_toFixedTargetArrowFiber (h : σ ≫ f = τ) :
    overcategoryMap f h ≫ overcategoryToFixedTargetArrowFiber τ ≫ pullback.fst _ _ =
      overcategoryToFixedTargetArrowFiber σ ≫ pullback.fst _ _ ≫ (ihom Δ[1]).map f := by
  apply uncurry_injective
  rw [uncurry_overcategoryToFixedTargetArrowFiber]
  have h₁ := simplicialOvercategoryHomEquiv_change σ (𝟙 Δ[0]) f ((Category.id_comp _).trans h) (𝟙 _)
  rw [Category.id_comp, ← Category.assoc (overcategoryToFixedTargetArrowFiber σ),
    ← Category.id_comp (overcategoryToFixedTargetArrowFiber σ), Category.assoc (𝟙 _)] at *
  rw [uncurry_natural_right, uncurry_overcategoryToFixedTargetArrowFiber, h₁]
  have h₂ : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory σ) ×ₘ 𝟙 Δ[0]) = 𝟙 _ :=
    simplicialJoinBifunctor.map_id (_, _)
  rw [reassoc_of% h₂]
  simp only [Category.assoc]

end Naturality

/-! ### Links and sections -/

section Links

variable {C X : SSet.{u}} (J : C ⟶ X)

/-- Triples `(c, x, J c ⟶ x)`. -/
abbrev arrowsFrom : SSet.{u} := pullback (arrowEndpoint X 0) J

/-- The target of an arrow whose source lies over the given diagram. -/
abbrev arrowsFromTarget : arrowsFrom J ⟶ X := pullback.fst _ _ ≫ arrowEndpoint X 1

private theorem isCocartesianFibration_arrowsFromTarget [C.Quasicategory] [X.Quasicategory] :
    IsCocartesianFibration (arrowsFromTarget J) := by
  let q : arrowsFrom J ⟶ X ⊗ C := lift (arrowsFromTarget J) (pullback.snd _ _)
  have comm : pullback.fst (arrowEndpoint X 0) J ≫ lift (arrowEndpoint X 1) (arrowEndpoint X 0) =
      q ≫ X ◁ J := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        pullback.condition]
  have h : IsPullback (pullback.fst (arrowEndpoint X 0) J) q
      (lift (arrowEndpoint X 1) (arrowEndpoint X 0)) (𝟙 X ⊗ₘ J) := by
    rw [id_tensorHom]
    refine IsPullback.of_isLimit' ⟨comm⟩ (PullbackCone.IsLimit.mk comm
      (fun s ↦ pullback.lift s.fst (s.snd ≫ snd X C) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m hm₁ hm₂ ↦ ?_))
    · have h := congrArg (· ≫ snd X X) s.condition
      simpa only [Category.assoc, lift_snd, whiskerLeft_snd] using h
    · exact pullback.lift_fst _ _ _
    · apply CartesianMonoidalCategory.hom_ext
      · have h := congrArg (· ≫ fst X X) s.condition
        simpa only [q, Category.assoc, lift_fst, whiskerLeft_fst, pullback.lift_fst_assoc] using h
      · simp only [q, Category.assoc, lift_snd, pullback.lift_snd]
    · apply pullback.hom_ext
      · rw [hm₁, pullback.lift_fst]
      · rw [pullback.lift_snd, ← hm₂, Category.assoc, lift_snd]
  have hq : IsBifibration q := (isBifibration_arrowEndpoint X).of_isPullback h
  have := hq.isCocartesianFibration_fst
  rwa [lift_fst] at this

private abbrev fiberSource {Y : SSet.{u}} (y : (Δ[0] : SSet) ⟶ Y) : fixedTargetArrowFiber y ⟶ Y :=
  pullback.fst _ _ ≫ arrowEndpoint Y 0

private theorem isPullback_paste {W W' Y C' Q F E T : SSet.{u}} {e₀ e₁ : W ⟶ Y} {e₀' e₁' : W' ⟶ Y}
    {θ : W ⟶ W'} [IsIso θ] (h₀ : θ ≫ e₀' = e₀) (h₁ : θ ≫ e₁' = e₁) {J' : C' ⟶ Y} {a : Q ⟶ W}
    {c : Q ⟶ C'} (H₁ : IsPullback a c e₀ J') {y : T ⟶ Y} {f : F ⟶ Q} {t : F ⟶ T}
    (H₂ : IsPullback f t (a ≫ e₁) y) {f' : E ⟶ W'} {t' : E ⟶ T} (H₃ : IsPullback f' t' e₁' y)
    {m : F ⟶ E} (hm : m ≫ f' = f ≫ a ≫ θ) (hm' : m ≫ t' = t) :
    IsPullback m (f ≫ c) (f' ≫ e₀') J' := by
  have H₁' : IsPullback (a ≫ θ) c e₀' J' :=
    H₁.of_iso (Iso.refl _) (asIso θ) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [h₀])
      (by simp)
  refine IsPullback.paste_vert (IsPullback.of_right ?_ hm H₃.flip) H₁'
  rw [hm', Category.assoc, h₁]
  exact H₂.flip

/-- The fibre of `arrowsFromTarget J` over a point. -/
private theorem isPullback_fiber (x : (Δ[0] : SSet) ⟶ X) :
    IsPullback (pullback.map (arrowsFromTarget J) x (arrowEndpoint X 1) x (pullback.fst _ _) (𝟙 _)
        (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
      (pullback.fst _ _ ≫ pullback.snd _ _) (fiberSource x) J :=
  isPullback_paste (θ := 𝟙 _) (Category.id_comp _) (Category.id_comp _)
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    ((pullback.lift_fst _ _ _).trans (by rw [Category.comp_id]))
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

private theorem isPullback_sections {B : SSet.{u}} (G : B ⟶ X) :
    IsPullback (pullback.map ((ihom B).map (arrowsFromTarget J)) (functionSpaceDiagramPoint G)
        (arrowEndpoint _ 1) (functionSpaceDiagramPoint G)
        ((ihom B).map (pullback.fst _ _) ≫ diagramOfArrows B X) (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id, Category.assoc, diagramOfArrows_endpoint, ← Functor.map_comp])
        ((Category.comp_id _).trans (Category.id_comp _).symm))
      (pullback.fst _ _ ≫ (ihom B).map (pullback.snd _ _))
      (fiberSource (functionSpaceDiagramPoint G)) ((ihom B).map J) := by
  have : IsIso (diagramOfArrows B X) := (arrowDiagramIso B X).isIso_hom
  refine isPullback_paste (θ := diagramOfArrows B X) (diagramOfArrows_endpoint B X 0)
    (diagramOfArrows_endpoint B X 1)
    ((ihom B).map_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 0) J)) ?_
    (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
  rw [← Functor.map_comp]
  exact IsPullback.of_hasPullback _ _

private theorem isRightFibration_fiberSource {Y : SSet.{u}} [Y.Quasicategory]
    (y : (Δ[0] : SSet) ⟶ Y) : IsRightFibration (fiberSource y) := by
  have h : (fatOvercategoryFixedTargetIso y).inv ≫ fatOvercategoryProjection y = fiberSource y := by
    rw [Iso.inv_comp_eq, fatOvercategoryFixedTargetIso_hom_source]
  rw [isRightFibration_iff_rightFibrations, ← h]
  exact MorphismProperty.RespectsIso.precomp _ _ _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection y))

private theorem categoricalEquivalences_link {C' Y P : SSet.{u}} [C'.Quasicategory]
    [Y.Quasicategory] {J : C' ⟶ Y} {y : (Δ[0] : SSet) ⟶ Y} {f : P ⟶ fixedTargetArrowFiber y}
    {g : P ⟶ C'} (h : IsPullback f g (fiberSource y) J) :
    SSet.categoricalEquivalences (h.lift (pullback.fst _ _ ≫ overcategoryToFixedTargetArrowFiber y)
      (linkProjection J y) (by
        rw [Category.assoc, overcategoryToFixedTargetArrowFiber_source, pullback.condition])) := by
  refine categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _).flip h.flip
    (quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_simplicialOvercategoryProjection y))
    (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_fiberSource y))
    (r := 𝟙 _) (p := 𝟙 _) (q := overcategoryToFixedTargetArrowFiber y) ?_ ?_
    (SSet.categoricalEquivalences.of_isIso _) (SSet.categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber y) ?_ ?_
  · rw [Category.comp_id, Category.id_comp]
  · rw [Category.comp_id, overcategoryToFixedTargetArrowFiber_source]
  · rw [h.lift_snd, Category.comp_id]
  · rw [h.lift_fst]

private theorem quasicategory_relativeLink {C' Y : SSet.{u}} [C'.Quasicategory] [Y.Quasicategory]
    (J : C' ⟶ Y) (y : (Δ[0] : SSet) ⟶ Y) : (relativeLink J y).Quasicategory := by
  have h : LeanFormalizations.Quasicategories.rightFibrations (linkProjection J y) :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _) ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection y))
  let : InnerFibration (linkProjection J y) := (innerFibration_iff _).2
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ h)
  exact quasicategory_of_innerFibration (linkProjection J y)

private theorem isCofinal_mapLink {C' X' P P' : SSet.{u}} [C.Quasicategory] [X.Quasicategory]
    [C'.Quasicategory] [X'.Quasicategory] {J : C ⟶ X} {J' : C' ⟶ X'} (f : X' ⟶ X) (g : C' ⟶ C)
    (w : J' ≫ f = g ≫ J) {σ : (Δ[0] : SSet) ⟶ X'} {x : (Δ[0] : SSet) ⟶ X} (h : σ ≫ f = x)
    {α : P ⟶ fixedTargetArrowFiber x} {γ : P ⟶ C} (hP : IsPullback α γ (fiberSource x) J)
    {α' : P' ⟶ fixedTargetArrowFiber σ} {γ' : P' ⟶ C'} (hP' : IsPullback α' γ' (fiberSource σ) J')
    {ε : P' ⟶ P} (hε : IsCofinal ε)
    (h₁ : ε ≫ α ≫ pullback.fst _ _ = α' ≫ pullback.fst _ _ ≫ (ihom Δ[1]).map f)
    (h₂ : ε ≫ γ = γ' ≫ g) : IsCofinal (mapLink f g w h) := by
  refine (isCofinal_comp_iff_of_isCategoricalEquivalence _
    (.of_categoricalEquivalences _ (categoricalEquivalences_link hP))).1 ?_
  refine cast (congrArg IsCofinal ?_) ((isCofinal_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences_link hP'))).comp hε)
  apply hP.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, h₁]
      rw [hP'.lift_fst_assoc, hP.lift_fst_assoc, Category.assoc, Category.assoc,
        ← overcategoryMap_toFixedTargetArrowFiber f h]
      exact (mapLink_fst_assoc f g w h _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, h₂, hP'.lift_snd_assoc, Category.assoc, hP.lift_snd]
    exact (pullback.lift_snd _ _ _).symm

variable [C.Quasicategory] [X.Quasicategory]

private instance : InnerFibration (arrowsFromTarget J) :=
  (innerFibration_iff _).2 ((isCocartesianFibration_iff_shared _).1
    (isCocartesianFibration_arrowsFromTarget J)).1

private theorem quasicategory_fiber (x : (Δ[0] : SSet) ⟶ X) :
    (pullback (arrowsFromTarget J) x).Quasicategory :=
  quasicategory_of_innerFibration (pullback.snd (arrowsFromTarget J) x)

section

variable {B : SSet.{u}} (G : B ⟶ X) (b : B _⦋0⦌) {x : (Δ[0] : SSet) ⟶ X} (hx : SSet.const b ≫ G = x)

/-- Evaluation of the slice of a diagram category at a vertex. -/
private def linkEval : relativeLink ((ihom B).map J) (functionSpaceDiagramPoint G) ⟶
    relativeLink J x :=
  mapLink (evalAtVertex b X) (evalAtVertex b C) (ihom_map_comp_evalAtVertex b J)
    ((functionSpaceDiagramPoint_comp_evalAtVertex G b).trans hx)

omit [C.Quasicategory] [X.Quasicategory] in
private theorem linkEvaluation_linkEval :
    simplicialJoinBifunctor.map (linkEval J G b hx ×ₘ 𝟙 Δ[0]) ≫ linkEvaluation J x =
      linkEvaluation ((ihom B).map J) (functionSpaceDiagramPoint G) ≫ evalAtVertex b X :=
  linkEvaluation_mapLink _ _ _ _

private theorem isCofinal_linkEval (h : IsCofinal (sectionSpaceEval (arrowsFromTarget J) G b hx)) :
    IsCofinal (linkEval J G b hx) := by
  have : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom B).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine isCofinal_mapLink _ _ _ _ (isPullback_fiber J x) (isPullback_sections J G) h ?_ ?_
  · simp only [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    rw [sectionSpaceEval_fst_assoc, diagramOfArrows_eval, ihom_map_comp_evalAtVertex]
  · rw [sectionSpaceEval_fst_assoc, Category.assoc, ihom_map_comp_evalAtVertex]

end

variable {A : Type u} [PartialOrder A] [Finite A]
  {κ : Cardinal.{v}} (hκ : κ.IsRegular) (G : nerve A ⟶ X)
  (hfilt : ∀ a, IsKappaFiltered (relativeLink J (nervePoint a ≫ G)) κ)

omit [Finite A] in
include hfilt in
private theorem isKappaFiltered_fiber (a : A) :
    IsKappaFiltered (pullback (arrowsFromTarget J) (nervePoint a ≫ G)) κ := by
  have := quasicategory_relativeLink J (nervePoint a ≫ G)
  have := quasicategory_fiber J (nervePoint a ≫ G)
  exact (isKappaFiltered_iff_of_categoricalEquivalence
    (categoricalEquivalences_link (isPullback_fiber J (nervePoint a ≫ G)))).1 (hfilt a)

include hκ hfilt

/-- Diagrams on a finite poset: if the slices `C ×_X X_{/G a}` are `κ`-filtered for all `a`, then so
is the slice of the diagram category over `G`. -/
theorem isKappaFiltered_link_diagrams :
    IsKappaFiltered (relativeLink ((ihom (nerve A)).map J) (functionSpaceDiagramPoint G)) κ := by
  let p := arrowsFromTarget J
  have hp := isCocartesianFibration_arrowsFromTarget J
  have : ((ihom (nerve A)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have := quasicategory_relativeLink ((ihom (nerve A)).map J) (functionSpaceDiagramPoint G)
  have := quasicategory_sectionSpace_of_innerFibration (arrowsFromTarget J) G
  refine (isKappaFiltered_iff_of_categoricalEquivalence
    (categoricalEquivalences_link (isPullback_sections J G))).2 ?_
  exact isKappaFiltered_sectionSpace_nerve hp hκ G (isKappaFiltered_fiber J G hfilt)

private theorem isCofinal_linkEval_nerve (a : A) :
    IsCofinal (linkEval J G (ComposableArrows.mk₀ a) (x := nervePoint a ≫ G) rfl) :=
  isCofinal_linkEval J G _ rfl (isCofinal_sectionSpaceEval_nerve
    (isCocartesianFibration_arrowsFromTarget J) hκ G (isKappaFiltered_fiber J G hfilt) a)

/-- Diagrams on a finite poset: if every value `G a` is the colimit of its `κ`-filtered slice
`C ×_X X_{/G a}`, then `G` is the colimit of the slice of the diagram category over `G`. -/
theorem isColimitDiagram_linkEvaluation_diagrams
    (hcol : ∀ a, IsColimitDiagram (linkEvaluation J (nervePoint a ≫ G))) :
    IsColimitDiagram
      (linkEvaluation ((ihom (nerve A)).map J) (functionSpaceDiagramPoint G)) := by
  have h (b : (nerve A) _⦋0⦌) : IsColimitDiagram
      (linkEvaluation ((ihom (nerve A)).map J) (functionSpaceDiagramPoint G) ≫
        evalAtVertex b X) := by
    obtain ⟨a, rfl⟩ : ∃ a, ComposableArrows.mk₀ a = b := ⟨b.obj 0, ComposableArrows.ext₀ rfl⟩
    rw [← linkEvaluation_linkEval J G (ComposableArrows.mk₀ a) (x := nervePoint a ≫ G) rfl]
    exact (isColimitDiagram_restrict_iff (isCofinal_linkEval_nerve J hκ G hfilt a) _).1 (hcol a)
  exact (isColimitDiagram_functorSimplicialSet_iff _ fun b ↦ ⟨_, rfl, h b⟩).2 h

end Links

/-- Compare the thin point right comma with the fixed-target fiber of the arrow family. -/
def relativeLinkToArrowsFromFiber {C D : SSet.{v}} (F : C ⟶ D)
    (y : (Δ[0] : SSet.{v}) ⟶ D) : relativeLink F y ⟶ pullback (arrowsFromTarget F) y :=
  (isPullback_fiber F y).lift (pullback.fst _ _ ≫ overcategoryToFixedTargetArrowFiber y)
    (linkProjection F y) (by
      rw [Category.assoc, overcategoryToFixedTargetArrowFiber_source, pullback.condition])

theorem relativeLinkToArrowsFromFiber_source {C D : SSet.{v}} (F : C ⟶ D)
    (y : (Δ[0] : SSet.{v}) ⟶ D) :
    relativeLinkToArrowsFromFiber F y ≫ pullback.fst (arrowsFromTarget F) y ≫
      pullback.snd (arrowEndpoint D 0) F = linkProjection F y :=
  (isPullback_fiber F y).lift_snd _ _ _

theorem relativeLinkToArrowsFromFiber_arrow {C D : SSet.{v}} (F : C ⟶ D)
    (y : (Δ[0] : SSet.{v}) ⟶ D) :
    relativeLinkToArrowsFromFiber F y ≫ pullback.fst (arrowsFromTarget F) y ≫
      pullback.fst (arrowEndpoint D 0) F =
    pullback.fst (simplicialOvercategoryProjection y) F ≫
      overcategoryToFixedTargetArrowFiber y ≫ pullback.fst (arrowEndpoint D 1) y := by
  have h := congrArg (· ≫ pullback.fst (arrowEndpoint D 1) y)
    ((isPullback_fiber F y).lift_fst (pullback.fst _ _ ≫ overcategoryToFixedTargetArrowFiber y)
      (linkProjection F y) (by
        rw [Category.assoc, overcategoryToFixedTargetArrowFiber_source, pullback.condition]))
  simpa only [relativeLinkToArrowsFromFiber, Category.assoc, pullback.map, pullback.lift_fst,
    Category.comp_id] using h

private theorem isFinal_relativeLinkToArrowsFromFiber
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (y : (Δ[0] : SSet.{v}) ⟶ D) {a : (relativeLink F y) _⦋0⦌} (ha : IsFinal _ a) :
    IsFinal _ ((relativeLinkToArrowsFromFiber F y).app (op ⦋0⦌) a) := by
  let f := relativeLinkToArrowsFromFiber F y
  have hf : categoricalEquivalences f := categoricalEquivalences_link (isPullback_fiber F y)
  let : (relativeLink F y).Quasicategory := quasicategory_relativeLink F y
  let : (pullback (arrowsFromTarget F) y).Quasicategory := quasicategory_fiber F y
  rw [← SimplicialMap.isHFinal_iff_isFinal]
  exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf) a).2
      ((SimplicialMap.isHFinal_iff_isFinal a).2 ha)

/-- The thin and arrow models have the same final stage vertex when the point comparison
is surjective on vertices. -/
theorem exists_finalRelativeLink_preimage {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (y : D _⦋0⦌)
    (hsurj : Function.Surjective ((overcategoryToFixedTargetArrowFiber (SSet.const y)).app (op ⦋0⦌)))
    (w : (arrowsFrom F) _⦋0⦌) (hw : (arrowsFromTarget F).app (op ⦋0⦌) w = y)
    (h : IsFiberFinal (arrowsFromTarget F) w) :
    ∃ z : (relativeLink F (SSet.const y : Δ[0] ⟶ D)) _⦋0⦌, IsFinal _ z ∧
      (relativeLinkToArrowsFromFiber F (SSet.const y)).app (op ⦋0⦌) z =
        strictFiberVertex (arrowsFromTarget F) w hw := by
  let b : (Δ[0] : SSet.{v}) ⟶ D := SSet.const y
  let p := arrowsFromTarget F
  let u := strictFiberVertex p w hw
  let Q := (Δ[0] : SSet.{v})
  let a : Q ⟶ pullback p b := SSet.const u
  let square := isPullback_fiber F b
  let s := overcategoryToFixedTargetArrowFiber b
  let k := a ≫ pullback.map p b (arrowEndpoint D 1) b (pullback.fst _ _) (𝟙 _)
      (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨m, hm⟩ := hsurj (SSet.yonedaEquiv k)
  have hm' : (SSet.const m : Q ⟶ simplicialOvercategory b) ≫ s = k := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact hm
  let c := a ≫ pullback.fst p b ≫ pullback.snd (arrowEndpoint D 0) F
  have hmc : (SSet.const m : Q ⟶ simplicialOvercategory b) ≫ simplicialOvercategoryProjection b = c ≫ F := by
    rw [← overcategoryToFixedTargetArrowFiber_source b, ← Category.assoc, hm']
    dsimp only [k, c]
    rw [Category.assoc, Category.assoc]
    exact congrArg (a ≫ ·) square.w
  let t := pullback.lift (SSet.const m : Q ⟶ simplicialOvercategory b) c hmc
  have ht : t ≫ relativeLinkToArrowsFromFiber F b = a := by
    apply square.hom_ext
    · rw [Category.assoc, relativeLinkToArrowsFromFiber, square.lift_fst, ← Category.assoc,
        pullback.lift_fst, hm']
    · rw [Category.assoc, relativeLinkToArrowsFromFiber, square.lift_snd, pullback.lift_snd]
  let z := SSet.yonedaEquiv t
  have hz : (relativeLinkToArrowsFromFiber F b).app (op ⦋0⦌) z = u := by
    simpa only [a, z, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv ht
  have hE : categoricalEquivalences (relativeLinkToArrowsFromFiber F b) := categoricalEquivalences_link square
  let : (relativeLink F b).Quasicategory := quasicategory_relativeLink F b
  let : (pullback p b).Quasicategory := quasicategory_fiber F b
  have hu : IsFinal _ u := (isFiberFinal_iff p hw).1 h
  refine ⟨z, ?_, hz⟩
  rw [← SimplicialMap.isHFinal_iff_isFinal]
  apply (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hE) z).1
  rw [hz, SimplicialMap.isHFinal_iff_isFinal]
  exact hu


/-- The source of a fiber-final arrow is equivalent to the source of any final vertex of the
corresponding point right comma. -/
theorem nonempty_iso_arrowSource_of_finalRelativeLink
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {y : D _⦋0⦌} {w : (arrowsFrom F) _⦋0⦌}
    (hw : (arrowsFromTarget F).app (op ⦋0⦌) w = y)
    (h : IsFiberFinal (arrowsFromTarget F) w)
    {z : (relativeLink F (SSet.const y : Δ[0] ⟶ D)) _⦋0⦌} (hz : IsFinal _ z) :
    Nonempty (HomotopyCategory.mk ((pullback.snd (arrowEndpoint D 0) F).app (op ⦋0⦌) w) ≅
      HomotopyCategory.mk ((linkProjection F (SSet.const y)).app (op ⦋0⦌) z)) := by
  let b : (Δ[0] : SSet.{v}) ⟶ D := SSet.const y
  let q := arrowsFromTarget F
  let : (pullback q b).Quasicategory := quasicategory_fiber F b
  let a := strictFiberVertex q w hw
  let z' := (relativeLinkToArrowsFromFiber F b).app (op ⦋0⦌) z
  let s := pullback.fst q b ≫ pullback.snd (arrowEndpoint D 0) F
  have ha : IsFinal _ a := (isFiberFinal_iff q hw).1 h
  have hz' : IsFinal _ z' := isFinal_relativeLinkToArrowsFromFiber F b hz
  obtain ⟨ta⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ha).isTerminal_homotopyCategory
  obtain ⟨tz⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz').isTerminal_homotopyCategory
  have hsa : s.app (op ⦋0⦌) a = (pullback.snd (arrowEndpoint D 0) F).app (op ⦋0⦌) w :=
    congrArg (fun v ↦ (pullback.snd (arrowEndpoint D 0) F).app (op ⦋0⦌) v)
      (strictFiberVertex_fst q w hw)
  have hsz : s.app (op ⦋0⦌) z' = (linkProjection F b).app (op ⦋0⦌) z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((isPullback_fiber F b).lift_snd _ _ _) (op ⦋0⦌)) z
  exact ⟨by
    simpa only [mapHomotopyCategory_obj_mk, hsa, hsz] using
      (mapHomotopyCategory s).mapIso (ta.uniqueUpToIso tz)⟩

/-- Final vertices in the pointwise right commas of a diagram assemble into a single family
of arrows over the diagram, with a final vertex in each target fiber. -/
theorem exists_arrowFamily_of_finalRelativeLinks
    {C D A : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (J : A ⟶ D)
    (h : ∀ a : A _⦋0⦌, ∃ z : (relativeLink F
      (SSet.const (J.app (op ⦋0⦌) a) : Δ[0] ⟶ D)) _⦋0⦌, IsFinal _ z) :
    ∃ k : A ⟶ arrowsFrom F, k ≫ arrowsFromTarget F = J ∧
      ∀ a : A _⦋0⦌, IsFiberFinal (arrowsFromTarget F) (k.app (op ⦋0⦌) a) := by
  let q := arrowsFromTarget F
  let p := pullback.snd q J
  have hp := isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q J)
    (isCocartesianFibration_arrowsFromTarget F)
  have pb (a : A _⦋0⦌) : IsPullback
      (pullback.fst p (SSet.const a : Δ[0] ⟶ A) ≫ pullback.fst q J)
      (pullback.snd p (SSet.const a)) q (SSet.const (J.app (op ⦋0⦌) a)) := by
    rw [← SSet.const_comp a J]
    exact (IsPullback.of_hasPullback p (SSet.const a : Δ[0] ⟶ A)).paste_horiz
      (IsPullback.of_hasPullback q J)
  let iso (a : A _⦋0⦌) := (pb a).isoPullback
  have hFinal (a : A _⦋0⦌) : ∃ z : (pullback p (SSet.const a : Δ[0] ⟶ A)) _⦋0⦌,
      SimplicialMap.IsHFinal z := by
    obtain ⟨z, hz⟩ := h a
    have hImage := isFinal_relativeLinkToArrowsFromFiber F _ hz
    let : InnerFibration p := ⟨((isCocartesianFibration_iff_shared p).1 hp).1⟩
    let : (pullback p (SSet.const a : Δ[0] ⟶ A)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd p (SSet.const a))
    exact ⟨_, (SimplicialMap.isHFinal_iff_isFinal _).2 (hImage.map_iso (iso a).symm)⟩
  have he := hp.trivialKanFibrations_fiberFinalProjection hFinal
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations he
  let r := s ≫ (fiberFinalSubcomplex p).ι
  have hr : r ≫ p = 𝟙 A := by simpa only [r, fiberFinalProjection, Category.assoc] using hs
  let k := r ≫ pullback.fst q J
  have hk : k ≫ q = J := by
    change (r ≫ pullback.fst q J) ≫ q = J
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (r ≫ p) ≫ J = J
    rw [hr, Category.id_comp]
  refine ⟨k, hk, fun a ↦ ?_⟩
  have hra : p.app (op ⦋0⦌) (r.app (op ⦋0⦌) a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) a
  have hka : q.app (op ⦋0⦌) (k.app (op ⦋0⦌) a) = J.app (op ⦋0⦌) a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋0⦌)) a
  have hmem : IsFiberFinal p (r.app (op ⦋0⦌) a) :=
    (mem_fiberFinalSubcomplex_zero p _).1 (s.app (op ⦋0⦌) a).property
  have hf := (isFiberFinal_iff p hra).1 hmem
  apply (isFiberFinal_iff q hka).2
  have ht := hf.map_iso (iso a)
  convert ht using 1
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · simp only [yonedaEquiv_symm_comp, strictFiberVertex_fst]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change k.app (op ⦋0⦌) a = ((iso a).hom ≫ pullback.fst _ _).app (op ⦋0⦌)
      (strictFiberVertex p (r.app (op ⦋0⦌) a) hra)
    rw [(pb a).isoPullback_hom_fst]
    change k.app (op ⦋0⦌) a = (pullback.fst q J).app (op ⦋0⦌)
      ((pullback.fst p _).app (op ⦋0⦌) (strictFiberVertex p (r.app (op ⦋0⦌) a) hra))
    rw [strictFiberVertex_fst]
    rfl
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end

end HigherToposTheory
