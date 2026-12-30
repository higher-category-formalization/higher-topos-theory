module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEdgeReduction
public import HigherToposTheory.Chapter2.SimplicialSetInduction
public import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers

/-!
# Naturality of the end comparison in the indexing simplicial set

The comparison `rightTransformationsToEnd Z E` from the right mapping space of
the functor quasicategory to the literal end over the twisted arrows of `K` is
natural in `K`: restriction of diagrams along `f : K' ⟶ K` on the source agrees
with restriction of sections along the twisted arrows of `f` on the target. In
particular the property of being a simplicial homotopy equivalence for all
diagrams depends only on `K` up to isomorphism. Together with the skeletal
induction principle this reduces
[GHN, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16)
to its closure properties.

The comparison factors through the strict twisted-arrow fiber of the functor
quasicategory (`rightTransformationsToEnd_eq_comp`), and for `K = Δ[0]` the
second factor is an isomorphism, which proves the base case
`endComparisonEquivalence_stdSimplex_zero`.

Both sides of the comparison turn colimits of indexing simplicial sets into limits:
pushouts along monomorphisms into pullbacks along Kan fibrations, coproducts into
products, and sequential colimits of monomorphisms into limits of towers of Kan
fibrations, all between Kan complexes. This proves the closure properties
`EndComparisonEquivalence.of_isPushout`, `EndComparisonEquivalence.sigma` and
`EndComparisonEquivalence.colimit_nat`, and reduces GHN 5.1 to the standard simplices of
positive dimension (`endComparisonEquivalence_of_stdSimplex_succ`).
-/

public section

set_option autoImplicit false

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Postcomposition of point overcategory simplices with an ambient map. -/
def pointSliceMap {X Y : SSet.{u}} (g : X ⟶ Y) (y : X _⦋0⦌) :
    leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      leftJoinExtensions (SSet.const (g.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y) :=
  ((leftJoinExtensionsArrow (Δ[0] : SSet.{u})).map
    (Under.homMk g (SSet.const_comp _ _) :
      Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⟶
        Under.mk (SSet.const (g.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y))).left

/-- The ambient map on right mapping spaces is postcomposition in the point
overcategory. -/
theorem rightMappingSpaceMap_fst' {X Y : SSet.{u}} (g : X ⟶ Y) (x y : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pointSliceMap g y := by
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  let T := LeanFormalizations.Quasicategories.rightMappingSpace x y
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const y)
  let q : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const (g.app (op ⦋0⦌) y))
  let φ : p ⟶ q := Under.homMk g (SSet.const_comp _ _)
  apply (adj.homEquiv T q).symm.injective
  apply Under.UnderMorphism.ext
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv g x y (𝟙 T)
  rw [Category.id_comp] at h
  change ((adj.homEquiv T q).symm
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫ pullback.fst _ _)).right =
    ((adj.homEquiv T q).symm (pullback.fst _ _ ≫
      (leftJoinExtensionsArrow (Δ[0] : SSet.{u}) ⋙ Arrow.leftFunc).map φ)).right
  have k := congrArg Under.Hom.right
    (adj.homEquiv_naturality_right_symm (pullback.fst (leftJoinExtensionsProjection p.hom)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) φ)
  refine h.trans (Eq.trans ?_ k.symm)
  change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x y (𝟙 T)).val ≫ g =
    ((adj.homEquiv T p).symm (pullback.fst _ _)).right ≫ g
  rfl

/-- Collapsing point overcategory simplices to twisted arrows commutes with
postcomposition by an ambient map. -/
private theorem pointSliceMap_pointOvercategoryToTwistedArrow {X Y : SSet.{u}} (g : X ⟶ Y)
    (y : X _⦋0⦌) :
    pointSliceMap g y ≫ pointOvercategoryToTwistedArrow (g.app (op ⦋0⦌) y) =
      pointOvercategoryToTwistedArrow y ≫ twistedMap g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change collapseOvercategorySimplex d.unop ((pointSliceMap g y).app d s) =
    g.app _ (collapseOvercategorySimplex d.unop s)
  have hs : ((pointSliceMap g y).app d s).right = s.right ≫ g := rfl
  unfold collapseOvercategorySimplex pointOvercategorySimplexMap
  rw [hs]
  simp only [← Category.assoc]
  exact SSet.yonedaEquiv_comp _ _

/-- The map of twisted arrow simplicial sets induced by a map of simplicial sets. -/
def twistedArrowMap {X Y : SSet.{u}} (g : X ⟶ Y) : twistedArrow X ⟶ twistedArrow Y :=
  Functor.whiskerLeft twistedArrowOrdinal.op g

private theorem twistedMap_eq {X Y : SSet.{u}} (g : X ⟶ Y) : twistedMap g = twistedArrowMap g :=
  rfl

private theorem rightMappingSpaceMapTo_rfl {X Y : SSet.{u}} (g : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpaceMapTo g x y rfl rfl =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y := by
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  have h₁ := rightMappingSpaceMapTo_homEquiv g x y rfl rfl (𝟙 _)
  have h₂ := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv g x y (𝟙 _)
  rw [Category.id_comp] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The induced map on right mapping spaces is compatible with the twisted arrow
comparison, for any specified image vertices. -/
private theorem rightMappingSpaceMapTo_twistedArrow {X Y : SSet.{u}} (g : X ⟶ Y)
    (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌} (hx : g.app (op ⦋0⦌) x = x') (hy : g.app (op ⦋0⦌) y = y') :
    rightMappingSpaceMapTo g x y hx hy ≫ rightMappingSpaceToTwistedArrowFiber x' y' ≫
        twistedArrowFiberInclusion x' y' =
      rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y ≫
        twistedMap g := by
  subst hx hy
  rw [rightMappingSpaceToTwistedArrowFiber_inclusion, ← Category.assoc _ _ (twistedMap g),
    rightMappingSpaceToTwistedArrowFiber_inclusion, Category.assoc,
    ← pointSliceMap_pointOvercategoryToTwistedArrow, ← Category.assoc (pullback.fst _ _),
    ← rightMappingSpaceMap_fst']
  rw [rightMappingSpaceMapTo_rfl, Category.assoc]

/-- Restriction of right transformations along a map of indexing simplicial sets. -/
def rightTransformationsRestrict {K' K C : SSet.{u}} (f : K' ⟶ K) (Z E : K ⟶ C) :
    RightTransformations Z E ⟶ RightTransformations (f ≫ Z) (f ≫ E) :=
  rightMappingSpaceMapTo ((pre f).app C) _ _ (functionSpaceVertexEquiv_pre f Z)
    (functionSpaceVertexEquiv_pre f E)

private theorem transformationArrows_restrict {K' K C : SSet.{u}} (f : K' ⟶ K) (Z E : K ⟶ C) :
    rightTransformationsRestrict f Z E ≫ transformationArrows (f ≫ Z) (f ≫ E) =
      transformationArrows Z E ≫ twistedMap ((pre f).app C) := by
  unfold transformationArrows rightTransformationsRestrict
  rw [rightMappingSpaceMapTo_twistedArrow, Category.assoc]


theorem twistedArrowMap_source {X Y : SSet.{u}} (g : X ⟶ Y) :
    twistedArrowMap g ≫ twistedArrowSource Y = twistedArrowSource X ≫ g := by
  apply SSet.hom_ext
  intro d
  exact (g.naturality (AugmentedSimplexCategory.inl' d.unop d.unop).op).symm

theorem twistedArrowMap_target {X Y : SSet.{u}} (g : X ⟶ Y) :
    twistedArrowMap g ≫ twistedArrowTarget Y = twistedArrowTarget X ≫ opFunctor.map g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply SSet.opObjEquiv.injective
  exact (congrArg (fun k ↦ k a) (congrArg ConcreteCategory.hom
    (g.naturality (AugmentedSimplexCategory.inr' d.unop d.unop).op))).symm

theorem twistedArrowMap_comparisonBase {K' K C : SSet.{u}} (f : K' ⟶ K) (Z E : K ⟶ C) :
    twistedArrowMap f ≫ prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E) =
      prod.lift (twistedArrowSource K' ≫ f ≫ Z) (twistedArrowTarget K' ≫ opFunctor.map (f ≫ E)) := by
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc, twistedArrowMap_source,
      Category.assoc]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc, twistedArrowMap_target,
      Category.assoc, Functor.map_comp]

/-- Restriction of sections of the end along the twisted arrows of a map of
indexing simplicial sets. -/
def comparisonEndRestrict {K' K C : SSet.{u}} (f : K' ⟶ K) (Z E : K ⟶ C) :
    comparisonEnd Z E ⟶ comparisonEnd (f ≫ Z) (f ≫ E) :=
  sectionSpaceRestriction (twistedArrowMap f) (twistedArrowProjection C) _ ≫
    eqToHom (congrArg (sectionSpace (twistedArrowProjection C))
      (twistedArrowMap_comparisonBase f Z E))

private theorem sectionSpaceHomEquiv_restriction {A B X Y T : SSet.{u}} (i : A ⟶ B)
    (p : X ⟶ Y) (g : B ⟶ Y) (h : T ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p (i ≫ g) T (h ≫ sectionSpaceRestriction i p g)).val =
      (i ▷ T) ≫ (sectionSpaceHomEquiv p g T h).val := by
  change uncurry ((h ≫ sectionSpaceRestriction i p g) ≫ pullback.fst _ _) =
    (i ▷ T) ≫ uncurry (h ≫ pullback.fst _ _)
  rw [Category.assoc, sectionSpaceRestriction, pullback.lift_fst, ← Category.assoc,
    uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
    ← uncurry_eq]

private theorem sectionSpaceHomEquiv_eqToHom {B X Y T : SSet.{u}} (p : X ⟶ Y) {g g' : B ⟶ Y}
    (hg : g = g') (h : T ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p g' T (h ≫ eqToHom (congrArg (sectionSpace p) hg))).val =
      (sectionSpaceHomEquiv p g T h).val := by
  subst hg
  rw [eqToHom_refl, Category.comp_id]

private theorem comparisonEndRestrict_val {K' K C T : SSet.{u}} (f : K' ⟶ K) (Z E : K ⟶ C)
    (h : T ⟶ comparisonEnd Z E) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ T (h ≫ comparisonEndRestrict f Z E)).val =
      (twistedArrowMap f ▷ T) ≫ (sectionSpaceHomEquiv (twistedArrowProjection C) _ T h).val := by
  rw [comparisonEndRestrict, ← Category.assoc h,
    sectionSpaceHomEquiv_eqToHom _ (twistedArrowMap_comparisonBase f Z E),
    sectionSpaceHomEquiv_restriction]

private theorem rightTransformationsToEnd_val {K C : SSet.{u}} (Z E : K ⟶ C) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ _ (rightTransformationsToEnd Z E)).val =
      rightTransformationEndFamily Z E := by
  have h := rightTransformationEndFamily_of_test Z E (𝟙 _)
  rwa [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h

/-- **Naturality of the end comparison in the indexing simplicial set.** Restriction
of diagrams along `f : K' ⟶ K` on the right mapping space of the functor
quasicategory corresponds to restriction of sections along the twisted arrows
of `f` on the literal end. -/
theorem rightTransformationsRestrict_comp_rightTransformationsToEnd {K' K C : SSet.{u}}
    (f : K' ⟶ K) (Z E : K ⟶ C) :
    rightTransformationsRestrict f Z E ≫ rightTransformationsToEnd (f ≫ Z) (f ≫ E) =
      rightTransformationsToEnd Z E ≫ comparisonEndRestrict f Z E := by
  apply (sectionSpaceHomEquiv (twistedArrowProjection C) _ _).injective
  apply Subtype.ext
  rw [rightTransformationEndFamily_of_test, comparisonEndRestrict_val,
    rightTransformationsToEnd_val]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  have ht := congrArg (fun k ↦ k.app d z.2) (transformationArrows_restrict f Z E)
  change ((ihom.ev K').app C).app _
      (z.1, (transformationArrows (f ≫ Z) (f ≫ E)).app d
        ((rightTransformationsRestrict f Z E).app d z.2)) =
    ((ihom.ev K).app C).app _ (f.app _ z.1, (transformationArrows Z E).app d z.2)
  have ht' : (transformationArrows (f ≫ Z) (f ≫ E)).app d
      ((rightTransformationsRestrict f Z E).app d z.2) =
      ((pre f).app C).app _ ((transformationArrows Z E).app d z.2) := ht
  rw [ht']
  exact congrArg (fun k : K' ⊗ ((ihom K).obj C) ⟶ C ↦
    k.app (twistedArrowOrdinal.op.obj d) (z.1, (transformationArrows Z E).app d z.2))
    (id_tensor_pre_app_comp_ev f C)

/-! ### Invariance under isomorphisms of the indexing simplicial set -/

private theorem hasSimplicialHomotopyInverse_of_isIso_square {A B C D : SSet.{u}}
    (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D) [IsIso a] [IsIso b]
    (w : f ≫ b = a ≫ g) (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse g := by
  obtain ⟨t, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  have hg : g = inv a ≫ f ≫ b := by rw [w, IsIso.inv_hom_id_assoc]
  refine ⟨inv b ≫ t ≫ a, ?_, ?_⟩
  · obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H₁ a
    obtain ⟨L⟩ := KanHomotopyCategory.homotopy_precomp (inv a) K
    have e₁ : g ≫ inv b ≫ t ≫ a = inv a ≫ (f ≫ t) ≫ a := by
      rw [hg]; simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    have e₂ : 𝟙 C = inv a ≫ 𝟙 A ≫ a := by simp
    rw [e₁, e₂]
    exact ⟨L⟩
  · obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H₂ b
    obtain ⟨L⟩ := KanHomotopyCategory.homotopy_precomp (inv b) K
    have e₁ : (inv b ≫ t ≫ a) ≫ g = inv b ≫ (t ≫ f) ≫ b := by
      rw [hg]; simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    have e₂ : 𝟙 D = inv b ≫ 𝟙 B ≫ b := by simp
    rw [e₁, e₂]
    exact ⟨L⟩

private theorem isIso_rightMappingSpaceMapTo {X Y : SSet.{u}} (g : X ⟶ Y) [IsIso g]
    (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌} (hx : g.app (op ⦋0⦌) x = x') (hy : g.app (op ⦋0⦌) y = y') :
    IsIso (rightMappingSpaceMapTo g x y hx hy) := by
  have hinv (v : X _⦋0⦌) : (inv g).app (op ⦋0⦌) (g.app (op ⦋0⦌) v) = v :=
    congrArg (fun k : X ⟶ X ↦ k.app (op ⦋0⦌) v) (IsIso.hom_inv_id g)
  have hinv' (v : Y _⦋0⦌) : g.app (op ⦋0⦌) ((inv g).app (op ⦋0⦌) v) = v :=
    congrArg (fun k : Y ⟶ Y ↦ k.app (op ⦋0⦌) v) (IsIso.inv_hom_id g)
  have hx' : (inv g).app (op ⦋0⦌) x' = x := by rw [← hx, hinv]
  have hy' : (inv g).app (op ⦋0⦌) y' = y := by rw [← hy, hinv]
  refine ⟨rightMappingSpaceMapTo (inv g) x' y' hx' hy', ?_, ?_⟩
  · apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    rw [rightMappingSpaceMapTo_homEquiv, ← Category.id_comp (rightMappingSpaceMapTo g x y hx hy),
      rightMappingSpaceMapTo_homEquiv, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x' y').injective
    apply Subtype.ext
    rw [rightMappingSpaceMapTo_homEquiv,
      ← Category.id_comp (rightMappingSpaceMapTo (inv g) x' y' hx' hy'),
      rightMappingSpaceMapTo_homEquiv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

instance {K' K C : SSet.{u}} (f : K' ⟶ K) [IsIso f] (Z E : K ⟶ C) :
    IsIso (rightTransformationsRestrict f Z E) := by
  have : IsIso ((pre f).app C) :=
    ⟨(pre (inv f)).app C, by
      rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]⟩
  exact isIso_rightMappingSpaceMapTo _ _ _ _ _

instance {X Y : SSet.{u}} (g : X ⟶ Y) [IsIso g] : IsIso (twistedArrowMap g) := by
  unfold twistedArrowMap
  infer_instance

instance {K' K C : SSet.{u}} (f : K' ⟶ K) [IsIso f] (Z E : K ⟶ C) :
    IsIso (comparisonEndRestrict f Z E) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := sectionSpaceHomEquiv (twistedArrowProjection C)
    (prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E)) T
  let e' := sectionSpaceHomEquiv (twistedArrowProjection C)
    (prod.lift (twistedArrowSource K' ≫ f ≫ Z) (twistedArrowTarget K' ≫ opFunctor.map (f ≫ E))) T
  constructor
  · intro a b hab
    apply e.injective
    apply Subtype.ext
    have h := congrArg (fun k ↦ (e' k).val) hab
    simp only [e', comparisonEndRestrict_val] at h
    exact (cancel_epi _).1 h
  · intro c
    refine ⟨e.symm ⟨inv (twistedArrowMap f ▷ T) ≫ (e' c).val, ?_⟩, ?_⟩
    · rw [Category.assoc, (e' c).property, ← twistedArrowMap_comparisonBase, ← Category.assoc,
        ← Category.assoc, Category.assoc (inv _), ← whiskerRight_fst, IsIso.inv_hom_id_assoc]
    · apply e'.injective
      apply Subtype.ext
      change (e' (_ ≫ comparisonEndRestrict f Z E)).val = _
      rw [comparisonEndRestrict_val, Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]

/-- The end comparison is a simplicial homotopy equivalence for all diagrams
indexed by `K` in all quasicategories. This is
[GHN, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16) for `K`. -/
@[expose] def EndComparisonEquivalence (K : SSet.{u}) : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (Z E : K ⟶ C),
    HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E)

/-- The end comparison property depends only on the isomorphism class of the
indexing simplicial set. -/
theorem EndComparisonEquivalence.of_iso {K K' : SSet.{u}} (e : K ≅ K')
    (h : EndComparisonEquivalence K) : EndComparisonEquivalence K' := by
  intro C _ Z' E'
  obtain ⟨Z, rfl⟩ : ∃ Z, Z' = e.inv ≫ Z := ⟨e.hom ≫ Z', by simp⟩
  obtain ⟨E, rfl⟩ : ∃ E, E' = e.inv ≫ E := ⟨e.hom ≫ E', by simp⟩
  exact hasSimplicialHomotopyInverse_of_isIso_square _ _ (rightTransformationsRestrict e.inv Z E)
    (comparisonEndRestrict e.inv Z E)
    (rightTransformationsRestrict_comp_rightTransformationsToEnd e.inv Z E).symm (h C Z E)

/-! ### Reduction to the closure properties -/

/-- **Skeletal reduction of GHN Proposition 5.1.** If the end comparison
property is stable under coproducts, pushouts along monomorphisms and
sequential colimits of monomorphisms, and holds for the standard simplices,
then it holds for every simplicial set. Invariance under isomorphism is
`EndComparisonEquivalence.of_iso`. -/
theorem endComparisonEquivalence_of_closure
    (hsigma : ∀ (ι : Type u) (X : ι → SSet.{u}), (∀ i, EndComparisonEquivalence (X i)) →
      EndComparisonEquivalence (∐ X))
    (hsimplex : ∀ n : ℕ, EndComparisonEquivalence (Δ[n] : SSet.{u}))
    (hpushout : ∀ {X X' Y Y' : SSet.{u}} {g : X ⟶ X'} {f : X ⟶ Y} {g' : X' ⟶ Y'}
      {f' : Y ⟶ Y'}, IsPushout g f g' f' → Mono f → EndComparisonEquivalence X →
        EndComparisonEquivalence X' → EndComparisonEquivalence Y → EndComparisonEquivalence Y')
    (hseq : ∀ F : ℕ ⥤ SSet.{u}, (∀ ⦃m n : ℕ⦄ (f : m ⟶ n), Mono (F.map f)) →
      (∀ n, EndComparisonEquivalence (F.obj n)) → EndComparisonEquivalence (colimit F))
    (K : SSet.{u}) : EndComparisonEquivalence K :=
  simplicialSet_induction EndComparisonEquivalence (fun e h ↦ h.of_iso e) hsigma hsimplex
    hpushout hseq K

/-- The end comparison property for every indexing simplicial set supplies,
for every section of every end, a diagram edge whose classified end section
matches it. -/
theorem exists_classifiedEndSectionMatchesEdge_of_endComparisonEquivalence
    {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory] (hK : EndComparisonEquivalence K)
    {Z E : K ⟶ C} (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e :=
  exists_classifiedEndSectionMatchesEdge_of_inverse (hK C Z E) s

/-! ### Factorization through the strict twisted-arrow fiber -/

private theorem sectionSpaceHomEquiv_comp_param {B X Y T T' : SSet.{u}} (p : X ⟶ Y)
    (g : B ⟶ Y) (s : T' ⟶ T) (h : T ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p g T' (s ≫ h)).val = (B ◁ s) ≫ (sectionSpaceHomEquiv p g T h).val := by
  change uncurry ((s ≫ h) ≫ pullback.fst _ _) = B ◁ s ≫ uncurry (h ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]

/-- Evaluate a family of twisted arrows of the functor quasicategory on the
twisted arrows of the indexing simplicial set. -/
private def evalFamily {K C A : SSet.{u}} (a : A ⟶ twistedArrow ((ihom K).obj C)) :
    twistedArrow K ⊗ A ⟶ twistedArrow C :=
  lift (fst _ _) (snd _ _ ≫ a) ≫ twistedPair K _ ≫ twistedMap ((ihom.ev K).app C)

private theorem evalFamily_comp {K C A A' : SSet.{u}} (b : A' ⟶ A)
    (a : A ⟶ twistedArrow ((ihom K).obj C)) :
    evalFamily (b ≫ a) = (twistedArrow K ◁ b) ≫ evalFamily a := by
  unfold evalFamily
  rw [← Category.assoc (twistedArrow K ◁ b), comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc]

private theorem evalFamily_source {K C A : SSet.{u}} (Z : K ⟶ C)
    (a : A ⟶ twistedArrow ((ihom K).obj C))
    (ha : a ≫ twistedArrowSource ((ihom K).obj C) = SSet.const (diagramVertex Z)) :
    evalFamily a ≫ twistedArrowSource C = fst _ _ ≫ twistedArrowSource K ≫ Z := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  change C.map (AugmentedSimplexCategory.inl' d.unop d.unop).op
    (((ihom.ev K).app C).app _ (z.1, a.app d z.2)) = _
  erw [← ((ihom.ev K).app C).naturality_apply]
  change ((ihom.ev K).app C).app d
    ((twistedArrowSource K).app d z.1, (a ≫ twistedArrowSource _).app d z.2) =
    Z.app d ((twistedArrowSource K).app d z.1)
  rw [ha]
  exact evaluation_constant_diagram_app Z d _ _

private theorem evalFamily_target {K C A : SSet.{u}} (E : K ⟶ C)
    (a : A ⟶ twistedArrow ((ihom K).obj C))
    (ha : a ≫ twistedArrowTarget ((ihom K).obj C) =
      SSet.const (SSet.opObjEquiv.symm (diagramVertex E))) :
    evalFamily a ≫ twistedArrowTarget C = fst _ _ ≫ twistedArrowTarget K ≫ opFunctor.map E := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.opObjEquiv.injective
  change SSet.opObjEquiv (SSet.opObjEquiv.symm
    (C.map (AugmentedSimplexCategory.inr' d.unop d.unop).op
      (((ihom.ev K).app C).app _ (z.1, a.app d z.2)))) =
    SSet.opObjEquiv (SSet.opObjEquiv.symm
      (E.app d (SSet.opObjEquiv ((twistedArrowTarget K).app d z.1))))
  simp only [Equiv.apply_symm_apply]
  erw [← ((ihom.ev K).app C).naturality_apply]
  change ((ihom.ev K).app C).app d
    (SSet.opObjEquiv ((twistedArrowTarget K).app d z.1),
      SSet.opObjEquiv ((a ≫ twistedArrowTarget _).app d z.2)) = _
  rw [ha]
  have h : SSet.opObjEquiv ((SSet.const (SSet.opObjEquiv.symm (diagramVertex E)) :
      A ⟶ ((ihom K).obj C).op).app d z.2) =
      (SSet.const (diagramVertex E) : A ⟶ (ihom K).obj C).app d z.2 := by
    change SSet.opObjEquiv (SSet.yonedaEquiv (SSet.const
      (SSet.opObjEquiv.symm (diagramVertex E)))) = SSet.yonedaEquiv (SSet.const (diagramVertex E))
    rw [SSet.opObjEquiv_yonedaEquiv_const, Equiv.apply_symm_apply]
  rw [h]
  exact evaluation_constant_diagram_app E d _ _

private theorem evalFamily_projection {K C A : SSet.{u}} (Z E : K ⟶ C)
    (a : A ⟶ twistedArrow ((ihom K).obj C))
    (hs : a ≫ twistedArrowSource ((ihom K).obj C) = SSet.const (diagramVertex Z))
    (ht : a ≫ twistedArrowTarget ((ihom K).obj C) =
      SSet.const (SSet.opObjEquiv.symm (diagramVertex E))) :
    evalFamily a ≫ twistedArrowProjection C = fst _ _ ≫
      prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E) := by
  apply Limits.prod.hom_ext
  · rw [Category.assoc, twistedArrowProjection_fst, evalFamily_source Z a hs, Category.assoc,
      Limits.prod.lift_fst]
  · rw [Category.assoc, twistedArrowProjection_snd, evalFamily_target E a ht, Category.assoc,
      Limits.prod.lift_snd]

/-- Evaluation of twisted arrows of the functor quasicategory with fixed
endpoints `Z` and `E` on the twisted arrows of the indexing simplicial set. -/
def twistedArrowFiberToEnd {K C : SSet.{u}} (Z E : K ⟶ C) :
    twistedArrowFiber (diagramVertex Z) (diagramVertex E) ⟶ comparisonEnd Z E :=
  (sectionSpaceHomEquiv (twistedArrowProjection C) _ _).symm
    ⟨evalFamily (twistedArrowFiberInclusion (diagramVertex Z) (diagramVertex E)),
      evalFamily_projection Z E _ (TwistedArrowCenteredBoundary.endpoints _ _).1
        (TwistedArrowCenteredBoundary.endpoints _ _).2⟩

private theorem twistedArrowFiberToEnd_val {K C T : SSet.{u}} (Z E : K ⟶ C)
    (s : T ⟶ twistedArrowFiber (diagramVertex Z) (diagramVertex E)) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ T (s ≫ twistedArrowFiberToEnd Z E)).val =
      evalFamily (s ≫ twistedArrowFiberInclusion (diagramVertex Z) (diagramVertex E)) := by
  rw [sectionSpaceHomEquiv_comp_param, twistedArrowFiberToEnd, Equiv.apply_symm_apply,
    evalFamily_comp]

/-- The end comparison factors through the strict fiber of the twisted arrows
of the functor quasicategory: first the fixed-target comparison of
HA Proposition 5.2.1.10, then evaluation on twisted arrows. -/
theorem rightTransformationsToEnd_eq_comp {K C : SSet.{u}} (Z E : K ⟶ C) :
    rightTransformationsToEnd Z E =
      rightMappingSpaceToTwistedArrowFiber (diagramVertex Z) (diagramVertex E) ≫
        twistedArrowFiberToEnd Z E := by
  apply (sectionSpaceHomEquiv (twistedArrowProjection C) _ _).injective
  apply Subtype.ext
  rw [rightTransformationsToEnd_val, twistedArrowFiberToEnd_val]
  rfl

/-! ### The base case `Δ[0]` -/

private theorem stdSimplex_zero_obj_eq {m : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj m) :
    x = y :=
  stdSimplex.objEquiv.injective (by ext; simp)

private theorem twistedArrow_stdSimplex_zero_hom_ext {X : SSet.{u}}
    (f g : X ⟶ twistedArrow (Δ[0] : SSet.{u})) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact stdSimplex_zero_obj_eq _ _

theorem twistedArrowMap_comp {X Y W : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ W) :
    twistedArrowMap (f ≫ g) = twistedArrowMap f ≫ twistedArrowMap g := by
  unfold twistedArrowMap
  rfl

theorem twistedArrowMap_id (X : SSet.{u}) : twistedArrowMap (𝟙 X) = 𝟙 _ := by
  unfold twistedArrowMap
  rfl

/-- Evaluation at the unique vertex of `Δ[0]`. -/
private def evalPoint (C : SSet.{u}) : (ihom (Δ[0] : SSet.{u})).obj C ⟶ C :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev (Δ[0] : SSet.{u})).app C

private instance isIso_evalPoint (C : SSet.{u}) : IsIso (evalPoint C) := by
  refine ⟨curry (snd _ _), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev, whiskerLeft_snd, evalPoint,
      ← Category.assoc, comp_lift, Category.comp_id,
      show snd (Δ[0] : SSet.{u}) ((ihom (Δ[0] : SSet.{u})).obj C) ≫
          stdSimplex.isTerminalObj₀.from _ = fst _ _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      lift_fst_snd, Category.id_comp]
  · rw [evalPoint, ← Category.assoc, comp_lift, Category.comp_id,
      show lift (curry (snd (Δ[0] : SSet.{u}) C) ≫ stdSimplex.isTerminalObj₀.from _)
          (curry (snd (Δ[0] : SSet.{u}) C)) =
        lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C) ≫ ((Δ[0] : SSet.{u}) ◁ curry (snd _ _)) by
          rw [lift_whiskerLeft, Category.id_comp]
          congr 1,
      Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]

private theorem const_diagramVertex_comp_evalPoint {C : SSet.{u}}
    (F : (Δ[0] : SSet.{u}) ⟶ C) :
    SSet.const (diagramVertex F) ≫ evalPoint C = F := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  change ((ihom.ev (Δ[0] : SSet.{u})).app C).app d
    ((stdSimplex.isTerminalObj₀.from _).app d
        ((SSet.const (diagramVertex F) : (Δ[0] : SSet.{u}) ⟶ _).app d t),
      (SSet.const (diagramVertex F) : (Δ[0] : SSet.{u}) ⟶ _).app d t) = F.app d t
  rw [evaluation_constant_diagram_app F d _ t]
  exact congrArg (F.app d) (stdSimplex_zero_obj_eq _ _)

private theorem comp_inv_evalPoint {C : SSet.{u}} (F : (Δ[0] : SSet.{u}) ⟶ C) :
    F ≫ inv (evalPoint C) = SSet.const (diagramVertex F) := by
  rw [IsIso.comp_inv_eq]
  exact (const_diagramVertex_comp_evalPoint F).symm

private theorem evalFamily_point {C A : SSet.{u}}
    (a : A ⟶ twistedArrow ((ihom (Δ[0] : SSet.{u})).obj C)) :
    evalFamily a = snd _ _ ≫ a ≫ twistedArrowMap (evalPoint C) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  change ((ihom.ev (Δ[0] : SSet.{u})).app C).app (twistedArrowOrdinal.op.obj d)
      (z.1, a.app d z.2) =
    ((ihom.ev (Δ[0] : SSet.{u})).app C).app (twistedArrowOrdinal.op.obj d)
      ((stdSimplex.isTerminalObj₀.from ((ihom (Δ[0] : SSet.{u})).obj C)).app
        (twistedArrowOrdinal.op.obj d) (a.app d z.2), a.app d z.2)
  rw [stdSimplex_zero_obj_eq z.1]

/-- The constant twisted arrow of `Δ[0]`. -/
private def twistedPoint (T : SSet.{u}) : T ⟶ twistedArrow (Δ[0] : SSet.{u}) :=
  SSet.const (stdSimplex.const 0 0 _)

/-- For diagrams indexed by `Δ[0]`, evaluation on twisted arrows identifies the
strict twisted-arrow fiber of the functor quasicategory with the end. -/
theorem isIso_twistedArrowFiberToEnd_stdSimplex_zero {C : SSet.{u}}
    (Z E : (Δ[0] : SSet.{u}) ⟶ C) : IsIso (twistedArrowFiberToEnd Z E) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := sectionSpaceHomEquiv (twistedArrowProjection C)
    (prod.lift (twistedArrowSource (Δ[0] : SSet.{u}) ≫ Z)
      (twistedArrowTarget (Δ[0] : SSet.{u}) ≫ opFunctor.map E)) T
  let τ := twistedPoint T
  constructor
  · intro s s' h
    have h' := congrArg (fun k ↦ lift τ (𝟙 T) ≫ (e k).val) h
    simp only [e, twistedArrowFiberToEnd_val, evalFamily_point, lift_snd_assoc,
      Category.id_comp] at h'
    apply TwistedArrowCenteredBoundary.fiber_ext
    exact (cancel_mono (twistedArrowMap (evalPoint C))).1 (by simpa only [Category.assoc] using h')
  · intro c
    have hc := (e c).property
    let b : T ⟶ twistedArrow ((ihom (Δ[0] : SSet.{u})).obj C) :=
      lift τ (𝟙 T) ≫ (e c).val ≫ twistedArrowMap (inv (evalPoint C))
    have hs : b ≫ twistedArrowSource _ = SSet.const (diagramVertex Z) := by
      rw [Category.assoc, Category.assoc, twistedArrowMap_source, ← twistedArrowProjection_fst C,
        Category.assoc, reassoc_of% hc, prod.lift_fst_assoc,
        lift_fst_assoc, Category.assoc, comp_inv_evalPoint, SSet.comp_const, SSet.comp_const]
    have ht : b ≫ twistedArrowTarget _ = SSet.const (SSet.opObjEquiv.symm (diagramVertex E)) := by
      rw [Category.assoc, Category.assoc, twistedArrowMap_target, ← twistedArrowProjection_snd C,
        Category.assoc, reassoc_of% hc, prod.lift_snd_assoc,
        lift_fst_assoc, Category.assoc, ← Functor.map_comp, comp_inv_evalPoint,
        opFunctor_map_const_vertex, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    refine ⟨TwistedArrowCenteredBoundary.fiberLift _ _ b hs ht, ?_⟩
    apply e.injective
    apply Subtype.ext
    have hb : TwistedArrowCenteredBoundary.fiberLift _ _ b hs ht ≫
        twistedArrowFiberInclusion (diagramVertex Z) (diagramVertex E) = b :=
      pullback.lift_fst _ _ _
    simp only [e, twistedArrowFiberToEnd_val, evalFamily_point]
    rw [hb, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      show snd _ _ ≫ lift τ (𝟙 T) = 𝟙 (twistedArrow (Δ[0] : SSet.{u}) ⊗ T) by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.id_comp]
          exact twistedArrow_stdSimplex_zero_hom_ext _ _
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp],
      Category.id_comp, Category.assoc, ← twistedArrowMap_comp, IsIso.inv_hom_id,
      twistedArrowMap_id, Category.comp_id]

/-- **Base case `Δ[0]` of GHN Proposition 5.1.** For diagrams indexed by the
point, the end comparison is a simplicial homotopy equivalence. -/
theorem endComparisonEquivalence_stdSimplex_zero :
    EndComparisonEquivalence (Δ[0] : SSet.{u}) := by
  intro C _ Z E
  have := isIso_twistedArrowFiberToEnd_stdSimplex_zero Z E
  exact hasSimplicialHomotopyInverse_of_isIso_square _ _ (𝟙 _) (twistedArrowFiberToEnd Z E)
    (by rw [Category.id_comp, rightTransformationsToEnd_eq_comp])
    (hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber _ _)

/-! ### Restriction with explicit identifications of the restricted diagrams -/

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

/-- Restriction of right transformations along `f`, with explicit identifications of the
restricted diagrams. For `Z' = f ≫ Z` and `E' = f ≫ E` it is `rightTransformationsRestrict`. -/
@[expose] def rightTransformationsRestrictTo {K' K C : SSet.{u}} (f : K' ⟶ K) {Z E : K ⟶ C}
    {Z' E' : K' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E') :
    RightTransformations Z E ⟶ RightTransformations Z' E' :=
  rightMappingSpaceMapTo ((pre f).app C) _ _ (by rw [functionSpaceVertexEquiv_pre, hZ])
    (by rw [functionSpaceVertexEquiv_pre, hE])

theorem rightTransformationsRestrictTo_rfl {K' K C : SSet.{u}} (f : K' ⟶ K) (Z E : K ⟶ C) :
    rightTransformationsRestrictTo f (rfl : f ≫ Z = f ≫ Z) (rfl : f ≫ E = f ≫ E) =
      rightTransformationsRestrict f Z E := by
  unfold rightTransformationsRestrictTo rightTransformationsRestrict
  rfl

private theorem rightMappingSpaceMapTo_comp {X Y W : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ W)
    (k : X ⟶ W) (hk : f ≫ g = k) (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌} {x'' y'' : W _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') (hx' : g.app (op ⦋0⦌) x' = x'')
    (hy' : g.app (op ⦋0⦌) y' = y'') (hx'' : k.app (op ⦋0⦌) x = x'')
    (hy'' : k.app (op ⦋0⦌) y = y'') :
    rightMappingSpaceMapTo f x y hx hy ≫ rightMappingSpaceMapTo g x' y' hx' hy' =
      rightMappingSpaceMapTo k x y hx'' hy'' := by
  subst hk
  have h₁ := rightMappingSpaceMapTo_homEquiv g x' y' hx' hy' (rightMappingSpaceMapTo f x y hx hy)
  have h₂ := rightMappingSpaceMapTo_homEquiv f x y hx hy (𝟙 _)
  have h₃ := rightMappingSpaceMapTo_homEquiv (f ≫ g) x y hx'' hy'' (𝟙 _)
  rw [Category.id_comp] at h₂ h₃
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x'' y'').injective
  apply Subtype.ext
  rw [h₁, h₂, h₃, Category.assoc]

/-- Restrictions of right transformations compose. -/
theorem rightTransformationsRestrictTo_comp {K'' K' K C : SSet.{u}} (f : K' ⟶ K) (f' : K'' ⟶ K')
    {Z E : K ⟶ C} {Z' E' : K' ⟶ C} {Z'' E'' : K'' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E')
    (hZ' : f' ≫ Z' = Z'') (hE' : f' ≫ E' = E'') :
    rightTransformationsRestrictTo f hZ hE ≫ rightTransformationsRestrictTo f' hZ' hE' =
      rightTransformationsRestrictTo (f' ≫ f) (by rw [Category.assoc, hZ, hZ'])
        (by rw [Category.assoc, hE, hE']) := by
  exact rightMappingSpaceMapTo_comp _ _ _ (by rw [pre_map, NatTrans.comp_app]) _ _ _ _ _ _ _ _

/-- Restriction of right transformations along the identity is the identity. -/
theorem rightTransformationsRestrictTo_id {K C : SSet.{u}} (Z E : K ⟶ C) (hZ : 𝟙 K ≫ Z = Z)
    (hE : 𝟙 K ≫ E = E) : rightTransformationsRestrictTo (𝟙 K) hZ hE = 𝟙 _ := by
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightTransformationsRestrictTo, ← Category.id_comp (rightMappingSpaceMapTo _ _ _ _ _),
    rightMappingSpaceMapTo_homEquiv, pre_id, NatTrans.id_app, Category.comp_id]

/-- Restriction of sections of the end along the twisted arrows of `f`, with explicit
identifications of the restricted diagrams. -/
def comparisonEndRestrictTo {K' K C : SSet.{u}} (f : K' ⟶ K) {Z E : K ⟶ C}
    {Z' E' : K' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E') :
    comparisonEnd Z E ⟶ comparisonEnd Z' E' :=
  sectionSpaceRestrictTo (twistedArrowProjection C) (twistedArrowMap f)
    (by rw [twistedArrowMap_comparisonBase, hZ, hE])

theorem comparisonEndRestrictTo_rfl {K' K C : SSet.{u}} (f : K' ⟶ K) (Z E : K ⟶ C) :
    comparisonEndRestrictTo f (rfl : f ≫ Z = f ≫ Z) (rfl : f ≫ E = f ≫ E) =
      comparisonEndRestrict f Z E := by
  rw [comparisonEndRestrictTo, sectionSpaceRestrictTo_eq]
  rfl

/-- Naturality of the end comparison, with explicit identifications of the restricted
diagrams. -/
theorem rightTransformationsRestrictTo_comp_rightTransformationsToEnd {K' K C : SSet.{u}}
    (f : K' ⟶ K) {Z E : K ⟶ C} {Z' E' : K' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E') :
    rightTransformationsRestrictTo f hZ hE ≫ rightTransformationsToEnd Z' E' =
      rightTransformationsToEnd Z E ≫ comparisonEndRestrictTo f hZ hE := by
  subst hZ hE
  rw [rightTransformationsRestrictTo_rfl, comparisonEndRestrictTo_rfl]
  exact rightTransformationsRestrict_comp_rightTransformationsToEnd f Z E

private theorem fibration_rightMappingSpaceMapTo {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y)
    [InnerFibration p] (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌} (hx : p.app (op ⦋0⦌) x = x')
    (hy : p.app (op ⦋0⦌) y = y') : Fibration (rightMappingSpaceMapTo p x y hx hy) := by
  subst hx hy
  rw [rightMappingSpaceMapTo_rfl]
  exact LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap p x y

/-- Restriction of right transformations along a monomorphism is a Kan fibration. -/
theorem fibration_rightTransformationsRestrictTo {K' K C : SSet.{u}} [C.Quasicategory]
    (f : K' ⟶ K) [Mono f] {Z E : K ⟶ C} {Z' E' : K' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E') :
    Fibration (rightTransformationsRestrictTo f hZ hE) :=
  fibration_rightMappingSpaceMapTo _ _ _ _ _

instance {X Y : SSet.{u}} (g : X ⟶ Y) [hg : Mono g] : Mono (twistedArrowMap g) := by
  rw [NatTrans.mono_iff_mono_app] at hg ⊢
  intro d
  exact hg (twistedArrowOrdinal.op.obj d)

/-- Restriction of sections of the end along a monomorphism is a Kan fibration. -/
theorem fibration_comparisonEndRestrictTo {K' K C : SSet.{u}} [C.Quasicategory]
    (f : K' ⟶ K) [Mono f] {Z E : K ⟶ C} {Z' E' : K' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E') :
    Fibration (comparisonEndRestrictTo f hZ hE) :=
  fibration_sectionSpaceRestrictTo (rightFibrations_twistedArrowProjection C) _ _

instance {K C : SSet.{u}} [C.Quasicategory] (Z E : K ⟶ C) :
    (RightTransformations Z E).KanComplex :=
  LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (diagramVertex Z) (diagramVertex E)

instance {K C : SSet.{u}} [C.Quasicategory] (Z E : K ⟶ C) : (comparisonEnd Z E).KanComplex :=
  kanComplex_sectionSpace_right (rightFibrations_twistedArrowProjection C)
    (prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E))

/-! ### Pushouts along monomorphisms -/

/-- The twisted arrow construction as a functor. It is precomposition with
`twistedArrowOrdinal.op`, so it preserves colimits. -/
@[expose] def twistedArrowFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := twistedArrow
  map := twistedArrowMap
  map_id := twistedArrowMap_id
  map_comp := twistedArrowMap_comp

instance (J : Type*) [Category J] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J twistedArrowFunctor.{u} :=
  whiskeringLeft_preservesColimitsOfShape J twistedArrowOrdinal.op

/-- An actual pullback square of simplicial sets induces a pullback square of right mapping
simplicial sets, for any specified image vertices. -/
theorem isPullback_rightMappingSpaceMapTo {P X Y W : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ W} {g : Y ⟶ W} (h : IsPullback a b f g) (x y : P _⦋0⦌) {xX yX : X _⦋0⦌}
    {xY yY : Y _⦋0⦌} {xW yW : W _⦋0⦌} (haX : a.app (op ⦋0⦌) x = xX)
    (haY : a.app (op ⦋0⦌) y = yX) (hbX : b.app (op ⦋0⦌) x = xY) (hbY : b.app (op ⦋0⦌) y = yY)
    (hfX : f.app (op ⦋0⦌) xX = xW) (hfY : f.app (op ⦋0⦌) yX = yW)
    (hgX : g.app (op ⦋0⦌) xY = xW) (hgY : g.app (op ⦋0⦌) yY = yW) :
    IsPullback (rightMappingSpaceMapTo a x y haX haY) (rightMappingSpaceMapTo b x y hbX hbY)
      (rightMappingSpaceMapTo f xX yX hfX hfY) (rightMappingSpaceMapTo g xY yY hgX hgY) := by
  subst haX haY hbX hbY hfX hfY
  rw [rightMappingSpaceMapTo_rfl, rightMappingSpaceMapTo_rfl, rightMappingSpaceMapTo_rfl]
  exact isPullback_rightMappingSpaceMap h x y

/-- Right transformations of diagrams on a pushout form the pullback of the right
transformations of the restricted diagrams. -/
theorem isPullback_rightTransformationsRestrictTo_of_isPushout {X X' Y Y' C : SSet.{u}}
    {g : X ⟶ X'} {f : X ⟶ Y} {g' : X' ⟶ Y'} {f' : Y ⟶ Y'} (h : IsPushout g f g' f')
    (Z E : Y' ⟶ C) :
    IsPullback (rightTransformationsRestrictTo g' (rfl : g' ≫ Z = _) (rfl : g' ≫ E = _))
      (rightTransformationsRestrictTo f' (rfl : f' ≫ Z = _) (rfl : f' ≫ E = _))
      (rightTransformationsRestrictTo g (rfl : g ≫ g' ≫ Z = _) (rfl : g ≫ g' ≫ E = _))
      (rightTransformationsRestrictTo f (h.w_assoc Z).symm (h.w_assoc E).symm) :=
  isPullback_rightMappingSpaceMapTo (isPullback_pre_of_isPushout h C) _ _ _ _ _ _ _ _ _ _

/-- Sections of the end over diagrams on a pushout form the pullback of the sections over the
restricted diagrams. -/
theorem isPullback_comparisonEndRestrictTo_of_isPushout {X X' Y Y' C : SSet.{u}}
    {g : X ⟶ X'} {f : X ⟶ Y} {g' : X' ⟶ Y'} {f' : Y ⟶ Y'} (h : IsPushout g f g' f')
    (Z E : Y' ⟶ C) :
    IsPullback (comparisonEndRestrictTo g' (rfl : g' ≫ Z = _) (rfl : g' ≫ E = _))
      (comparisonEndRestrictTo f' (rfl : f' ≫ Z = _) (rfl : f' ≫ E = _))
      (comparisonEndRestrictTo g (rfl : g ≫ g' ≫ Z = _) (rfl : g ≫ g' ≫ E = _))
      (comparisonEndRestrictTo f (h.w_assoc Z).symm (h.w_assoc E).symm) := by
  have hT : IsPushout (twistedArrowMap g) (twistedArrowMap f) (twistedArrowMap g')
      (twistedArrowMap f') := h.map twistedArrowFunctor
  unfold comparisonEndRestrictTo
  exact isPullback_sectionSpaceRestrictTo_of_isPushout hT (twistedArrowProjection C) _ _ _ _

private theorem hasSimplicialHomotopyInverse_of_isPullback_of_kanCospans'
    {A B S P A' B' S' P' : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [S.KanComplex] [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]
    {p : B ⟶ S} [Fibration p] {t : A ⟶ S} {p' : B' ⟶ S'} [Fibration p'] {t' : A' ⟶ S'}
    {l : P ⟶ B} {r : P ⟶ A} (h : IsPullback l r p t)
    {l' : P' ⟶ B'} {r' : P' ⟶ A'} (h' : IsPullback l' r' p' t')
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (f : P ⟶ P')
    (ha : a ≫ t' = t ≫ z) (hb : b ≫ p' = p ≫ z) (hl : f ≫ l' = l ≫ b) (hr : f ≫ r' = r ≫ a)
    (hA : HasSimplicialHomotopyInverse a) (hB : HasSimplicialHomotopyInverse b)
    (hS : HasSimplicialHomotopyInverse z) : HasSimplicialHomotopyInverse f := by
  refine hasSimplicialHomotopyInverse_of_isIso_square _ f h.isoPullback.inv h'.isoPullback.inv ?_
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans a b z ha hb hA hB hS)
  apply h'.hom_ext
  · simp only [Category.assoc, IsPullback.isoPullback_inv_fst, hl,
      IsPullback.isoPullback_inv_fst_assoc, pullback.map, pullback.lift_fst]
  · simp only [Category.assoc, IsPullback.isoPullback_inv_snd, hr,
      IsPullback.isoPullback_inv_snd_assoc, pullback.map, pullback.lift_snd]

/-- **Pushout closure of GHN Proposition 5.1.** The end comparison property is stable under
pushouts along monomorphisms. Both sides turn the pushout into a pullback of Kan complexes
along a Kan fibration, and the comparison maps of the three corners are simplicial homotopy
equivalences. -/
theorem EndComparisonEquivalence.of_isPushout {X X' Y Y' : SSet.{u}} {g : X ⟶ X'}
    {f : X ⟶ Y} {g' : X' ⟶ Y'} {f' : Y ⟶ Y'} (h : IsPushout g f g' f') (hf : Mono f)
    (hX : EndComparisonEquivalence X) (hX' : EndComparisonEquivalence X')
    (hY : EndComparisonEquivalence Y) : EndComparisonEquivalence Y' := by
  intro C _ Z E
  have := fibration_rightTransformationsRestrictTo f (h.w_assoc Z).symm (h.w_assoc E).symm
  have := fibration_comparisonEndRestrictTo f (h.w_assoc Z).symm (h.w_assoc E).symm
  exact hasSimplicialHomotopyInverse_of_isPullback_of_kanCospans'
    (isPullback_rightTransformationsRestrictTo_of_isPushout h Z E).flip
    (isPullback_comparisonEndRestrictTo_of_isPushout h Z E).flip
    (rightTransformationsToEnd (g' ≫ Z) (g' ≫ E)) (rightTransformationsToEnd (f' ≫ Z) (f' ≫ E))
    (rightTransformationsToEnd (g ≫ g' ≫ Z) (g ≫ g' ≫ E)) (rightTransformationsToEnd Z E)
    (rightTransformationsRestrictTo_comp_rightTransformationsToEnd g rfl rfl).symm
    (rightTransformationsRestrictTo_comp_rightTransformationsToEnd f _ _).symm
    (rightTransformationsRestrictTo_comp_rightTransformationsToEnd f' rfl rfl).symm
    (rightTransformationsRestrictTo_comp_rightTransformationsToEnd g' rfl rfl).symm
    (hX' C _ _) (hY C _ _) (hX C _ _)

/-! ### Colimits of indexing simplicial sets -/

section Colimits

universe v w

variable {J : Type v} [Category.{w} J] {D : J ⥤ SSet.{u}}

/-- Restrictions of right transformations along equal maps agree. -/
theorem rightTransformationsRestrictTo_congr {K' K C : SSet.{u}} {f f' : K' ⟶ K} (h : f = f')
    {Z E : K ⟶ C} {Z' E' : K' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E') :
    rightTransformationsRestrictTo f hZ hE =
      rightTransformationsRestrictTo f' (h ▸ hZ : f' ≫ Z = Z') (h ▸ hE : f' ≫ E = E') := by
  subst h
  rfl

/-- On families of right transformations, restriction precomposes in the function space. -/
theorem rightTransformationsRestrictTo_homEquiv {T K' K C : SSet.{u}} (f : K' ⟶ K)
    {Z E : K ⟶ C} {Z' E' : K' ⟶ C} (hZ : f ≫ Z = Z') (hE : f ≫ E = E')
    (m : T ⟶ RightTransformations Z E) :
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T (diagramVertex Z')
        (diagramVertex E') (m ≫ rightTransformationsRestrictTo f hZ hE)).val =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T (diagramVertex Z)
        (diagramVertex E) m).val ≫ (pre f).app C :=
  rightMappingSpaceMapTo_homEquiv _ _ _ _ _ m

/-- Gluing a compatible family of maps out of the products of the legs of a colimit cocone. -/
private def glueTensor {c : Cocone D} (hc : IsColimit c) {L X : SSet.{u}}
    (f : ∀ j, D.obj j ⊗ L ⟶ X) (hf : ∀ ⦃j j' : J⦄ (u : j ⟶ j'), D.map u ▷ L ≫ f j' = f j) :
    c.pt ⊗ L ⟶ X :=
  (isColimitOfPreserves (tensorRight L) hc).desc
    { pt := X
      ι := { app j := f j
             naturality _ _ u := (hf u).trans (Category.comp_id _).symm } }

private theorem glueTensor_fac {c : Cocone D} (hc : IsColimit c) {L X : SSet.{u}}
    (f : ∀ j, D.obj j ⊗ L ⟶ X) (hf : ∀ ⦃j j' : J⦄ (u : j ⟶ j'), D.map u ▷ L ≫ f j' = f j)
    (j : J) : c.ι.app j ▷ L ≫ glueTensor hc f hf = f j :=
  (isColimitOfPreserves (tensorRight L) hc).fac _ j

private theorem glueTensor_hom_ext {c : Cocone D} (hc : IsColimit c) {L X : SSet.{u}}
    {F F' : c.pt ⊗ L ⟶ X} (h : ∀ j, c.ι.app j ▷ L ≫ F = c.ι.app j ▷ L ≫ F') : F = F' :=
  (isColimitOfPreserves (tensorRight L) hc).hom_ext h

/-- Maps into the function space out of a colimit agree when their restrictions to the legs
agree. -/
private theorem pre_hom_ext {c : Cocone D} (hc : IsColimit c) {C T : SSet.{u}}
    {a b : T ⟶ (ihom c.pt).obj C}
    (h : ∀ j, a ≫ (pre (c.ι.app j)).app C = b ≫ (pre (c.ι.app j)).app C) : a = b := by
  apply uncurry_injective
  apply glueTensor_hom_ext hc
  intro j
  rw [← uncurry_pre_app, ← uncurry_pre_app, h]

/-- A compatible family of maps into the function spaces out of the legs of a colimit glues to
a map into the function space out of the colimit. -/
private def preLift {c : Cocone D} (hc : IsColimit c) {C T : SSet.{u}}
    (a : ∀ j, T ⟶ (ihom (D.obj j)).obj C)
    (ha : ∀ ⦃j j' : J⦄ (u : j ⟶ j'), a j' ≫ (pre (D.map u)).app C = a j) :
    T ⟶ (ihom c.pt).obj C :=
  curry (glueTensor hc (fun j ↦ uncurry (a j)) fun j j' u ↦ by rw [← uncurry_pre_app, ha])

private theorem preLift_fac {c : Cocone D} (hc : IsColimit c) {C T : SSet.{u}}
    (a : ∀ j, T ⟶ (ihom (D.obj j)).obj C)
    (ha : ∀ ⦃j j' : J⦄ (u : j ⟶ j'), a j' ≫ (pre (D.map u)).app C = a j) (j : J) :
    preLift hc a ha ≫ (pre (c.ι.app j)).app C = a j := by
  apply uncurry_injective
  rw [uncurry_pre_app, preLift, uncurry_curry, glueTensor_fac]

/-- Right transformations between the restrictions of two diagrams on the vertex of a cocone to
its legs. -/
@[expose, simps]
def rightTransformationsDiagram (c : Cocone D) {C : SSet.{u}} (Z E : c.pt ⟶ C) :
    Jᵒᵖ ⥤ SSet.{u} where
  obj j := RightTransformations (c.ι.app j.unop ≫ Z) (c.ι.app j.unop ≫ E)
  map f := rightTransformationsRestrictTo (D.map f.unop) (c.w_assoc f.unop Z) (c.w_assoc f.unop E)
  map_id j := (rightTransformationsRestrictTo_congr (f' := 𝟙 (D.obj j.unop))
    (by rw [unop_id, D.map_id]) _ _).trans (rightTransformationsRestrictTo_id _ _ _ _)
  map_comp f f' := by
    rw [rightTransformationsRestrictTo_comp]
    exact rightTransformationsRestrictTo_congr (by rw [unop_comp, D.map_comp]) _ _

/-- Right transformations between two diagrams on the vertex of a cocone restrict to right
transformations between their restrictions to the legs. -/
@[expose, simps]
def rightTransformationsCone (c : Cocone D) {C : SSet.{u}} (Z E : c.pt ⟶ C) :
    Cone (rightTransformationsDiagram c Z E) where
  pt := RightTransformations Z E
  π :=
    { app j := rightTransformationsRestrictTo (Z := Z) (E := E) (c.ι.app j.unop) rfl rfl
      naturality j j' f := by
        change 𝟙 _ ≫ rightTransformationsRestrictTo (Z := Z) (E := E) (c.ι.app j'.unop) rfl rfl =
          rightTransformationsRestrictTo (Z := Z) (E := E) (c.ι.app j.unop) rfl rfl ≫
            rightTransformationsRestrictTo (D.map f.unop) (c.w_assoc f.unop Z) (c.w_assoc f.unop E)
        rw [Category.id_comp, rightTransformationsRestrictTo_comp]
        exact rightTransformationsRestrictTo_congr (c.w f.unop).symm _ _ }

/-- Over a monomorphism of the shape diagram, restriction of right transformations is a Kan
fibration. -/
theorem fibration_rightTransformationsDiagram_map (c : Cocone D) {C : SSet.{u}}
    [C.Quasicategory] (Z E : c.pt ⟶ C) {j j' : J} (u : j ⟶ j') [Mono (D.map u)] :
    Fibration ((rightTransformationsDiagram c Z E).map u.op) :=
  fibration_rightTransformationsRestrictTo (D.map u) (c.w_assoc u Z) (c.w_assoc u E)

/-- Right transformations between diagrams on a colimit of simplicial sets form the limit of
the right transformations between the restricted diagrams. -/
def isLimitRightTransformationsCone {c : Cocone D} (hc : IsColimit c) {C : SSet.{u}}
    (Z E : c.pt ⟶ C) : IsLimit (rightTransformationsCone c Z E) := by
  let e (T : SSet.{u}) {K : SSet.{u}} (Z E : K ⟶ C) :=
    LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T (diagramVertex Z)
      (diagramVertex E)
  have hconst {T : SSet.{u}} (F : c.pt ⟶ C) (j : J) :
      (SSet.const (diagramVertex F) : T ⟶ _) ≫ (pre (c.ι.app j)).app C =
        SSet.const (diagramVertex (c.ι.app j ≫ F)) := by
    rw [SSet.const_comp]
    exact congrArg _ (functionSpaceVertexEquiv_pre (c.ι.app j) F)
  let a (s : Cone (rightTransformationsDiagram c Z E)) (j : J) :=
    (e s.pt (c.ι.app j ≫ Z) (c.ι.app j ≫ E) (s.π.app (op j))).val
  have ha (s : Cone (rightTransformationsDiagram c Z E)) ⦃j j' : J⦄ (u : j ⟶ j') :
      a s j' ≫ (pre (D.map u)).app C = a s j := by
    rw [← rightTransformationsRestrictTo_homEquiv (D.map u) (c.w_assoc u Z) (c.w_assoc u E)]
    exact congrArg (fun t ↦ (e s.pt (c.ι.app j ≫ Z) (c.ι.app j ≫ E) t).val) (s.w u.op)
  have hA (s : Cone (rightTransformationsDiagram c Z E)) (j : J) :
      preLift hc (a s) (ha s) ≫ (pre (c.ι.app j)).app C = a s j :=
    preLift_fac hc (a s) (ha s) j
  refine
    { lift s := (e s.pt Z E).symm ⟨preLift hc (a s) (ha s), ?_, ?_⟩
      fac s j := ?_
      uniq s m hm := ?_ }
  · refine pre_hom_ext hc fun j ↦ ?_
    rw [Category.assoc, hA, hconst]
    exact (e s.pt (c.ι.app j ≫ Z) (c.ι.app j ≫ E) (s.π.app (op j))).property.1
  · refine pre_hom_ext hc fun j ↦ ?_
    rw [Category.assoc, hA, hconst]
    exact (e s.pt (c.ι.app j ≫ Z) (c.ι.app j ≫ E) (s.π.app (op j))).property.2
  · apply (e s.pt (c.ι.app j.unop ≫ Z) (c.ι.app j.unop ≫ E)).injective
    apply Subtype.ext
    rw [rightTransformationsCone_π_app, rightTransformationsRestrictTo_homEquiv,
      Equiv.apply_symm_apply]
    exact hA s j.unop
  · apply (e s.pt Z E).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    refine pre_hom_ext hc fun j ↦ ?_
    rw [hA]
    refine (rightTransformationsRestrictTo_homEquiv (Z := Z) (E := E) (c.ι.app j) rfl rfl
      m).symm.trans ?_
    exact congrArg (fun t ↦ (e s.pt (c.ι.app j ≫ Z) (c.ι.app j ≫ E) t).val) (hm (op j))

/-- Restriction along the identity with an identification of base diagrams is an
isomorphism. -/
instance {B X Y : SSet.{u}} (p : X ⟶ Y) {g g' : B ⟶ Y} (h : 𝟙 B ≫ g = g') :
    IsIso (sectionSpaceRestrictTo p (𝟙 B) h) :=
  ⟨sectionSpaceRestrictTo p (𝟙 B) (by rw [← h, Category.id_comp, Category.id_comp]),
    by rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_congr p (Category.id_comp _) _
      (Category.id_comp _), sectionSpaceRestrictTo_id],
    by rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_congr p (Category.id_comp _) _
      (Category.id_comp _), sectionSpaceRestrictTo_id]⟩

/-- The twisted arrows of the legs of a cocone, as a cocone over the twisted arrows of the
diagram. -/
@[expose, simps]
def twistedArrowCocone (c : Cocone D) : Cocone (D ⋙ twistedArrowFunctor) where
  pt := twistedArrow c.pt
  ι :=
    { app j := twistedArrowMap (c.ι.app j)
      naturality _ _ u := (twistedArrowMap_comp _ _).symm.trans
        ((congrArg twistedArrowMap (c.w u)).trans (Category.comp_id _).symm) }

/-- The twisted arrow construction preserves colimits of simplicial sets. -/
def isColimitTwistedArrowCocone [HasColimitsOfShape J (Type u)] {c : Cocone D}
    (hc : IsColimit c) : IsColimit (twistedArrowCocone c) :=
  isColimitOfPreserves twistedArrowFunctor hc

/-- The base diagram of the end over the twisted arrows of the legs of a cocone. -/
theorem endComparisonDiagramMap_w (c : Cocone D) {C : SSet.{u}} (Z E : c.pt ⟶ C) (j : J) :
    𝟙 (twistedArrow (D.obj j)) ≫ prod.lift (twistedArrowSource (D.obj j) ≫ c.ι.app j ≫ Z)
        (twistedArrowTarget (D.obj j) ≫ opFunctor.map (c.ι.app j ≫ E)) =
      (twistedArrowCocone c).ι.app j ≫
        prod.lift (twistedArrowSource c.pt ≫ Z) (twistedArrowTarget c.pt ≫ opFunctor.map E) :=
  (Category.id_comp _).trans (twistedArrowMap_comparisonBase (c.ι.app j) Z E).symm

/-- The end comparisons over the legs of a cocone, as a map from the diagram of right
transformations to the diagram of section spaces over the twisted arrows of the legs. -/
@[expose, simps]
def endComparisonDiagramMap (c : Cocone D) {C : SSet.{u}} (Z E : c.pt ⟶ C) :
    rightTransformationsDiagram c Z E ⟶ sectionSpaceDiagram (twistedArrowCocone c)
      (twistedArrowProjection C)
      (prod.lift (twistedArrowSource c.pt ≫ Z) (twistedArrowTarget c.pt ≫ opFunctor.map E)) where
  app j := rightTransformationsToEnd (c.ι.app j.unop ≫ Z) (c.ι.app j.unop ≫ E) ≫
    sectionSpaceRestrictTo (twistedArrowProjection C) (𝟙 (twistedArrow (D.obj j.unop)))
      (endComparisonDiagramMap_w c Z E j.unop)
  naturality j j' f := by
    rw [rightTransformationsDiagram_map, sectionSpaceDiagram_map, ← Category.assoc,
      rightTransformationsRestrictTo_comp_rightTransformationsToEnd, Category.assoc,
      Category.assoc, comparisonEndRestrictTo]
    congr 1
    exact sectionSpaceRestrictTo_comm _ ((Category.id_comp _).trans (Category.comp_id _).symm)
      _ _ _ _

/-- The end comparison over the vertex of a cocone is compatible with the end comparisons over
its legs. -/
theorem endComparisonDiagramMap_comm (c : Cocone D) {C : SSet.{u}} (Z E : c.pt ⟶ C) (j : Jᵒᵖ) :
    rightTransformationsToEnd Z E ≫
        (sectionSpaceCone (twistedArrowCocone c) (twistedArrowProjection C)
          (prod.lift (twistedArrowSource c.pt ≫ Z)
            (twistedArrowTarget c.pt ≫ opFunctor.map E))).π.app j =
      (rightTransformationsCone c Z E).π.app j ≫ (endComparisonDiagramMap c Z E).app j := by
  rw [sectionSpaceCone_π_app, rightTransformationsCone_π_app, endComparisonDiagramMap_app,
    ← Category.assoc, rightTransformationsRestrictTo_comp_rightTransformationsToEnd,
    Category.assoc, comparisonEndRestrictTo, sectionSpaceRestrictTo_comp,
    ← sectionSpaceRestrictTo_rfl]
  exact congrArg (rightTransformationsToEnd Z E ≫ ·)
    (sectionSpaceRestrictTo_congr _ (Category.id_comp _).symm _ _)

private theorem hasSimplicialHomotopyInverse_endComparisonDiagramMap_app (c : Cocone D)
    {C : SSet.{u}} [C.Quasicategory] (Z E : c.pt ⟶ C) (j : Jᵒᵖ)
    (h : EndComparisonEquivalence (D.obj j.unop)) :
    HasSimplicialHomotopyInverse ((endComparisonDiagramMap c Z E).app j) :=
  hasSimplicialHomotopyInverse_of_isIso_square _ _ (𝟙 _)
    (sectionSpaceRestrictTo (twistedArrowProjection C) (𝟙 _)
      (endComparisonDiagramMap_w c Z E j.unop)) (Category.id_comp _).symm (h C _ _)

/-- **Coproduct closure of GHN Proposition 5.1.** The end comparison property is stable under
colimits indexed by discrete categories. Both sides turn the colimit into a product. -/
theorem EndComparisonEquivalence.of_isColimit_of_isDiscrete [IsDiscrete J]
    [HasColimitsOfShape J (Type u)] {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, EndComparisonEquivalence (D.obj j)) : EndComparisonEquivalence c.pt := by
  intro C _ Z E
  exact hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete (endComparisonDiagramMap c Z E)
    (isLimitRightTransformationsCone hc Z E)
    (isLimitSectionSpaceCone (isColimitTwistedArrowCocone hc) _ _)
    (rightTransformationsToEnd Z E) (endComparisonDiagramMap_comm c Z E)
    fun j ↦ hasSimplicialHomotopyInverse_endComparisonDiagramMap_app c Z E j (h j.unop)

/-- The end comparison property is stable under coproducts. -/
theorem EndComparisonEquivalence.sigma {ι : Type u} (X : ι → SSet.{u})
    (h : ∀ i, EndComparisonEquivalence (X i)) : EndComparisonEquivalence (∐ X) :=
  EndComparisonEquivalence.of_isColimit_of_isDiscrete (colimit.isColimit (Discrete.functor X))
    fun j ↦ h j.as

end Colimits

/-! ### Sequential colimits of monomorphisms -/

section Towers

private theorem hasSimplicialHomotopyInverse_of_limMap {K : Type} [SmallCategory K]
    {F G : K ⥤ SSet.{u}} [HasLimit F] [HasLimit G] (β : F ⟶ G) {cF : Cone F} (hF : IsLimit cF)
    {cG : Cone G} (hG : IsLimit cG) (φ : cF.pt ⟶ cG.pt)
    (hφ : ∀ k, φ ≫ cG.π.app k = cF.π.app k ≫ β.app k)
    (h : HasSimplicialHomotopyInverse (limMap β)) : HasSimplicialHomotopyInverse φ :=
  hasSimplicialHomotopyInverse_of_isIso_square (limMap β) φ
    (hF.conePointUniqueUpToIso (limit.isLimit F)).inv
    (hG.conePointUniqueUpToIso (limit.isLimit G)).inv
    (hG.hom_ext fun k ↦ by
      rw [Category.assoc, Category.assoc, IsLimit.conePointUniqueUpToIso_inv_comp, limit.cone_π,
        limMap_π, hφ, ← Category.assoc, IsLimit.conePointUniqueUpToIso_inv_comp, limit.cone_π]) h

/-- **Sequential colimit closure of GHN Proposition 5.1.** The end comparison property is
stable under sequential colimits of monomorphisms. Both sides turn the colimit into the limit
of a tower of Kan fibrations between Kan complexes. -/
theorem EndComparisonEquivalence.of_isColimit_nat {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) (hD : ∀ n, Mono (D.map (homOfLE (Nat.le_add_right n 1))))
    (h : ∀ n, EndComparisonEquivalence (D.obj n)) : EndComparisonEquivalence c.pt := by
  intro C _ Z E
  have hp := rightFibrations_twistedArrowProjection C
  refine hasSimplicialHomotopyInverse_of_limMap (endComparisonDiagramMap c Z E)
    (isLimitRightTransformationsCone hc Z E)
    (isLimitSectionSpaceCone (isColimitTwistedArrowCocone hc) _ _)
    (rightTransformationsToEnd Z E) (endComparisonDiagramMap_comm c Z E) ?_
  refine hasSimplicialHomotopyInverse_limMap_of_kanTowers _
    (fun n ↦ (inferInstance : (RightTransformations _ _).KanComplex))
    (fun n ↦ kanComplex_sectionSpaceDiagram_obj _ hp _ (op n))
    (fun n ↦ have := hD n; fibration_rightTransformationsDiagram_map c Z E _)
    (fun n ↦ ?_)
    (fun n ↦ hasSimplicialHomotopyInverse_endComparisonDiagramMap_app c Z E (op n) (h n))
  have := hD n
  have : Mono ((D ⋙ twistedArrowFunctor).map (homOfLE (Nat.le_add_right n 1))) :=
    (inferInstance : Mono (twistedArrowMap (D.map (homOfLE (Nat.le_add_right n 1)))))
  exact fibration_sectionSpaceDiagram_map _ hp _ _

/-- The end comparison property is stable under sequential colimits of monomorphisms. -/
theorem EndComparisonEquivalence.colimit_nat (F : ℕ ⥤ SSet.{u})
    (hF : ∀ ⦃m n : ℕ⦄ (f : m ⟶ n), Mono (F.map f))
    (h : ∀ n, EndComparisonEquivalence (F.obj n)) : EndComparisonEquivalence (colimit F) :=
  EndComparisonEquivalence.of_isColimit_nat (colimit.isColimit F) (fun _ ↦ hF _) h

end Towers

/-! ### Reduction to the standard simplices -/

/-- **Reduction of GHN Proposition 5.1 to the standard simplices.** If the end comparison is a
simplicial homotopy equivalence for diagrams indexed by the standard simplices of positive
dimension, then it is one for diagrams indexed by every simplicial set. The case `Δ[0]` is
`endComparisonEquivalence_stdSimplex_zero`, and the closure properties are
`EndComparisonEquivalence.sigma`, `EndComparisonEquivalence.of_isPushout` and
`EndComparisonEquivalence.colimit_nat`. -/
theorem endComparisonEquivalence_of_stdSimplex_succ
    (h : ∀ n : ℕ, EndComparisonEquivalence (Δ[n + 1] : SSet.{u})) (K : SSet.{u}) :
    EndComparisonEquivalence K :=
  endComparisonEquivalence_of_closure (fun _ X hX ↦ .sigma X hX)
    (fun n ↦ match n with
      | 0 => endComparisonEquivalence_stdSimplex_zero
      | n + 1 => h n)
    (fun hpo hf hX hX' hY ↦ .of_isPushout hpo hf hX hX' hY) (fun F hF hn ↦ .colimit_nat F hF hn) K

end

end HigherToposTheory.WeakExponentialLimit
