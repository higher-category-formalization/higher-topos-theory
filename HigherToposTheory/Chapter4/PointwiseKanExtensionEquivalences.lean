module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Invariance of pointwise relative left Kan extensions

[HTT Lemma 4.3.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=291),
printed pp. 273–274. Precomposition by comma evaluation restricts an equivalence
of ambient functors to their comma cones. For a commuting diagram of categorical
equivalences, the induced comma map is the comparison of the two literal
pullbacks of overcategory projections.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {A A' C C' D D' E E' S : SSet.{u}}

/-- A homotopy-category isomorphism between ambient functors restricts to
one between their actual comma cones at the same vertex. -/
def inducedCommaConeHomotopyIso (P : ObjectProperty C.HomotopyCategory)
    {F G : C ⟶ D} (e : HomotopyCategory.mk (functionSpaceVertexEquiv C D F) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv C D G)) (x : C _⦋0⦌) :
    HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (inducedCommaCone P F x)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (inducedCommaCone P G x)) := by
  let a := linkEvaluation (fullSubcategory C P).ι (SSet.yonedaEquiv.symm x)
  let Q := SSet.mapHomotopyCategory ((pre a).app D)
  have hF : Q.obj (HomotopyCategory.mk (functionSpaceVertexEquiv C D F)) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (inducedCommaCone P F x)) := by
    dsimp only [Q]
    rw [mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_pre]
  have hG : Q.obj (HomotopyCategory.mk (functionSpaceVertexEquiv C D G)) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (inducedCommaCone P G x)) := by
    dsimp only [Q]
    rw [mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_pre]
  exact (eqToIso hF.symm) ≪≫ Q.mapIso e ≪≫ eqToIso hG

/-- **HTT Lemma 4.3.2.6(1).** Equivalent ambient functors have the same pointwise
relative left Kan extension property along the same full inclusion. -/
theorem isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso
    [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (p : D ⟶ E) [InnerFibration p]
    {F G : C ⟶ D} (e : HomotopyCategory.mk (functionSpaceVertexEquiv C D F) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv C D G)) :
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory C P).ι ≫ F) p (F ≫ p) F ↔
      IsPointwiseRelativeLeftKanExtension P ((fullSubcategory C P).ι ≫ G) p (G ≫ p) G := by
  have h (x : C _⦋0⦌) : IsRelativeColimitDiagram p (inducedCommaCone P F x) ↔
      IsRelativeColimitDiagram p (inducedCommaCone P G x) := by
    rw [isRelativeColimitDiagram_iff_relativeColimits,
      isRelativeColimitDiagram_iff_relativeColimits]
    exact isRelativeColimitDiagram_iff_of_homotopyIso p (inducedCommaConeHomotopyIso P e x)
  exact ⟨fun hF ↦ ⟨rfl, rfl, fun x ↦ (h x).1 (hF.pointwise x)⟩,
    fun hG ↦ ⟨rfl, rfl, fun x ↦ (h x).2 (hG.pointwise x)⟩⟩

section LinkComparison

variable {i : A ⟶ C} {i' : A' ⟶ C'} {g₀ : A ⟶ A'} {g : C ⟶ C'}
variable {σ : S ⟶ C} {τ : S ⟶ C'}

/-- The actual relative link comparison for a commuting square of inclusions,
using the specified postcomposition of the diagram. -/
def linkPostcomp (w : i ≫ g = g₀ ≫ i') (h : σ ≫ g = τ) :
    relativeLink i σ ⟶ relativeLink i' τ := by
  subst τ
  refine pullback.lift (pullback.fst _ _ ≫ simplicialOvercategoryPostcomp σ g)
    (linkProjection i σ ≫ g₀) ?_
  rw [Category.assoc, simplicialOvercategoryPostcomp_projection, ← Category.assoc,
    pullback.condition, Category.assoc, w, Category.assoc]

@[reassoc (attr := simp)]
theorem linkPostcomp_projection (w : i ≫ g = g₀ ≫ i') (h : σ ≫ g = τ) :
    linkPostcomp w h ≫ linkProjection i' τ = linkProjection i σ ≫ g₀ := by
  subst τ
  exact pullback.lift_snd _ _ _

@[reassoc]
theorem linkPostcomp_evaluation (w : i ≫ g = g₀ ≫ i') (h : σ ≫ g = τ) :
    simplicialJoinBifunctor.map (linkPostcomp w h ×ₘ 𝟙 S) ≫ linkEvaluation i' τ =
      linkEvaluation i σ ≫ g := by
  subst τ
  rw [linkEvaluation_on_probe, linkPostcomp, pullback.lift_fst, simplicialOvercategoryHomEquiv_postcomp]
  have he := linkEvaluation_on_probe i σ (𝟙 (relativeLink i σ))
  rw [← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp, Category.id_comp] at he
  rw [he]

/-- A commuting square of categorical equivalences on the shapes induces
a categorical equivalence on the actual relative links. -/
theorem categoricalEquivalences_linkPostcomp
    [A.Quasicategory] [A'.Quasicategory] [C.Quasicategory] [C'.Quasicategory]
    (w : i ≫ g = g₀ ≫ i') (h : σ ≫ g = τ)
    (hg₀ : SSet.categoricalEquivalences g₀) (hg : SSet.categoricalEquivalences g) :
    SSet.categoricalEquivalences (linkPostcomp w h) := by
  subst τ
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection σ) i).flip
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection (σ ≫ g)) i').flip
    (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection σ))
    (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection (σ ≫ g)))
    w (simplicialOvercategoryPostcomp_projection σ g).symm hg₀ hg
    (categoricalEquivalences_simplicialOvercategoryPostcomp σ g hg)
    (linkPostcomp_projection w rfl) (pullback.lift_fst _ _ _)

end LinkComparison

private theorem isRightAnodyne_of_mono_categoricalEquivalence {X Y : SSet.{u}} [Y.Quasicategory]
    (j : X ⟶ Y) [Mono j] (hj : SSet.categoricalEquivalences j) : IsRightAnodyne j := by
  intro U V p hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  let q := pullback.snd p b
  have hq : IsRightFibration q := (isRightFibration_iff_rightFibrations q).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback p b) ((isRightFibration_iff_rightFibrations p).1 hp))
  let liftSq : CommSq (pullback.lift a j sq.w) j q (𝟙 Y) := ⟨by simp [q]⟩
  have hqCat := SSet.categoricalFibrations_of_quasicategoryIsofibrations
    (quasicategoryIsofibrations_of_isRightFibration hq)
  obtain ⟨l⟩ := ((hqCat j ⟨inferInstance, hj⟩).sq_hasLift liftSq).exists_lift
  refine ⟨⟨⟨l.l ≫ pullback.fst p b, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, l.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (l.l ≫ q) ≫ b = b
    rw [l.fac_right, Category.id_comp]

private theorem isCofinal_of_categoricalEquivalence {X Y : SSet.{u}} [Y.Quasicategory]
    (f : X ⟶ Y) (hf : SSet.categoricalEquivalences f) : IsCofinal f := by
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f
  let : Mono d.i := d.hi
  have hTriv : trivialKanFibrations d.p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact d.hp
  let : InnerFibration d.p := ⟨fun _ _ k hk ↦ d.hp k (innerHornInclusions_le_monomorphisms k hk)⟩
  let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
  have hi : SSet.categoricalEquivalences d.i := SSet.categoricalEquivalences.of_postcomp d.i d.p
    (SSet.categoricalEquivalence_of_rlp_monomorphisms d.hp) (d.fac.symm ▸ hf)
  rw [← d.fac]
  exact (isCofinal_of_isRightAnodyne (isRightAnodyne_of_mono_categoricalEquivalence d.i hi)).comp
    (isCofinal_of_trivialKanFibrations hTriv)

private theorem quasicategory_relativeLink [A.Quasicategory] [C.Quasicategory]
    (i : A ⟶ C) (σ : S ⟶ C) : (relativeLink i σ).Quasicategory :=
  (SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection σ) i)
    (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection σ))).1

section CommaComparison

variable {P : ObjectProperty C.HomotopyCategory} {P' : ObjectProperty C'.HomotopyCategory}
variable {g₀ : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory C' P' : SSet.{u})}
variable {g : C ⟶ C'}

private theorem vertexMap_postcomp (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm x ≫ g = SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) x) := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The map between the actual full-subcategory comma shapes at a chosen
vertex and its image under the ambient functor. -/
def commaLinkMap (w : (fullSubcategory C P).ι ≫ g = g₀ ≫ (fullSubcategory C' P').ι)
    (x : C _⦋0⦌) : commaLink P x ⟶ commaLink P' (g.app (op ⦋0⦌) x) :=
  linkPostcomp w (vertexMap_postcomp x)

theorem categoricalEquivalences_commaLinkMap [C.Quasicategory] [C'.Quasicategory]
    (w : (fullSubcategory C P).ι ≫ g = g₀ ≫ (fullSubcategory C' P').ι)
    (hg₀ : SSet.categoricalEquivalences g₀) (hg : SSet.categoricalEquivalences g)
    (x : C _⦋0⦌) : SSet.categoricalEquivalences (commaLinkMap w x) := by
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P
  let : (fullSubcategory C' P' : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P'
  exact categoricalEquivalences_linkPostcomp w (vertexMap_postcomp x) hg₀ hg

/-- The square of actual induced comma cones commutes strictly, including the
apex and the whole restriction of the original diagram. -/
theorem commaLinkMap_inducedCommaCone
    (w : (fullSubcategory C P).ι ≫ g = g₀ ≫ (fullSubcategory C' P').ι)
    {F : C ⟶ D} {F' : C' ⟶ D'} {d : D ⟶ D'} (wF : F ≫ d = g ≫ F') (x : C _⦋0⦌) :
    simplicialJoinBifunctor.map (commaLinkMap w x ×ₘ 𝟙 Δ[0]) ≫ inducedCommaCone P' F'
      (g.app (op ⦋0⦌) x) = inducedCommaCone P F x ≫ d := by
  change simplicialJoinBifunctor.map (linkPostcomp w (vertexMap_postcomp x) ×ₘ 𝟙 Δ[0]) ≫
      (linkEvaluation (fullSubcategory C' P').ι (SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) x)) ≫ F') =
    (linkEvaluation (fullSubcategory C P).ι (SSet.yonedaEquiv.symm x) ≫ F) ≫ d
  rw [linkPostcomp_evaluation_assoc, Category.assoc, wF]

variable [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory] [D'.Quasicategory]
  [E.Quasicategory] [E'.Quasicategory]
variable {F : C ⟶ D} {F' : C' ⟶ D'} {d : D ⟶ D'} {e : E ⟶ E'}
variable {p : D ⟶ E} {p' : D' ⟶ E'} [InnerFibration p] [InnerFibration p']

/-- In a square of equivalences, the transported pointwise test at the image
vertex uses the same relative colimit comparison as the original test. -/
theorem isRelativeColimitDiagram_inducedCommaCone_iff_of_categoricalEquivalences
    (w : (fullSubcategory C P).ι ≫ g = g₀ ≫ (fullSubcategory C' P').ι)
    (wF : F ≫ d = g ≫ F') (wp : p ≫ e = d ≫ p')
    (hg₀ : SSet.categoricalEquivalences g₀) (hg : SSet.categoricalEquivalences g)
    (hd : SSet.categoricalEquivalences d) (he : SSet.categoricalEquivalences e) (x : C _⦋0⦌) :
    IsRelativeColimitDiagram p (inducedCommaCone P F x) ↔
      IsRelativeColimitDiagram p' (inducedCommaCone P' F' (g.app (op ⦋0⦌) x)) := by
  let y := g.app (op ⦋0⦌) x
  let : (fullSubcategory C' P' : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P'
  let : (commaLink P' y).Quasicategory :=
    quasicategory_relativeLink (fullSubcategory C' P').ι (SSet.yonedaEquiv.symm y)
  have hk : IsCofinal (commaLinkMap w x) :=
    isCofinal_of_categoricalEquivalence _ (categoricalEquivalences_commaLinkMap w hg₀ hg x)
  rw [isRelativeColimitDiagram_iff_relativeColimits, isRelativeColimitDiagram_iff_relativeColimits]
  have htarget : HigherToposTheory.IsRelativeColimitDiagram p (inducedCommaCone P F x) ↔
      HigherToposTheory.IsRelativeColimitDiagram p' (inducedCommaCone P F x ≫ d) :=
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences
      wp hd he _
  have hshape : HigherToposTheory.IsRelativeColimitDiagram p' (inducedCommaCone P' F' y) ↔
      HigherToposTheory.IsRelativeColimitDiagram p'
        (simplicialJoinBifunctor.map (commaLinkMap w x ×ₘ 𝟙 Δ[0]) ≫ inducedCommaCone P' F' y) :=
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p' hk _
  rw [commaLinkMap_inducedCommaCone w wF] at hshape
  exact htarget.trans hshape.symm

/-- **HTT Lemma 4.3.2.6(2).** A commuting diagram of categorical equivalences
on the full subcategories, ambient domains, targets, and bases preserves and
reflects the pointwise relative left Kan extension property. -/
theorem isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences
    (w : (fullSubcategory C P).ι ≫ g = g₀ ≫ (fullSubcategory C' P').ι)
    (wF : F ≫ d = g ≫ F') (wp : p ≫ e = d ≫ p')
    (hg₀ : SSet.categoricalEquivalences g₀) (hg : SSet.categoricalEquivalences g)
    (hd : SSet.categoricalEquivalences d) (he : SSet.categoricalEquivalences e) :
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory C P).ι ≫ F) p (F ≫ p) F ↔
      IsPointwiseRelativeLeftKanExtension P' ((fullSubcategory C' P').ι ≫ F') p' (F' ≫ p') F' := by
  have hX := isRelativeColimitDiagram_inducedCommaCone_iff_of_categoricalEquivalences
    w wF wp hg₀ hg hd he
  constructor
  · intro h
    refine ⟨rfl, rfl, fun y ↦ ?_⟩
    let : (SSet.mapHomotopyCategory g).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hg
    obtain ⟨z, ⟨a⟩⟩ :=
      Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory g) (HomotopyCategory.mk y)
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    have hxy : HomotopyCategory.mk (g.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y := a
    exact (isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalentVertices P' p' F' hxy).1
      ((hX x).1 (h.pointwise x))
  · intro h
    exact ⟨rfl, rfl, fun x ↦ (hX x).2 (h.pointwise (g.app (op ⦋0⦌) x))⟩

end CommaComparison

end

end HigherToposTheory.PointwiseKanExtension
