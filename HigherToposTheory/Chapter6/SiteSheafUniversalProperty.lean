module

public import HigherToposTheory.Chapter6.SheafUniversalProperty
public import HigherToposTheory.Chapter6.SheafPushforwardCriterion
public import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
public import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.SaturatedPullbackStability
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
import HigherToposTheory.Chapter6.LeftExactLocalizations
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter6.PresheafRightAdjoints
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.DirectImageStalks
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.GeneratedSieveImage
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.SliceEssentialImageReduction
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

/-!
# Sheaves on a site: universal property (HTT Proposition 6.2.3.20)

Let `X` be an ∞-topos and `C` a small ∞-category with a Grothendieck topology `J`. Let
`L : P(C) → Shv(C)` be a left adjoint to the inclusion and `j : C → P(C)` the Yoneda embedding.
Composition with `L ∘ j` is a fully faithful functor `Fun^*(Shv(C), X) → Fun(C, X)`; when `C`
admits finite limits its essential image consists of the functors `f` which are (1) left exact
and (2) carry every family `{C_α → C}` generating a covering sieve to an effective epimorphism
`∐ f(C_α) → f(C)`.

## Main statements

- `isFullyFaithful_sheafYonedaRestriction_sheaves`: full faithfulness.
- `mem_essImage_sheafYonedaRestriction_sheaves_iff`: the essential image.
- `sheafYonedaRestriction_universalProperty`: both together.
- `CoveringCondition`: condition (2).
- `isLeftExact_and_coveringCondition_yoneda_comp`: the sheafified Yoneda embedding satisfies
  (1) and (2).

## Proof

As in the printed proof, `J` factors through the restriction of `Fun^*(P(C), X)` along `j`
(Proposition 6.1.5.2, `Chapter6/SheafUniversalProperty`). For a left exact small-colimit-
preserving `F : P(C) → X`, `F` factors through `L` exactly when its right adjoint lands in
`Shv(C)`; by Lemma 6.2.3.19 (`SheafPushforwardCriterion`) this is condition (2) for `F ∘ j`.
The left exactness of `L` is Proposition 6.2.2.7, and the Giraud axioms of `X` come from
HTT Theorem 6.1.0.6.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.SiteSheafUniversalProperty

noncomputable section

open PresheafAmbient DisjointCoproductPullback

/-! ### Giraud's axioms in an ∞-topos -/

/-- An ∞-topos satisfies colimit descent (HTT Theorem 6.1.3.9(4)). -/
theorem hasColimitDescent {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    HasColimitDescent.{u, max (u + 1) v} X :=
  fun _ _ _ hq hK ↦ hX.isColimitDiagram_iff_isCartesianTransformation hq hK

/-- The four properties of an ∞-topos which the proof of HTT Proposition 6.1.5.2 uses: small
colimits, universality of small colimits, disjoint coproducts and effective groupoid objects. -/
theorem giraud {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    AdmitsSmallColimits.{u} X ∧ HasSmallUniversalColimits.{max (u + 1) v, u} X ∧
      HasDisjointCoproducts X ∧
      ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U := by
  let : X.Quasicategory := hX.quasicategory_ambient
  have hp := CartesianSquares.isCartesianFibration_arrowTarget_of_isInfinityTopos hX
  exact ⟨hX.admitsSmallColimits, InfinityToposIsSemitopos.hasSmallUniversalColimits_of_isInfinityTopos hX,
    (hasColimitDescent hX).hasDisjointCoproducts hp hX.admitsSmallColimits,
    (hasColimitDescent hX).isEffectiveGroupoid hX.admitsSmallColimits⟩

/-! ### The ∞-category of sheaves

`SiteSheaves.sheavesOnSite J` (HTT Definition 6.2.2.6) is a full subcategory of the printed
presheaves `presheaves C`. The universal property of `P(C)` (`Chapter6/SheafUniversalProperty`)
uses the isomorphic model `PresheafAmbient.presheaves.{u, u + 1} C`. `sheaves J` is the full
subcategory of that model on the same sheaves. -/

section Sheaves

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- A vertex of `PresheafAmbient.presheaves.{u, u + 1} C` is a sheaf when the presheaf it lifts
is in `SiteSheaves.sheavesOnSite J`. -/
def sheafProperty : ObjectProperty (PresheafAmbient.presheaves.{u, u + 1} C).HomotopyCategory :=
  fun z ↦ ULift.down (HomotopyCategory.objEquiv z) ∈ (SiteSheaves.sheavesOnSite J).obj (op ⦋0⦌)

/-- `Shv(C) ⊆ P(C)`: the full subcategory of `PresheafAmbient.presheaves.{u, u + 1} C` spanned
by the sheaves (HTT Definition 6.2.2.6). -/
abbrev sheaves : (PresheafAmbient.presheaves.{u, u + 1} C).Subcomplex :=
  fullSubcategory _ (sheafProperty J)

instance : (sheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _

theorem mem_sheaves_iff (x : (PresheafAmbient.presheaves.{u, u + 1} C) _⦋0⦌) :
    x ∈ (sheaves J).obj (op ⦋0⦌) ↔ ULift.down x ∈ (SiteSheaves.sheavesOnSite J).obj (op ⦋0⦌) :=
  mem_fullSubcategory_obj_zero _ x

/-- The comparison of `sheaves J` with `siteSheaves J`. -/
def sheavesToSiteSheaves : (sheaves J : SSet.{u + 1}) ⟶ (siteSheaves J : SSet.{u + 1}) :=
  Subcomplex.lift ((sheaves J).ι ≫ (SheafPushforwardCriterion.presheavesIso C).hom)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have h := (mem_sheaves_iff J _).1 x.2
      rw [← siteSheaves_eq_sheavesOnSite] at h
      exact (mem_fullSubcategory_obj_zero _ _).1 h)

/-- The comparison of `siteSheaves J` with `sheaves J`. -/
def siteSheavesToSheaves : (siteSheaves J : SSet.{u + 1}) ⟶ (sheaves J : SSet.{u + 1}) :=
  Subcomplex.lift ((siteSheaves J).ι ≫ (SheafPushforwardCriterion.presheavesIso C).inv)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have h : x.1 ∈ (SiteSheaves.sheavesOnSite J).obj (op ⦋0⦌) :=
        siteSheaves_eq_sheavesOnSite J ▸ x.2
      exact h)

@[reassoc (attr := simp)]
theorem sheavesToSiteSheaves_ι :
    sheavesToSiteSheaves J ≫ (siteSheaves J).ι =
      (sheaves J).ι ≫ (SheafPushforwardCriterion.presheavesIso C).hom :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem siteSheavesToSheaves_ι :
    siteSheavesToSheaves J ≫ (sheaves J).ι =
      (siteSheaves J).ι ≫ (SheafPushforwardCriterion.presheavesIso C).inv :=
  Subcomplex.lift_ι _ _

/-- `sheaves J` and `siteSheaves J` are isomorphic. -/
def sheavesIso : (sheaves J : SSet.{u + 1}) ≅ (siteSheaves J : SSet.{u + 1}) where
  hom := sheavesToSiteSheaves J
  inv := siteSheavesToSheaves J
  hom_inv_id := by
    rw [← cancel_mono (sheaves J).ι]
    simp
  inv_hom_id := by
    rw [← cancel_mono (siteSheaves J).ι]
    simp

/-- Every left adjoint of `siteSheaves J ⊆ presheaves C` is left exact (HTT Proposition 6.2.2.7
and HTT Corollary 6.2.1.6). -/
theorem isLeftExact_of_isQuasicategoryLeftAdjoint_siteSheaves
    {L₀ : presheaves C ⟶ (siteSheaves J : SSet.{u + 1})}
    (hL₀ : IsQuasicategoryLeftAdjoint L₀ (siteSheaves J).ι) : IsLeftExact L₀ := by
  obtain ⟨L₁, hL₁, hTop⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  refine (isLeftExact_iff_isPullbackStable_invertedArrows L₀ (presheaves_hasFiniteLimits C)
    (isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL₀)).2 ?_
  rw [invertedArrows_sheafification_eq_stronglySaturatedClosure J hL₀,
    ← invertedArrows_sheafification_eq_stronglySaturatedClosure J hL₁]
  exact hTop.pullbackStable

/-- The inclusion `Shv(C) ⊆ P(C)` has a left adjoint (HTT Proposition 6.2.2.7). -/
theorem exists_isQuasicategoryLeftAdjoint :
    ∃ L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheaves J).ι := by
  obtain ⟨L₁, hL₁, -⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  let e := SheafPushforwardCriterion.presheavesIso C
  refine ⟨e.hom ≫ L₁ ≫ (sheavesIso J).inv, hL₁.of_endpointIso e (sheavesIso J) ?_ ?_⟩
  · change e.hom ≫ L₁ = (e.hom ≫ L₁ ≫ (sheavesIso J).inv) ≫ (sheavesIso J).hom
    simp
  · exact sheavesToSiteSheaves_ι J

/-- Every left adjoint `L : P(C) → Shv(C)` of the inclusion is left exact (HTT Proposition
6.2.2.7 and HTT Corollary 6.2.1.6). -/
theorem isLeftExact_of_isQuasicategoryLeftAdjoint
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι) : IsLeftExact L := by
  let e := SheafPushforwardCriterion.presheavesIso C
  let L₀ := e.inv ≫ L ≫ (sheavesIso J).hom
  have hL₀ : IsQuasicategoryLeftAdjoint L₀ (siteSheaves J).ι :=
    hL.of_endpointIso e.symm (sheavesIso J).symm (by simp [L₀]) (siteSheavesToSheaves_ι J)
  have h : L = e.hom ≫ L₀ ≫ (sheavesIso J).inv := by simp [L₀]
  rw [h]
  exact (isLeftExact_of_isIso e.hom).comp
    ((isLeftExact_of_isQuasicategoryLeftAdjoint_siteSheaves J hL₀).comp
      (isLeftExact_of_isIso (sheavesIso J).inv))

/-- `Shv(C)` is an ∞-topos (HTT Proposition 6.2.2.7). -/
theorem isInfinityTopos_sheaves : IsInfinityTopos.{u, u + 1} (sheaves J : SSet.{u + 1}) :=
  IsInfinityTopos.of_iso (sheavesIso J) (isInfinityTopos_siteSheaves J)

end Sheaves

/-! ### Left exact functors out of `P(C)` which factor through `Shv(C)` -/

section Factorization

open RepresentableSubobjects GeneratedSieveImage LocalEquivalences

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

omit [C.Quasicategory] in
/-- A left adjoint `F₀` out of `P(C)` inverts `w` exactly when every value of its right adjoint
is local for `w`. -/
theorem isIso_map_edgeOfMap_iff {Y : SSet.{u + 1}} [Y.Quasicategory] {F₀ : presheaves C ⟶ Y}
    {G₀ : Y ⟶ presheaves C} (adj : IsQuasicategoryLeftAdjoint F₀ G₀)
    (w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :
    IsIso (homMk ((edgeOfMap w).map F₀)) ↔
      ∀ y : Y _⦋0⦌, IsEquivalenceEdge (representedEdge (G₀.app (op ⦋0⦌) y) w) := by
  rw [LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint adj (edgeOfMap w)]
  refine forall_congr' fun y ↦ ?_
  have h := isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose (edgeOfMap w)
    (G₀.app (op ⦋0⦌) y)
  rw [show SSet.yonedaEquiv.symm (edgeOfMap w).edge = w from Equiv.symm_apply_apply _ _] at h
  exact h.symm

/-- **The essential image of `J' : Fun^*(Shv(C), X) → Fun^*(P(C), X)`** (the step of the proof
of HTT Proposition 6.2.3.20 which uses HTT Lemma 6.2.3.19). Let `X` be an ∞-topos and
`F : P(C) → X` a left exact functor which preserves small colimits. Then `F ≃ L ∘ F'` for some
left exact small-colimit-preserving `F' : Shv(C) → X` if and only if, for every family of arrows
`C_α → C` which generates a covering sieve, `F` carries the induced map `∐ j(C_α) → j(C)` to an
effective epimorphism. -/
theorem exists_factorization_iff {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι)
    {F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X} (hF : PreservesSmallColimits.{u} F)
    (hFlex : IsLeftExact F) :
    (∃ F' : (sheaves J : SSet.{u + 1}) ⟶ X, PreservesSmallColimits.{u} F' ∧ IsLeftExact F' ∧
        AreHomotopic (L ≫ F') F) ↔
      ∀ (c : C _⦋0⦌) (A : Type u) (f : A → (pointSlice c) _⦋0⦌), generated f ∈ J.sieves c →
        ∀ Q : SheafPushforwardCriterion.ImageCoproductCone f F, IsEffectiveEpimorphism Q.arrow := by
  let : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨G, hG⟩ := exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos hX hF
  rw [← SheafPushforwardCriterion.mem_sheavesOnSite_iff_isEffectiveEpimorphism_imageCone J hX hG
    hFlex]
  let e := SheafPushforwardCriterion.presheavesIso C
  have hG₀ : IsQuasicategoryLeftAdjoint (e.inv ≫ F) (G ≫ e.hom) :=
    hG.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp)
  constructor
  · rintro ⟨F', -, -, hLF⟩ x
    refine (SiteSheaves.mem_sheavesOnSite_iff J _).2 fun w hw ↦ ?_
    have hL₀ : IsQuasicategoryLeftAdjoint (e.inv ≫ L) ((sheaves J).ι ≫ e.hom) :=
      hL.of_endpointIso e.symm (Iso.refl _) (by simp) (by simp)
    have h₁ : IsIso (homMk ((edgeOfMap w).map (e.inv ≫ L))) :=
      (isIso_map_edgeOfMap_iff hL₀ w).2 fun y ↦
        (SiteSheaves.mem_sheavesOnSite_iff J _).1 ((mem_sheaves_iff J _).1 y.2) w hw
    have h₂ : IsIso (homMk ((edgeOfMap w).map ((e.inv ≫ L) ≫ F'))) := by
      change IsIso ((mapHomotopyCategory F').map (homMk ((edgeOfMap w).map (e.inv ≫ L))))
      infer_instance
    have h₃ : IsIso (homMk ((edgeOfMap w).map (e.inv ≫ F))) := by
      refine ((hLF.comp_left e.inv).isIso_homMk_map_iff _).1 ?_
      rwa [← Category.assoc]
    exact (isIso_map_edgeOfMap_iff hG₀ w).1 h₃ x
  · intro h
    let G' : X ⟶ (sheaves J : SSet.{u + 1}) :=
      Subcomplex.lift G (range_le_fullSubcategory_of_vertices _ _ fun x ↦ h x)
    have hG' : G' ≫ (sheaves J).ι = G := Subcomplex.lift_ι _ _
    have hres : IsQuasicategoryLeftAdjoint ((sheaves J).ι ≫ F) G' :=
      IsQuasicategoryLeftAdjoint.restrict (by rw [hG']; exact hG)
    refine ⟨(sheaves J).ι ≫ F, fun q hq ↦ hres.isColimitDiagram_comp q hq, ?_, ?_⟩
    · exact IsKappaLeftExact.comp
        (hL.isLeftExact_right (isInfinityTopos_sheaves J).admitsFiniteColimits_op) hFlex
    · have hc := isQuasicategoryLeftAdjoint_comp L ((sheaves J).ι ≫ F) (sheaves J).ι G' hL hres
      rw [hG'] at hc
      exact hc.areHomotopic_of_commonRightAdjoint hG

end Factorization

/-! ### Condition (2) -/

section Condition

open RepresentableSubobjects GeneratedSieveImage

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- The source `C` of the printed functors `f : C → X`, lifted to the ambient universe. -/
abbrev siteSource (C : SSet.{u}) : SSet.{u + 1} :=
  PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C)

/-- A vertex of `C` as a vertex of `siteSource C`. -/
abbrev liftVertex (c : C _⦋0⦌) : (siteSource C) _⦋0⦌ := ULift.up (ULift.up c)

/-- An edge of `C` as an edge of `siteSource C`. -/
def liftEdge {a b : C _⦋0⦌} (e : Edge a b) : Edge (liftVertex a) (liftVertex b) :=
  Edge.mk (ULift.up (ULift.up e.edge))
    (congrArg (fun x : C _⦋0⦌ ↦ (ULift.up (ULift.up x) : (siteSource C) _⦋0⦌)) e.src_eq)
    (congrArg (fun x : C _⦋0⦌ ↦ (ULift.up (ULift.up x) : (siteSource C) _⦋0⦌)) e.tgt_eq)

omit [C.Quasicategory] in
@[simp]
theorem liftEdge_edge {a b : C _⦋0⦌} (e : Edge a b) :
    (liftEdge e).edge = ULift.up (ULift.up e.edge) := rfl

/-- The source `C_α` of the arrow `C_α → C` given by a vertex of `C_{/C}`. -/
abbrev sliceSource {c : C _⦋0⦌} (v : (pointSlice c) _⦋0⦌) : C _⦋0⦌ :=
  (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c)).app (op ⦋0⦌) v

/-- **Condition (2) of HTT Proposition 6.2.3.20.** For every family of arrows `v_α : C_α → C`,
indexed by a small set `A`, which generates a covering sieve on `C`, the morphism
`∐ f(C_α) → f(C)` with components `f(v_α)` is an effective epimorphism of `X`.

Here the coproduct is any coproduct diagram `q` on the discrete simplicial set `N(A)`, whose
summands are identified with the `f(C_α)` by equivalences `i_α`, and the morphism is any
`φ : ∐ f(C_α) → f(C)` whose restriction to the `α`-th summand is `f(v_α)` in the homotopy
category. Such a `φ` is unique up to homotopy (`IsCoproductDiagram.hom_ext`), and in an ∞-topos
the coproduct exists. -/
def CoveringCondition {X : SSet.{u + 1}} (f : siteSource C ⟶ X) : Prop :=
  ∀ (c : C _⦋0⦌) (A : Type u) (v : A → (pointSlice c) _⦋0⦌), generated v ∈ J.sieves c →
    ∀ (q : simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶ X),
      IsCoproductDiagram q →
      ∀ (i : ∀ a : ULift.{u + 1} A,
          HomotopyCategory.mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)) ≅
            HomotopyCategory.mk (f.app (op ⦋0⦌) (liftVertex (sliceSource (v a.down)))))
        (φ : Edge (colimitConeApex q) (f.app (op ⦋0⦌) (liftVertex c))),
        (∀ a, homMk (colimitConeLeg q (discreteVertex a)) ≫ homMk φ =
          (i a).hom ≫ homMk ((liftEdge (sliceArrow (v a.down))).map f)) →
        IsEffectiveEpimorphism φ

/-- Condition (2) is invariant under equivalence of functors. -/
theorem CoveringCondition.of_areHomotopic {X : SSet.{u + 1}} [X.Quasicategory]
    {f g : siteSource C ⟶ X} (h : AreHomotopic f g) (hf : CoveringCondition J f) :
    CoveringCondition J g := by
  obtain ⟨θ⟩ := h.nonempty_mapHomotopyCategory_iso
  let η (x : (siteSource C) _⦋0⦌) : HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) x) := θ.app (HomotopyCategory.mk x)
  have hη {x y : (siteSource C) _⦋0⦌} (e : Edge x y) :
      homMk (e.map f) ≫ (η y).hom = (η x).hom ≫ homMk (e.map g) :=
    θ.hom.naturality (homMk e)
  intro c A v hv q hq i φ hφ
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Edge (colimitConeApex q) (f.app (op ⦋0⦌) (liftVertex c)),
      homMk φ' = homMk φ ≫ (η (liftVertex c)).inv :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (x := HomotopyCategory.mk (colimitConeApex q))
      (y := HomotopyCategory.mk (f.app (op ⦋0⦌) (liftVertex c))) _
  have key := hf c A v hv q hq (fun a ↦ i a ≪≫ (η _).symm) φ' fun a ↦ by
    rw [hφ', ← Category.assoc, hφ a, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, hη, Iso.inv_hom_id_assoc]
  refine (isEffectiveEpimorphism_iff_of_areHomotopic
    (areHomotopic_of_commSq (Iso.refl _) (η (liftVertex c)) ?_)).1 key
  rw [hφ', Iso.refl_hom, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Condition

/-! ### Comparison with the form of condition (2) in HTT Lemma 6.2.3.19 -/

section Comparison

/-- Edges with the same underlying simplex have the same source. -/
theorem src_eq_of_edge_eq {D : SSet.{v}} {x y x' y' : D _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) : x = x' := by
  rw [← e.src_eq, h, e'.src_eq]

/-- Two triangles in the homotopy category agree when their edges agree. -/
theorem homMk_comp_eq_of_edge_eq {D : SSet.{v}} {x y z x' y' z' x'' : D _⦋0⦌} {l : Edge x y}
    {e : Edge y z} {m : Edge x z} {l' : Edge x' y'} {e' : Edge y' z'} {m' : Edge x'' z'}
    (hl : l.edge = l'.edge) (he : e.edge = e'.edge) (hm : m.edge = m'.edge) (hx : x' = x'')
    (h : homMk l ≫ homMk e = homMk m) :
    homMk l' ≫ homMk e' = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk m' := by
  subst hx
  obtain rfl : x = x' := by rw [← l.src_eq, hl, l'.src_eq]
  obtain rfl : y = y' := by rw [← l.tgt_eq, hl, l'.tgt_eq]
  obtain rfl : z = z' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  rw [← Edge.ext hl, ← Edge.ext he, ← Edge.ext hm, h, eqToHom_refl, Category.id_comp]

/-- The leg of a cocone in a point slice `D_{/y}`, followed by the arrow of the cone point, is the
arrow of the vertex, in the homotopy category of `D`. -/
theorem homMk_colimitConeLeg_comp_sliceArrow {K D : SSet.{v}} [D.Quasicategory] {y : D _⦋0⦌}
    (P : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ RepresentableSubobjects.pointSlice y)
    (k : K _⦋0⦌) :
    homMk (colimitConeLeg (P ≫ simplicialOvercategoryProjection _) k) ≫
        homMk (GeneratedSieveImage.sliceArrow (colimitConeApex P)) =
      homMk (GeneratedSieveImage.sliceArrow ((colimitConeDiagram P).app (op ⦋0⦌) k)) := by
  let E := (colimitConeLeg P k).ofEq (GeneratedSieveImage.overcategoryVertex_sliceArrow _).symm
    (GeneratedSieveImage.overcategoryVertex_sliceArrow _).symm
  have h : homMk (colimitConeLeg (P ≫ simplicialOvercategoryProjection _) k) =
      sourceHom (homMk E) := by
    rw [sourceHom_homMk]
    refine homMk_reindex (by rw [GeneratedSieveImage.overcategoryVertex_sliceArrow]; rfl)
      (by rw [GeneratedSieveImage.overcategoryVertex_sliceArrow]; rfl) ?_
    change _ = (simplicialOvercategoryProjection _).app _ (colimitConeLeg P k).edge
    rw [colimitConeLeg_edge, colimitConeLeg_edge, ← Category.assoc, ← Category.assoc,
      SSet.yonedaEquiv_comp, Category.assoc]
  rw [h]
  exact sourceHom_comp_homMk _

/-! #### Discrete simplicial sets -/

/-- The nerve of a discrete category on `B` is the constant simplicial set on `T ≃ B`. -/
def discreteNerveConstIso {B T : Type v} (σ : B ≃ T) :
    nerve (Discrete B) ≅ (SimplicialObject.const (Type v)).obj T where
  hom :=
    { app _ := TypeCat.ofHom fun F ↦ σ (F.obj 0).as
      naturality _ _ g := by
        ext F
        exact congrArg σ (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le _)))).symm }
  inv :=
    { app _ := TypeCat.ofHom fun t ↦ (Functor.const _).obj ⟨σ.symm t⟩
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n F i
    change σ.symm (σ (F.obj 0).as) = (F.obj i).as
    rw [Equiv.symm_apply_apply]
    have h := Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i)))
    exact h
  inv_hom_id := by
    ext n t
    exact σ.apply_symm_apply t

/-- A cocone over a constant simplicial set, as a cocone over the nerve of a discrete category. -/
def toCoproductDiagram {B T : Type v} (σ : B ≃ T) {X : SSet.{v}}
    (q : simplicialJoin ((SimplicialObject.const (Type v)).obj T) (Δ[0] : SSet.{v}) ⟶ X) :
    simplicialJoin (nerve (Discrete B)) (Δ[0] : SSet.{v}) ⟶ X :=
  simplicialJoinBifunctor.map ((discreteNerveConstIso σ).hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ q

variable {B T : Type v} (σ : B ≃ T) {X : SSet.{v}}
  (q : simplicialJoin ((SimplicialObject.const (Type v)).obj T) (Δ[0] : SSet.{v}) ⟶ X)

theorem isCoproductDiagram_toCoproductDiagram (hq : IsColimitDiagram q) :
    IsCoproductDiagram (toCoproductDiagram σ q) :=
  (isColimitDiagram_iff_of_iso (discreteNerveConstIso σ) q).1 hq

theorem colimitConeApex_toCoproductDiagram :
    colimitConeApex (toCoproductDiagram σ q) = colimitConeApex q := by
  unfold colimitConeApex toCoproductDiagram
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

theorem colimitConeLeg_toCoproductDiagram_edge (b : B) :
    (colimitConeLeg (toCoproductDiagram σ q) (discreteVertex b)).edge =
      (colimitConeLeg q (σ b)).edge := by
  rw [colimitConeLeg_edge, colimitConeLeg_edge, toCoproductDiagram,
    ← Category.assoc (simplicialJoinBifunctor.map _), simplicialJoin_map_comp_map, SSet.const_comp]
  rfl

end Comparison

section ImageComparison

open RepresentableSubobjects GeneratedSieveImage SheafPushforwardCriterion

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  {F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X} {c : C _⦋0⦌} {A : Type u}
  {v : A → (pointSlice c) _⦋0⦌}

/-- The index set of the coproducts of HTT Lemma 6.2.3.18 and Lemma 6.2.3.19, compared with
`ULift A`. -/
def indexULiftEquiv (A : Type u) : ULift.{u + 1} A ≃ Index.{u, u + 1} A :=
  Equiv.ulift.trans (indexEquiv.{u, u + 1} A).symm

@[simp]
theorem indexEquiv_indexULiftEquiv (a : ULift.{u + 1} A) :
    indexEquiv.{u, u + 1} A (indexULiftEquiv A a) = a.down :=
  (indexEquiv.{u, u + 1} A).apply_symm_apply _

/-- The coproduct of an `ImageCoproductCone`, as a coproduct diagram on `N(ULift A)`. -/
def imageDiagram (P : ImageCoproductCone v F) :
    simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶ X :=
  toCoproductDiagram (indexULiftEquiv A) (P.cone ≫ simplicialOvercategoryProjection _)

omit [C.Quasicategory] [X.Quasicategory] in
theorem isCoproductDiagram_imageDiagram (P : ImageCoproductCone v F) :
    IsCoproductDiagram (imageDiagram P) :=
  isCoproductDiagram_toCoproductDiagram _ _ P.colimit

/-- The induced arrow `∐ F j(C_α) → F j(C)` of an `ImageCoproductCone`, out of the cone point
of `imageDiagram`. -/
def imageDiagramArrow (P : ImageCoproductCone v F) :
    Edge (colimitConeApex (imageDiagram P))
      ((PresheafAmbient.yoneda.{u, u + 1} C ≫ F).app (op ⦋0⦌) (liftVertex c)) :=
  P.arrow.ofEq ((colimitConeApex_toCoproductDiagram _ _).trans
    (SSet.yonedaEquiv_comp (simplicialRightConePoint.app _ ≫ P.cone) _)).symm rfl

omit [C.Quasicategory] [X.Quasicategory] in
theorem sliceArrow_imageVertex_edge (P : ImageCoproductCone v F)
    (a : ULift.{u + 1} A) :
    (sliceArrow ((colimitConeDiagram P.cone).app (op ⦋0⦌) (indexULiftEquiv A a))).edge =
      ((liftEdge (sliceArrow (v a.down))).map (PresheafAmbient.yoneda.{u, u + 1} C ≫ F)).edge := by
  have hb : (colimitConeDiagram P.cone).app (op ⦋0⦌) (indexULiftEquiv A a) =
      (HigherToposTheory.pointSliceMap F (representable.{u, u + 1} c)).app (op ⦋0⦌)
        (yonedaSliceVertex.{u, u + 1} c (v a.down)) := by
    have h := congrArg (fun g ↦ g.app (op ⦋0⦌) (indexULiftEquiv A a)) P.base
    refine h.trans ?_
    change (HigherToposTheory.pointSliceMap F _).app _ ((yonedaDiagram.{u, u + 1} v).app _ _) = _
    rw [yonedaDiagram_app_zero, indexEquiv_indexULiftEquiv]
  rw [hb]
  exact (sliceArrow_map F _).trans (by rw [yonedaSliceVertex_arrow]; rfl)

omit [C.Quasicategory] [X.Quasicategory] in
theorem imageSummand_eq (P : ImageCoproductCone v F) (a : ULift.{u + 1} A) :
    (colimitConeDiagram (imageDiagram P)).app (op ⦋0⦌) (discreteVertex a) =
      (PresheafAmbient.yoneda.{u, u + 1} C ≫ F).app (op ⦋0⦌)
        (liftVertex (sliceSource (v a.down))) :=
  (src_eq_of_edge_eq (colimitConeLeg (imageDiagram P) (discreteVertex a))
      (colimitConeLeg (P.cone ≫ simplicialOvercategoryProjection _) (indexULiftEquiv A a))
      (colimitConeLeg_toCoproductDiagram_edge _ _ _)).trans
    (src_eq_of_edge_eq (sliceArrow _) _ (sliceArrow_imageVertex_edge P a))

omit [C.Quasicategory] in
/-- The `α`-th leg of the coproduct followed by the induced arrow is `F j(v_α)`. -/
theorem imageLeg_comp_diagramArrow (P : ImageCoproductCone v F)
    (a : ULift.{u + 1} A) :
    homMk (colimitConeLeg (imageDiagram P) (discreteVertex a)) ≫ homMk (imageDiagramArrow P) =
      eqToHom (congrArg HomotopyCategory.mk (imageSummand_eq P a)) ≫
        homMk ((liftEdge (sliceArrow (v a.down))).map (PresheafAmbient.yoneda.{u, u + 1} C ≫ F)) :=
  homMk_comp_eq_of_edge_eq
    (l := colimitConeLeg (P.cone ≫ simplicialOvercategoryProjection _) (indexULiftEquiv A a))
    (e := sliceArrow (colimitConeApex P.cone))
    (m := sliceArrow ((colimitConeDiagram P.cone).app (op ⦋0⦌) (indexULiftEquiv A a)))
    (l' := colimitConeLeg (imageDiagram P) (discreteVertex a)) (e' := imageDiagramArrow P)
    (m' := (liftEdge (sliceArrow (v a.down))).map (PresheafAmbient.yoneda.{u, u + 1} C ≫ F))
    (colimitConeLeg_toCoproductDiagram_edge (indexULiftEquiv A) _ a).symm rfl
    (sliceArrow_imageVertex_edge P a) (imageSummand_eq P a)
    (homMk_colimitConeLeg_comp_sliceArrow P.cone (indexULiftEquiv A a))

/-- Condition (2) for `F ∘ j` gives the condition of HTT Lemma 6.2.3.19 for `F`. -/
theorem isEffectiveEpimorphism_arrow_of_coveringCondition
    (J : InfinityGrothendieckTopology C)
    (hF : CoveringCondition J (PresheafAmbient.yoneda.{u, u + 1} C ≫ F))
    (hv : generated v ∈ J.sieves c) (P : ImageCoproductCone v F) :
    IsEffectiveEpimorphism P.arrow := by
  have h := hF c A v hv (imageDiagram P) (isCoproductDiagram_imageDiagram P)
    (fun a ↦ eqToIso (congrArg HomotopyCategory.mk (imageSummand_eq P a))) (imageDiagramArrow P)
    (imageLeg_comp_diagramArrow P)
  exact (edge_ofEq_iff (fun _ _ e ↦ IsEffectiveEpimorphism e) _ _ _).1 h

omit [C.Quasicategory] in
/-- The condition of HTT Lemma 6.2.3.19 for `F` at one family gives condition (2) for `F ∘ j`
at that family. -/
theorem isEffectiveEpimorphism_of_isEffectiveEpimorphism_arrow
    (hX : ConnectivityAmbient X) (P : ImageCoproductCone v F)
    (hP : IsEffectiveEpimorphism P.arrow)
    (q : simplicialJoin (nerve (Discrete (ULift.{u + 1} A))) (Δ[0] : SSet.{u + 1}) ⟶ X)
    (i : ∀ a : ULift.{u + 1} A,
      HomotopyCategory.mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)) ≅
        HomotopyCategory.mk ((PresheafAmbient.yoneda.{u, u + 1} C ≫ F).app (op ⦋0⦌)
          (liftVertex (sliceSource (v a.down)))))
    (φ : Edge (colimitConeApex q)
      ((PresheafAmbient.yoneda.{u, u + 1} C ≫ F).app (op ⦋0⦌) (liftVertex c)))
    (hφ : ∀ a, homMk (colimitConeLeg q (discreteVertex a)) ≫ homMk φ =
      (i a).hom ≫ homMk ((liftEdge (sliceArrow (v a.down))).map
        (PresheafAmbient.yoneda.{u, u + 1} C ≫ F))) :
    IsEffectiveEpimorphism φ := by
  obtain ⟨ψ, hψ⟩ := (isCoproductDiagram_imageDiagram P).exists_leg_comp (T := colimitConeApex q) fun a ↦
    eqToHom (congrArg HomotopyCategory.mk (imageSummand_eq P a)) ≫ (i a).inv ≫
      homMk (colimitConeLeg q (discreteVertex a))
  obtain ⟨ψe, hψe⟩ : ∃ ψe : Edge (colimitConeApex (imageDiagram P)) (colimitConeApex q), homMk ψe = ψ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (x := HomotopyCategory.mk (colimitConeApex (imageDiagram P)))
      (y := HomotopyCategory.mk (colimitConeApex q)) ψ
  have hcomp : homMk ψe ≫ homMk φ = homMk (imageDiagramArrow P) := by
    rw [hψe]
    refine (isCoproductDiagram_imageDiagram P).hom_ext fun a ↦ ?_
    rw [← Category.assoc, hψ, imageLeg_comp_diagramArrow P, Category.assoc, Category.assoc, hφ,
      Iso.inv_hom_id_assoc]
  exact hX.isEffectiveEpimorphism_of_comp hcomp
    ((edge_ofEq_iff (fun _ _ e ↦ IsEffectiveEpimorphism e) _ _ _).2 hP)

/-- For a small-colimit-preserving left exact `F : P(C) → X` into an ∞-topos, the condition of
HTT Lemma 6.2.3.19 on the images of the coproducts of covering families is condition (2) of
HTT Proposition 6.2.3.20 for `F ∘ j`. -/
theorem forall_isEffectiveEpimorphism_iff_coveringCondition (J : InfinityGrothendieckTopology C)
    (hX : IsInfinityTopos.{u, u + 1} X) (hF : PreservesSmallColimits.{u} F) :
    (∀ (c : C _⦋0⦌) (A : Type u) (f : A → (pointSlice c) _⦋0⦌), generated f ∈ J.sieves c →
        ∀ Q : ImageCoproductCone f F, IsEffectiveEpimorphism Q.arrow) ↔
      CoveringCondition J (PresheafAmbient.yoneda.{u, u + 1} C ≫ F) := by
  constructor
  · intro h c A v hv q _ i φ hφ
    obtain ⟨G, hG⟩ := exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos hX hF
    let P := imageCone hG (coproductCone.{u, u + 1} v)
    exact isEffectiveEpimorphism_of_isEffectiveEpimorphism_arrow hX.connectivityAmbient P
      (h c A v hv P) q i φ hφ
  · intro h c A v hv P
    exact isEffectiveEpimorphism_arrow_of_coveringCondition J h hv P

end ImageComparison

/-! ### HTT Proposition 6.2.3.20 -/

section Main

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
  {X : SSet.{u + 1}} [X.Quasicategory]
  {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1})}

/-- **HTT Proposition 6.2.3.20**, full faithfulness. Let `C` be a small ∞-category with a
Grothendieck topology, let `L : P(C) → Shv(C)` be a left adjoint to the inclusion, and let `X`
be an ∞-topos. Composition with `L ∘ j` is a fully faithful functor
`Fun^*(Shv(C), X) → Fun(C, X)`. -/
theorem isFullyFaithful_sheafYonedaRestriction_sheaves
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι) (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (sheafYonedaRestriction L X) :=
  isFullyFaithful_sheafYonedaRestriction hL (isFullyFaithful_fullSubcategory_ι _)
    (giraud hX).1

/-- **HTT Proposition 6.2.3.20**, essential image. Let `C` be a small ∞-category which admits
finite limits, equipped with a Grothendieck topology, let `L : P(C) → Shv(C)` be a left adjoint
to the inclusion, and let `X` be an ∞-topos. A functor `f : C → X` lies in the essential image
of composition with `L ∘ j` on `Fun^*(Shv(C), X)` if and only if (1) `f` is left exact and
(2) for every covering family `{C_α → C}`, the induced map `∐ f(C_α) → f(C)` is an effective
epimorphism (`CoveringCondition`). -/
theorem mem_essImage_sheafYonedaRestriction_sheaves_iff (hC : AdmitsFiniteColimits C.op)
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : siteSource C ⟶ X) :
    (mapHomotopyCategory (sheafYonedaRestriction L X)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔
      IsLeftExact f ∧ CoveringCondition J f := by
  obtain ⟨hCol, hUniv, hDis, hEff⟩ := giraud hX
  exact mem_essImage_sheafYonedaRestriction_iff hC hL
    (isLeftExact_of_isQuasicategoryLeftAdjoint J hL) hCol hUniv hDis hEff
    (CoveringCondition J) (fun h hf ↦ CoveringCondition.of_areHomotopic J h hf)
    (fun F hF hFlex ↦ (exists_factorization_iff J hX hL hF hFlex).trans
      (forall_isEffectiveEpimorphism_iff_coveringCondition J hX hF)) f

/-- **HTT Proposition 6.2.3.20**. Let `C` be a small ∞-category which admits finite limits,
equipped with a Grothendieck topology, let `L : P(C) → Shv(C)` be a left adjoint to the
inclusion, and let `X` be an ∞-topos. Composition with `L ∘ j` induces a fully faithful functor
`Fun^*(Shv(C), X) → Fun(C, X)` whose essential image consists of the functors `f` which are
(1) left exact and (2) carry every covering family `{C_α → C}` to an effective epimorphism
`∐ f(C_α) → f(C)`. -/
theorem sheafYonedaRestriction_universalProperty (hC : AdmitsFiniteColimits C.op)
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι) (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (sheafYonedaRestriction L X) ∧
      ∀ f : siteSource C ⟶ X,
        (mapHomotopyCategory (sheafYonedaRestriction L X)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔
          IsLeftExact f ∧ CoveringCondition J f :=
  ⟨isFullyFaithful_sheafYonedaRestriction_sheaves J hL hX,
    mem_essImage_sheafYonedaRestriction_sheaves_iff J hC hL hX⟩

/-- The sheafified Yoneda embedding `L ∘ j : C → Shv(C)` satisfies conditions (1) and (2) of
HTT Proposition 6.2.3.20: it is the image of the identity functor of `Shv(C)`. -/
theorem isLeftExact_and_coveringCondition_yoneda_comp (hC : AdmitsFiniteColimits C.op)
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι) :
    IsLeftExact (PresheafAmbient.yoneda.{u, u + 1} C ≫ L) ∧
      CoveringCondition J (PresheafAmbient.yoneda.{u, u + 1} C ≫ L) := by
  refine (mem_essImage_sheafYonedaRestriction_sheaves_iff J hC hL (isInfinityTopos_sheaves J)
    _).1 ?_
  let x : (leftExactColimitFunctors.{u} (sheaves J : SSet.{u + 1}) (sheaves J : SSet.{u + 1}) :
      SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ (𝟙 _), (mem_leftExactColimitFunctors_iff _ _ _).2
      ⟨fun q hq ↦ (Category.comp_id q).symm ▸ hq, LeftExactInfinityCategories.isLeftExact_id _⟩⟩
  refine ⟨HomotopyCategory.mk x, ⟨eqToIso ?_⟩⟩
  change HomotopyCategory.mk ((sheafYonedaRestriction L _).app _ x) = _
  rw [sheafYonedaRestriction_vertex, Equiv.symm_apply_apply, Category.comp_id]

end Main

end

end HigherToposTheory.SiteSheafUniversalProperty
