module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import all HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink
import HigherToposTheory.Chapter4.RelativeColimitInvariance
public import HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Pointwise relative left Kan extensions at equivalent vertices

[HTT Lemma 4.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=290),
printed pp. 272–273 (PDF pp. 290–291). The actual comma shape over an equivalence edge
restricts to both endpoint comma shapes by trivial Kan fibrations.
A coherent extension of the edge gives an extension of the two joined cones
over that common shape. The relative comparison is invariant as the apex
varies along this coherent edge, and cofinal restriction identifies the
colimit conditions on the two original comma cones.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen
open SSet

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open LeanFormalizations.Quasicategories
  (leftAnodyneExtensions leftAnodyneExtensions_coherentSource leftAnodyneExtensions_coherentTarget
   leftAnodyneExtensions_of_anodyneExtensions_of_kanComplex anodyneExtensions_coherentIso_forwardEdge
   nonempty_invStruct_iff_exists_coherentIso_extension rlp_monomorphisms_of_rlp_precomp mono_inl)

variable {A C D E : SSet.{u}}

/-- The forward edge of the walking coherent isomorphism. -/
abbrev coherentForwardEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- The coherent interval point selected by the stated coface of its forward edge. -/
abbrev coherentEndpoint (b : Fin 2) : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} :=
  stdSimplex.δ b ≫ coherentForwardEdge

private theorem coherentEndpoint_one :
    coherentEndpoint.{u} (1 : Fin 2) = SSet.const coherentIso.x₀ := by
  rw [coherentEndpoint, coherentForwardEdge, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]

private theorem coherentEndpoint_zero :
    coherentEndpoint.{u} (0 : Fin 2) = SSet.const coherentIso.x₁ := by
  rw [coherentEndpoint, coherentForwardEdge, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]

private theorem leftAnodyneExtensions_coherentForwardEdge :
    leftAnodyneExtensions coherentForwardEdge.{u} := by
  let : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ i hi ↦ coherentIso.rlp_terminal_from i
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))
  exact leftAnodyneExtensions_of_anodyneExtensions_of_kanComplex
    anodyneExtensions_coherentIso_forwardEdge

private theorem leftAnodyneExtensions_coherentEndpoint (b : Fin 2) :
    leftAnodyneExtensions (coherentEndpoint.{u} b) := by
  fin_cases b
  · change leftAnodyneExtensions (coherentEndpoint.{u} 0)
    rw [coherentEndpoint_zero]
    exact leftAnodyneExtensions_coherentTarget
  · change leftAnodyneExtensions (coherentEndpoint.{u} 1)
    rw [coherentEndpoint_one, ← coherentIso.sourceInclusion_eq_const]
    exact leftAnodyneExtensions_coherentSource

private theorem rightAnodyne_coherentEndpoint (b : Fin 2) :
    IsRightAnodyne (coherentEndpoint.{u} b) := by
  fin_cases b
  · change IsRightAnodyne (coherentEndpoint.{u} 0)
    rw [coherentEndpoint_zero]
    exact isRightAnodyne_coherentIso_vertex _
  · change IsRightAnodyne (coherentEndpoint.{u} 1)
    rw [coherentEndpoint_one]
    exact isRightAnodyne_coherentIso_vertex _

private theorem trivialKanFibrations_linkRestriction [C.Quasicategory] (i : A ⟶ C)
    {U V : SSet.{u}} {σ : V ⟶ C} {τ : U ⟶ C} (k : U ⟶ V) (h : k ≫ σ = τ)
    (hk : leftAnodyneExtensions k) : trivialKanFibrations (linkRestriction i k h) := by
  subst τ
  exact trivialKanFibrations_linkRestrict i σ k hk

/-- Restriction of the actual relative link over an equivalence edge
to either endpoint is a trivial Kan fibration. The original map `i` is fixed. -/
theorem trivialKanFibrations_linkRestrict_equivalenceEdge [C.Quasicategory]
    (i : A ⟶ C) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv f)).InvStruct) (b : Fin 2) :
    trivialKanFibrations (linkRestrict i f (stdSimplex.δ b)) := by
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension f).1 hf
  have h₀ := trivialKanFibrations_linkRestriction i coherentForwardEdge hg
    leftAnodyneExtensions_coherentForwardEdge
  have h₁ : coherentEndpoint b ≫ g = stdSimplex.δ b ≫ f := by
    rw [coherentEndpoint, Category.assoc, hg]
  have h₂ := trivialKanFibrations_linkRestriction i (coherentEndpoint b) h₁
    (leftAnodyneExtensions_coherentEndpoint b)
  have hcomp : linkRestriction i coherentForwardEdge hg ≫
      linkRestriction i (stdSimplex.δ b) (rfl : stdSimplex.δ b ≫ f = _) =
        linkRestriction i (coherentEndpoint b) h₁ :=
    linkRestriction_comp i coherentForwardEdge (stdSimplex.δ b) hg rfl
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h₀ h₂ ⊢
  exact rlp_monomorphisms_of_rlp_precomp _ _ h₀ (hcomp.symm ▸ h₂)

private theorem linkEvaluation_restriction (i : A ⟶ C) {U V : SSet.{u}}
    {σ : V ⟶ C} {τ : U ⟶ C} (k : U ⟶ V) (h : k ≫ σ = τ) :
    simplicialJoinBifunctor.map (𝟙 (relativeLink i σ) ×ₘ k) ≫ linkEvaluation i σ =
      simplicialJoinBifunctor.map (linkRestriction i k h ×ₘ 𝟙 U) ≫ linkEvaluation i τ := by
  subst τ
  exact linkEvaluation_restrict i σ k

/-- The relative colimit test used in the construction of pointwise extensions agrees with the
relative colimit diagrams of HTT Definition 4.3.1.1. -/
theorem isRelativeColimitDiagram_iff_relativeColimits {K : SSet.{u}} (p : D ⟶ E)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) :
    IsRelativeColimitDiagram p q ↔ HigherToposTheory.IsRelativeColimitDiagram p q :=
  (isRelativeColimitDiagram_iff_rlp p q).trans
    (HigherToposTheory.isRelativeColimitDiagram_iff_shared p q).symm

/-- The right-anodyne squares at both endpoints compare to the same relative
undercategory map for the joined coherent diagram. -/
private theorem colimit_coherentEndpoints_iff [D.Quasicategory] [E.Quasicategory]
    (p : D ⟶ E) [SSet.InnerFibration p] {K : SSet.{u}}
    (H : simplicialJoin K coherentIso.{u} ⟶ D) :
    HigherToposTheory.IsRelativeColimitDiagram p
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ coherentEndpoint (1 : Fin 2)) ≫ H) ↔
    HigherToposTheory.IsRelativeColimitDiagram p
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ coherentEndpoint (0 : Fin 2)) ≫ H) := by
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let k' := simplicialJoinInl K coherentIso.{u}
  let : Mono k := mono_inl _ _
  let : Mono k' := mono_inl _ _
  have h (b : Fin 2) :
      HigherToposTheory.IsRelativeColimitDiagram p
        (simplicialJoinBifunctor.map (𝟙 K ×ₘ coherentEndpoint b) ≫ H) ↔
      trivialKanFibrations (simplicialUndercategoryRelativeComparison k' H p) :=
    trivialKanFibrations_relativeComparison_iff_of_rightAnodyne_square
      k k' (𝟙 K) ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (llp_of_isIso _ _)) _
        (isRightAnodyne_simplicialJoin_map_id (rightAnodyne_coherentEndpoint b))
        (simplicialJoinInl_naturality (𝟙 K) (coherentEndpoint b)) H p
  exact (h 1).trans (h 0).symm

/-- The endpoint cones restricted to the actual edge comma shape are the
endpoints of one joined diagram over the walking coherent isomorphism. -/
theorem exists_coherentLinkEvaluation [C.Quasicategory]
    (i : A ⟶ C) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv f)).InvStruct) :
    ∃ (g : coherentIso.{u} ⟶ C) (H : simplicialJoin (relativeLink i f) coherentIso.{u} ⟶ C),
      coherentForwardEdge ≫ g = f ∧
      simplicialJoinInr _ _ ≫ H = g ∧
      simplicialJoinInl _ _ ≫ H = linkProjection i f ≫ i ∧
      (∀ b : Fin 2, simplicialJoinBifunctor.map (𝟙 (relativeLink i f) ×ₘ coherentEndpoint b) ≫ H =
        simplicialJoinBifunctor.map (linkRestrict i f (stdSimplex.δ b) ×ₘ 𝟙 Δ[0]) ≫
          linkEvaluation i (stdSimplex.δ b ≫ f)) := by
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension f).1 hf
  let r := linkRestriction i coherentForwardEdge hg
  have hr := trivialKanFibrations_linkRestriction i coherentForwardEdge hg
    leftAnodyneExtensions_coherentForwardEdge
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  have sq : CommSq (initial.to _) (initial.to _) r (𝟙 _) := ⟨initial.hom_ext _ _⟩
  let : HasLiftingProperty (initial.to (relativeLink i f)) r :=
    hr _ (monomorphisms.infer_property _)
  let s := sq.lift
  have hs : s ≫ r = 𝟙 _ := sq.fac_right
  refine ⟨g, simplicialJoinBifunctor.map (s ×ₘ 𝟙 coherentIso.{u}) ≫ linkEvaluation i g,
    hg, ?_, ?_, fun b ↦ ?_⟩
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
  · have hproj : r ≫ linkProjection i f = linkProjection i g :=
      linkRestriction_projection i coherentForwardEdge hg
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl,
      ← hproj, Category.assoc r, ← Category.assoc s r, hs, Category.id_comp]
  have h₀ : coherentEndpoint b ≫ g = stdSimplex.δ b ≫ f := by
    rw [coherentEndpoint, Category.assoc, hg]
  have h₁ : s ≫ linkRestriction i (coherentEndpoint b) h₀ = linkRestrict i f (stdSimplex.δ b) := by
    rw [← linkRestriction_comp i coherentForwardEdge (stdSimplex.δ b) hg rfl, ← Category.assoc]
    change (s ≫ r) ≫ linkRestrict i f (stdSimplex.δ b) = _
    rw [hs, Category.id_comp]
  calc
    _ = simplicialJoinBifunctor.map (s ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinBifunctor.map (𝟙 (relativeLink i g) ×ₘ coherentEndpoint b) ≫
          linkEvaluation i g) := by
      simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [linkEvaluation_restriction i (coherentEndpoint b) h₀]
      simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, h₁]

/-- Relative colimit invariance on the actual endpoint comma cones.
The result holds for any map `i` of shapes into the source quasicategory. -/
theorem isRelativeColimitDiagram_linkEvaluation_iff_of_equivalenceEdge
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (i : A ⟶ C) (p : D ⟶ E) [SSet.InnerFibration p] (F : C ⟶ D)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv f)).InvStruct) :
    IsRelativeColimitDiagram p (linkEvaluation i (stdSimplex.δ (1 : Fin 2) ≫ f) ≫ F) ↔
      IsRelativeColimitDiagram p (linkEvaluation i (stdSimplex.δ (0 : Fin 2) ≫ f) ≫ F) := by
  obtain ⟨_, H, _, _, _, hH⟩ := exists_coherentLinkEvaluation i f hf
  let q (b : Fin 2) := linkEvaluation i (stdSimplex.δ b ≫ f) ≫ F
  have h (b : Fin 2) :
      IsRelativeColimitDiagram p (q b) ↔ HigherToposTheory.IsRelativeColimitDiagram p
        (simplicialJoinBifunctor.map (𝟙 (relativeLink i f) ×ₘ coherentEndpoint b) ≫ (H ≫ F)) := by
    rw [isRelativeColimitDiagram_iff_relativeColimits]
    have hi := isCofinal_of_trivialKanFibrations (trivialKanFibrations_linkRestrict_equivalenceEdge i f hf b)
    rw [← Category.assoc, hH b, Category.assoc]
    exact trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p hi (q b)
  exact (h 1).trans ((colimit_coherentEndpoints_iff p (H ≫ F)).trans (h 0).symm)

/-- Both endpoint comma conditions agree for an ordinary edge that represents
an isomorphism in the homotopy category. -/
theorem isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalenceEdge
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (p : D ⟶ E) [SSet.InnerFibration p] (F : C ⟶ D)
    {x y : C _⦋0⦌} (e : Edge x y) (he : IsIso (HomotopyCategory.homMk e)) :
    IsRelativeColimitDiagram p (inducedCommaCone P F x) ↔
      IsRelativeColimitDiagram p (inducedCommaCone P F y) := by
  let f := (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C)
  have hf : Nonempty (Edge.mk' (SSet.yonedaEquiv f)).InvStruct :=
    ⟨((isIso_homMk_iff_nonempty_invStruct e).1 he).some.ofEq
      (Equiv.apply_symm_apply _ _).symm⟩
  have hx : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.yonedaEquiv.symm x := by
    dsimp only [f]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have hy : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.yonedaEquiv.symm y := by
    dsimp only [f]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  let isColimitAt (a : (Δ[0] : SSet.{u}) ⟶ C) :=
    IsRelativeColimitDiagram p (linkEvaluation (fullSubcategory C P).ι a ≫ F)
  exact (congrArg isColimitAt hx).symm.to_iff.trans
    ((isRelativeColimitDiagram_linkEvaluation_iff_of_equivalenceEdge (fullSubcategory C P).ι
      p F f hf).trans (congrArg isColimitAt hy).to_iff)

/-- **HTT Lemma 4.3.2.5.** Relative left Kan extension at a vertex is invariant
under equivalence of vertices. Both tests use the original full subcategory
and the same ambient functor and base map. -/
theorem isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalentVertices
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (p : D ⟶ E) [SSet.InnerFibration p] (F : C ⟶ D)
    {x y : C _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    IsRelativeColimitDiagram p (inducedCommaCone P F x) ↔
      IsRelativeColimitDiagram p (inducedCommaCone P F y) := by
  obtain ⟨g, hx, hy, hg⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_representing_iso e
  apply isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalenceEdge P p F
    ((coherentIso.hom.map g).ofEq hx hy)
  rw [hg]
  infer_instance

end

end HigherToposTheory.PointwiseKanExtension
