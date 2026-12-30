module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter4.GeneralLeftKanExtension

import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Pointwise left Kan extension adjoints along maps of small simplicial sets

Shared construction behind HTT Proposition 4.3.3.7 for small shapes in arbitrary universes. For a
map `δ : A ⟶ B` of `w`-small simplicial sets in `SSet.{u}` and a quasicategory `D` admitting
`w`-small colimits, `exists_pointwiseLeftKanExtension_leftAdjoint` produces a left adjoint
`L` to precomposition `(pre δ).app D` whose every value is the target restriction of a left
Kan extension along the cylinder of `δ` (`IsLeftKanExtensionAlong`).

The left Kan family is chosen coherently from a `w`-small quasicategory replacement of the
cylinder; the adjunction is the Book's HTT Proposition 4.3.3.7
(`LeftKanExtension.leftKanExtension_isLeftAdjoint`). This module is the single shared version
used by the covering-sieve plus construction (`u + 1`, `u`) and by small-set locality transfer.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.SmallLeftKanAdjoint

noncomputable section

open PointwiseKanExtension LeftKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso)

open PointwiseKanExtension LeftKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso)

private theorem small_cylinder {A B : SSet.{u}} [hA : FunctorToTypes.Small.{w} A]
    [hB : FunctorToTypes.Small.{w} B] (δ : A ⟶ B) :
    FunctorToTypes.Small.{w} (LeftExtensionCylinder δ) := by
  intro d
  let L := LeftExtensionCylinder δ
  let : Small.{w} (A.obj d) := hA d
  let : Small.{w} ((Δ[1] : SSet.{u}).obj d) :=
    small_of_injective (f := SSet.stdSimplex.objEquiv) SSet.stdSimplex.objEquiv.injective
  let : Small.{w} ((A ⊗ (Δ[1] : SSet.{u})).obj d) := inferInstanceAs (Small.{w} (A.obj d × _))
  let : Small.{w} (B.obj d) := hB d
  let f : (A ⊗ (Δ[1] : SSet.{u})).obj d ⊕ B.obj d → L.obj d :=
    Sum.elim ((LeftExtensionCylinder.prismIn δ).app d) ((LeftExtensionCylinder.targetIn δ).app d)
  apply small_of_surjective (f := f)
  intro x
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ :=
    Types.eq_or_eq_of_isPushout ((LeftExtensionCylinder.isPushout δ).map ((evaluation _ _).obj d)) x
  · exact ⟨Sum.inl y, hy⟩
  · exact ⟨Sum.inr y, hy⟩

private theorem small_N_of_small {K : SSet.{u}} [hK : FunctorToTypes.Small.{w} K] :
    Small.{w} K.N := by
  let : ∀ n : ℕ, Small.{w} (K _⦋n⦌) := fun n ↦ hK (op ⦋n⦌)
  let : Small.{w} (Σ n : ℕ, K _⦋n⦌) := inferInstance
  refine small_of_injective (f := fun x : K.N ↦ (⟨x.dim, x.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) ?_
  intro a b h
  cases a with | mk n s =>
  cases b with | mk m t =>
  dsimp only at h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  subst h1
  congr 1
  exact eq_of_heq h2

private theorem small_of_isKappaSmall {K : SSet.{u}} {κ : Cardinal.{w}}
    (h : IsKappaSmall K κ) : FunctorToTypes.Small.{w} K := by
  let : Small.{w} K.N := (show HasCardinalLT K.N κ from h).small
  intro d
  let f : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) → K.obj d :=
    fun ⟨x, a⟩ ↦ K.map a.op x.simplex
  apply small_of_surjective (f := f)
  obtain ⟨⟨n⟩⟩ := d
  intro x
  obtain ⟨m, a, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, a⟩, hy.symm⟩

private theorem exists_small_kanShape {A B : SSet.{u}} [FunctorToTypes.Small.{w} A]
    [FunctorToTypes.Small.{w} B] (δ : A ⟶ B) :
    ∃ (Q : SSet.{u}) (_ : Q.Quasicategory) (_ : FunctorToTypes.Small.{w} Q)
      (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q),
      innerAnodyneExtensions k ∧ k ≫ p = LeftExtensionCylinder.projection δ := by
  let L := LeftExtensionCylinder δ
  let : FunctorToTypes.Small.{w} L := small_cylinder δ
  let : Small.{w} L.N := small_N_of_small
  let κ : Cardinal.{w} := Order.succ (max Cardinal.aleph0.{w} (Cardinal.mk (Shrink.{w} L.N)))
  have hκreg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκgt : Cardinal.aleph0.{w} < κ := lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
  have hLκ : IsKappaSmall L κ := by
    change HasCardinalLT L.N κ
    exact ((hasCardinalLT_iff_cardinal_mk_lt (Shrink.{w} L.N) κ).2
      (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _))).of_injective
      (equivShrink.{w} L.N) (equivShrink.{w} L.N).injective
  let Q := smallQuasicategoryReplacement L
  let k : L ⟶ Q := smallQuasicategoryReplacementUnit L
  have hk : innerAnodyneExtensions k := innerAnodyneExtensions_smallQuasicategoryReplacementUnit L
  have hQsmall : FunctorToTypes.Small.{w} Q :=
    small_of_isKappaSmall (isKappaSmall_smallQuasicategoryReplacement hκreg hκgt hLκ)
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection δ) k
      (terminal.from (Δ[1] : SSet.{u})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u})) :=
    hk _ (mem_innerFibrations _)
  exact ⟨Q, inferInstance, hQsmall, sq.lift, k, hk, sq.fac_left⟩

/-- A quasicategory `D` admitting `w`-small colimits supplies pointwise left Kan extensions from
any full subcategory of a `w`-small quasicategory `Q` (the comma links are `w`-small by
`PointwiseKanExtension.small_commaLink`). -/
theorem hasPointwiseExtensions_of_admitsSmallColimits {Q D : SSet.{u}}
    [Q.Quasicategory] [D.Quasicategory] [FunctorToTypes.Small.{w} Q]
    (P : ObjectProperty Q.HomotopyCategory)
    (hD : PresheafAmbient.AdmitsSmallColimits.{w, u} D) :
    HasPointwiseExtensions P (terminal.from D) (terminal.from Q) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  intro F hF
  apply (exists_pointwiseRelativeLeftKanExtension_iff P F (terminal.from D) (terminal.from Q)
    ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance) hF).2
  intro x
  let : FunctorToTypes.Small.{w} (commaLink P x) := small_commaLink P x
  obtain ⟨q, hq, hcol⟩ := hD (linkProjection (fullSubcategory Q P).ι (SSet.yonedaEquiv.symm x) ≫ F)
  let q' : simplicialJoin (commaLink P x) (Δ[0] : SSet.{u}) ⟶ D := q
  refine ⟨q', hq, terminal.hom_ext _ _, ?_⟩
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  exact hcol

set_option backward.isDefEq.respectTransparency false in
private def liftPointwiseFamily {Q D : SSet.{u}} [D.Quasicategory] (p : Q ⟶ Δ[1]) :
    (pointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q) : SSet.{u}) ⟶
      zeroFiberLeftKanDiagrams p D :=
  Subcomplex.lift (_ ≫ (terminalSectionSpaceIso (D := D) (terminal.from Q)).hom) (by
    apply range_le_fullSubcategory_of_vertices
    intro z
    let w := (pointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q)).ι.app
      (op ⦋0⦌) z
    have hw := (mem_pointwiseExtensions_vertex (zeroVertices p) (terminal.from D)
      (terminal.from Q) w).1 z.property
    change IsLeftKanFromZeroFiber p
      ((functionSpaceVertexEquiv Q D).symm ((terminalSectionSpaceIso (D := D)
        (terminal.from Q)).hom.app (op ⦋0⦌) w))
    rw [show (terminalSectionSpaceIso (D := D) (terminal.from Q)).hom =
      pullback.fst ((ihom Q).map (terminal.from D))
        (functionSpaceDiagramPoint (terminal.from Q)) from rfl]
    rw [← strictSectionVertex_projection (terminal.from D) (terminal.from Q), Equiv.symm_apply_apply]
    exact (isLeftKanFromZeroFiber_iff_pointwise p _).2 (hw.prefix_eq.symm ▸ hw))

private theorem exists_leftKanFamily {A B Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    {δ : A ⟶ B} (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q)
    (hi : innerAnodyneExtensions k) (hk : k ≫ p = LeftExtensionCylinder.projection δ)
    (h : HasPointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q)) :
    ∃ l : (ihom A).obj D ⟶ zeroFiberLeftKanDiagrams p D,
      l ≫ diagramRestriction p D k = 𝟙 _ := by
  let P := zeroVertices p
  let f := terminal.from D
  let G := terminal.from Q
  let X := pointwiseExtensions P f G
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let e := terminalSectionSpaceIso (D := D) G
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let q := e₀.hom ≫ (pre (sourceComparison k hk)).app D
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hk hi))
  have hr : trivialKanFibrations (X.ι ≫ r) := by
    change trivialKanFibrations ((pointwiseExtensions P f G).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P f G h).hom)
  have hm : trivialKanFibrations ((X.ι ≫ r) ≫ q) :=
    trivialKanFibrations.comp_mem _ _ hr hq
  have hrlp : (monomorphisms SSet.{u}).rlp ((X.ι ≫ r) ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hm
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  refine ⟨s ≫ liftPointwiseFamily p, ?_⟩
  have hcomp : e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D =
      r ≫ q := by
    change e.hom ≫ _ = r ≫ e₀.hom ≫ _
    rw [← NatTrans.comp_app, ← pre_map, ← sourceComparison_ι k hk, pre_map, NatTrans.comp_app,
      ← Category.assoc, ← FullInclusionKanExtension.terminalSectionSpaceIso_restriction j G,
      Category.assoc]
  unfold diagramRestriction cylinderFamily liftPointwiseFamily
  simp only [Category.assoc, Subcomplex.lift_ι_assoc]
  change s ≫ X.ι ≫ e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = _
  rw [hcomp, ← Category.assoc X.ι]
  rwa [Category.assoc] at hs

set_option maxHeartbeats 1000000 in
/-- **Pointwise left Kan extension adjoint (small shapes, arbitrary universes).**
Precomposition `(pre δ).app D` along a map between `w`-small simplicial sets admits a left
adjoint `L` whenever the target quasicategory `D` admits `w`-small colimits. Every value of `L`
is the target restriction of a left Kan extension of the given diagram along the cylinder of
`δ`. The adjunction itself is HTT Proposition 4.3.3.7
(`LeftKanExtension.leftKanExtension_isLeftAdjoint`). -/
theorem exists_pointwiseLeftKanExtension_leftAdjoint {A B D : SSet.{u}}
    [FunctorToTypes.Small.{w} A] [FunctorToTypes.Small.{w} B] [D.Quasicategory]
    (δ : A ⟶ B) (hD : PresheafAmbient.AdmitsSmallColimits.{w, u} D) :
    ∃ L : (ihom A).obj D ⟶ (ihom B).obj D,
      IsQuasicategoryLeftAdjoint L ((pre δ).app D) ∧
      ∀ F : A ⟶ D, ∃ H : LeftExtensionCylinder δ ⟶ D,
        LeftExtensionCylinder.sourceIn δ ≫ H = F ∧
        LeftExtensionCylinder.targetIn δ ≫ H =
          (functionSpaceVertexEquiv B D).symm (L.app (op ⦋0⦌) (functionSpaceVertexEquiv A D F)) ∧
        IsLeftKanExtensionAlong H := by
  obtain ⟨Q, hQ, hsmall, p, k, hi, hk⟩ := exists_small_kanShape.{u, w} δ
  let : Q.Quasicategory := hQ
  let : FunctorToTypes.Small.{w} Q := hsmall
  obtain ⟨l, hl⟩ := exists_leftKanFamily p k hi hk
    (hasPointwiseExtensions_of_admitsSmallColimits (zeroVertices p) hD)
  refine ⟨(l ≫ cylinderFamily p D k) ≫ (pre (LeftExtensionCylinder.targetIn δ)).app D,
    leftKanExtension_isLeftAdjoint hi hk l hl, ?_⟩
  intro F
  let x := functionSpaceVertexEquiv A D F
  let y := l.app (op ⦋0⦌) x
  let G := (functionSpaceVertexEquiv Q D).symm y.val
  have hy : IsLeftKanFromZeroFiber p G :=
    (mem_fullSubcategory_obj_zero (zeroFiberLeftKanObjects p D) y.val).1 y.property
  have hVertex : functionSpaceVertexEquiv _ D (k ≫ G) =
      (l ≫ cylinderFamily p D k).app (op ⦋0⦌) x := by
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rfl
  refine ⟨k ≫ G, ?_, ?_, ⟨⟨Q, hQ, p, k, hi.categoricalEquivalence, hk, G, rfl, hy⟩⟩⟩
  · apply (functionSpaceVertexEquiv A D).injective
    rw [← functionSpaceVertexEquiv_pre, hVertex]
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) x
    change _ = x at hx
    exact hx
  · apply (functionSpaceVertexEquiv B D).injective
    rw [← functionSpaceVertexEquiv_pre, hVertex, Equiv.apply_symm_apply]
    rfl

end

end HigherToposTheory.SmallLeftKanAdjoint
