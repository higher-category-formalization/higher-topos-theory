module

public import Examples.EventuallyConstantSpectrum
public import HigherToposTheory.Chapter7.EtaleCoproductSheafification

/-!
# The infinity-only label on the small étale site

Use the original coproduct sheafification for two terminal charts. Pulling back
the true summand along an actual section gives a clopen subset of the spectrum.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open HigherToposTheory.EtaleSchemeComponents HigherToposTheory.SmallEtaleLimitSite

namespace HigherToposTheory.EventuallyConstantSpectrum

/-- The affine scheme of eventually constant sequences. -/
@[expose] def affineScheme : Scheme := Spec (CommRingCat.of sequences)

/-- Two copies of the terminal representative in the original small site. -/
abbrev twoCharts : FormalCoproduct (Site affineScheme) :=
  ⟨Bool, fun _ => ⊤_ (Site affineScheme)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The constant two-element presheaf is the formal sum of the terminal representables. -/
def twoChartConstantIso :
    (Functor.const (Site affineScheme)ᵒᵖ).obj Bool ≅ FormalCoproduct.yoneda.obj twoCharts := by
  refine NatIso.ofComponents (fun T => equivEquivIso ?_) ?_
  · change Bool ≃ (FormalCoproduct.yoneda.obj twoCharts).obj (op T.unop)
    exact (Equiv.ofBijective (fun i : Bool => (⟨i, terminal.from T.unop⟩ :
      Σ j, T.unop ⟶ twoCharts.obj j)) ⟨fun _ _ h => congrArg Sigma.fst h, by
        rintro ⟨i, g⟩
        exact ⟨i, congrArg (Sigma.mk i) (terminal.hom_ext _ g)⟩⟩).trans
        (chartSections twoCharts T.unop).symm
  · intro T V g
    ext i
    change Bool at i
    change (chartSections twoCharts V.unop).symm ⟨i, terminal.from V.unop⟩ =
      (FormalCoproduct.yoneda.obj twoCharts).map g
        ((chartSections twoCharts T.unop).symm ⟨i, terminal.from T.unop⟩)
    rw [chartSections_symm_mk, chartSections_symm_mk]
    let ι : yoneda.obj (twoCharts.obj i) ⟶ FormalCoproduct.yoneda.obj twoCharts :=
      Sigma.ι (fun j => yoneda.obj (twoCharts.obj j)) i
    change ι.app V (terminal.from V.unop) =
      (FormalCoproduct.yoneda.obj twoCharts).map g (ι.app T (terminal.from T.unop))
    have hn := ConcreteCategory.congr_hom (ι.naturality g) (terminal.from T.unop)
    have he : (yoneda.obj (twoCharts.obj i)).map g (terminal.from T.unop) =
        terminal.from V.unop := terminal.hom_ext _ _
    simpa only [ConcreteCategory.comp_apply, he] using hn

/-- The constant two-point sheaf is represented by the actual coproduct of the charts. -/
def twoPointSheafIso :
    sheafify (topology affineScheme) ((Functor.const (Site affineScheme)ᵒᵖ).obj Bool) ≅
      (restrictedEtaleYoneda affineScheme).obj ((realize affineScheme).obj twoCharts) :=
  (presheafToSheaf (topology affineScheme) (Type 0) ⋙
    sheafToPresheaf (topology affineScheme) (Type 0)).mapIso twoChartConstantIso ≪≫
    sheafifyCoproductRestriction affineScheme twoCharts

/-- Sections of the constant two-point sheaf at the terminal site representative. -/
abbrev TwoPointSections :=
  (sheafify (topology affineScheme) ((Functor.const (Site affineScheme)ᵒᵖ).obj Bool)).obj
    (op (⊤_ (Site affineScheme)))

private abbrev summands (i : Bool) : affineScheme.Etale :=
  realizationCharts affineScheme twoCharts i

private def sectionToSummands (s : TwoPointSections) :
    C(PrimeSpectrum sequences, Σ i, (summands i).left) := by
  let f : (inclusion affineScheme).obj (⊤_ (Site affineScheme)) ⟶ ∐ summands :=
    twoPointSheafIso.hom.app _ s
  let e := PreservesCoproduct.iso (underlying affineScheme) summands
  let g : affineScheme ⟶ ∐ fun i => (summands i).left :=
    (terminalIso affineScheme).inv.left ≫ f.left ≫ e.hom
  exact ⟨fun x => (sigmaMk (fun i => (summands i).left)).symm (g x),
    (sigmaMk (fun i => (summands i).left)).symm.continuous.comp g.continuous⟩

/-- The actual summand selected by a global section at a prime of the spectrum. -/
def sectionLabel (s : TwoPointSections) (p : PrimeSpectrum sequences) : Bool :=
  (sectionToSummands s p).1

theorem isClopen_sectionLabel_true (s : TwoPointSections) :
    IsClopen {p | sectionLabel s p = true} := by
  change IsClopen ((sectionToSummands s) ⁻¹' (Sigma.fst ⁻¹' {true}))
  rw [← Set.range_sigmaMk]
  exact isClopen_range_sigmaMk.preimage (sectionToSummands s).continuous

/-- The set-theoretic labeling of components which is true only at infinity. -/
noncomputable def infinityLabel (c : ConnectedComponents (PrimeSpectrum sequences)) : Bool := by
  classical
  exact if c = ConnectedComponents.mk infinityPoint then true else false

theorem infinityLabel_true_iff (p : PrimeSpectrum sequences) :
    infinityLabel (ConnectedComponents.mk p) = true ↔ p = infinityPoint := by
  classical
  simp [infinityLabel, component_eq_singleton]

/-- The label that singles out the infinity component is absent from the actual
constant two-point étale sheaf. -/
theorem no_section_for_infinityLabel :
    ¬ ∃ s : TwoPointSections,
      ∀ p, sectionLabel s p = infinityLabel (ConnectedComponents.mk p) := by
  rintro ⟨s, hs⟩
  have h : {p | sectionLabel s p = true} = connectedComponent infinityPoint := by
    ext p
    simp only [Set.mem_ofPred_eq, hs, infinityLabel_true_iff, component_eq_singleton,
      Set.mem_singleton_iff]
  exact not_isOpen_infinityComponent (h ▸ (isClopen_sectionLabel_true s).2)

end HigherToposTheory.EventuallyConstantSpectrum
