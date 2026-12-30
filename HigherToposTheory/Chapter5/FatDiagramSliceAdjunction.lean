module

public import HigherToposTheory.Chapter5.DiagramSliceAdjunctionResult
import all HigherToposTheory.Chapter5.DiagramSliceAdjunction
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Adjunctions on fat slices of diagrams

HTT Lemma 5.2.5.2 (April 2017, printed p. 354) in its printed form, for the
overcategories `C^{/p}`. The left adjoint is postcomposition by the original
left adjoint followed by transport along the given transformation. The right
adjoint is postcomposition by the original right adjoint followed by pullback
along the mate.

The proof transports `MixedDiagram.isLeftAdjoint_postcomposition` along the
equivalences `C_{/p} ⟶ C^{/p}`.
-/

set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramSliceAdjunction

noncomputable section

open IntervalCorrespondence (intervalFace)

/-- Postcomposition of fat cones with a map of the ambient simplicial sets. -/
abbrev fatOvercategoryPostcomp {K C D : SSet.{u}} (p : K ⟶ C) (f : C ⟶ D) :
    fatOvercategory p ⟶ fatOvercategory (p ≫ f) :=
  fatOvercategoryChange p (𝟙 K) f (Category.id_comp _)

/-- The thin-to-fat comparison commutes with postcomposition. -/
@[reassoc]
theorem postcomp_fatOvercategoryComparison {K C D : SSet.{u}} (p : K ⟶ C) (f : C ⟶ D) :
    simplicialOvercategoryPostcomp p f ≫ fatOvercategoryComparison (p ≫ f) =
      fatOvercategoryComparison p ≫ fatOvercategoryPostcomp p f := by
  apply (fatOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  have hc := fatOvercategoryHomEquiv_comparison p (𝟙 _)
  have hp := simplicialOvercategoryHomEquiv_postcomp p f (𝟙 _)
  rw [Category.id_comp] at hc hp
  rw [fatOvercategoryHomEquiv_comparison, fatOvercategoryHomEquiv_change, hc, hp,
    fatJoin.map_id, Category.id_comp, Category.assoc]

/-- Restriction of fat cones over a diagram homotopy to one of its endpoints. -/
abbrev fatEndpointRestriction {K C : SSet.{u}} (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2)
    {x : K ⟶ C} (hx : intervalFace K i ≫ b = x) : fatOvercategory b ⟶ fatOvercategory x :=
  fatOvercategoryChange b (intervalFace K i) (𝟙 C) (by rw [Category.comp_id, hx])

/-- The thin-to-fat comparison commutes with restriction to an endpoint. -/
theorem restrict_fatOvercategoryComparison {K C : SSet.{u}} (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (i : Fin 2) {x : K ⟶ C} (hx : intervalFace K i ≫ b = x) :
    simplicialOvercategoryRestrict (intervalFace K i) hx ≫ fatOvercategoryComparison x =
      fatOvercategoryComparison b ≫ fatEndpointRestriction b i hx := by
  subst x
  exact restrictShape_fatOvercategoryComparison _ _

/-- Transport of fat cones along a diagram homotopy uses a section of the
source restriction, followed by the target restriction. -/
structure FatPostcomposition {K C : SSet.{u}} {p q : K ⟶ C} (h : SSet.Homotopy p q) where
  sectionMap : fatOvercategory p ⟶ fatOvercategory h.h
  section_source : sectionMap ≫ fatEndpointRestriction h.h 0 h.h₀ = 𝟙 _

/-- The map of fat slices induced by the diagram homotopy. -/
def FatPostcomposition.functor {K C : SSet.{u}} {p q : K ⟶ C} {h : SSet.Homotopy p q}
    (t : FatPostcomposition h) : fatOvercategory p ⟶ fatOvercategory q :=
  t.sectionMap ≫ fatEndpointRestriction h.h 1 h.h₁

theorem FatPostcomposition.functor_eq {K C : SSet.{u}} {p q : K ⟶ C} {h : SSet.Homotopy p q}
    (t : FatPostcomposition h) :
    t.functor = t.sectionMap ≫ fatEndpointRestriction h.h 1 h.h₁ := by
  unfold FatPostcomposition.functor
  rfl

private theorem fatEndpointRestriction_zero_rlp {K C : SSet.{u}} [C.Quasicategory]
    (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) {x : K ⟶ C} (hx : intervalFace K 0 ≫ b = x) :
    (monomorphisms SSet.{u}).rlp (fatEndpointRestriction b 0 hx) := by
  subst x
  exact CocartesianParametrizedOvercategories.productRestriction_zero_rlp b

/-- Every diagram homotopy in a quasicategory has a transport of fat cones. -/
theorem exists_fatPostcomposition {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    (h : SSet.Homotopy p q) : Nonempty (FatPostcomposition h) := by
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms (fatEndpointRestriction_zero_rlp h.h h.h₀)
  exact ⟨⟨s, hs⟩⟩

/-- For all choices of sections, the transports on thin and on fat slices agree
up to homotopy under the comparison. -/
theorem FatPostcomposition.comparison {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {h : SSet.Homotopy p q} (s : FatPostcomposition h) (t : Postcomposition h) :
    AreHomotopic (t.functor ≫ fatOvercategoryComparison q)
      (fatOvercategoryComparison p ≫ s.functor) := by
  have h₀ : (t.sectionMap ≫ fatOvercategoryComparison h.h) ≫ fatEndpointRestriction h.h 0 h.h₀ =
      fatOvercategoryComparison p := by
    rw [Category.assoc, ← restrict_fatOvercategoryComparison, ← Category.assoc, t.section_source,
      Category.id_comp]
  have h₁ : (fatOvercategoryComparison p ≫ s.sectionMap) ≫ fatEndpointRestriction h.h 0 h.h₀ =
      fatOvercategoryComparison p := by
    rw [Category.assoc, s.section_source, Category.comp_id]
  obtain ⟨H, hH₀, hH₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (fatEndpointRestriction_zero_rlp h.h h.h₀) h₀ h₁
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  let : (fatOvercategory q).Quasicategory := quasicategory_fatOvercategory q
  rw [t.functor_eq, s.functor_eq, Category.assoc, restrict_fatOvercategoryComparison,
    areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁]
  exact ⟨H ≫ fatEndpointRestriction h.h 1 h.h₁, by rw [← Category.assoc, hH₀, Category.assoc],
    by rw [← Category.assoc, hH₁, Category.assoc]⟩

/-- The transport of fat cones does not depend on the section, up to homotopy. -/
theorem FatPostcomposition.areHomotopic_functor {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {h : SSet.Homotopy p q} (s t : FatPostcomposition h) : AreHomotopic s.functor t.functor := by
  obtain ⟨H, hH₀, hH₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (fatEndpointRestriction_zero_rlp h.h h.h₀) s.section_source t.section_source
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  let : (fatOvercategory q).Quasicategory := quasicategory_fatOvercategory q
  rw [s.functor_eq, t.functor_eq, areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁]
  exact ⟨H ≫ fatEndpointRestriction h.h 1 h.h₁, by rw [← Category.assoc, hH₀],
    by rw [← Category.assoc, hH₁]⟩

private theorem exists_comparisonInverse {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    ∃ s : fatOvercategory p ⟶ simplicialOvercategory p,
      AreHomotopic (fatOvercategoryComparison p ≫ s) (𝟙 _) ∧
        AreHomotopic (s ≫ fatOvercategoryComparison p) (𝟙 _) := by
  let : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    (categoricalEquivalences_fatOvercategoryComparison p)
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

/-- Pullback of fat cones along a diagram homotopy. It is the pullback of thin
cones, computed by limiting cones and pullback squares at their apices, read
through the comparison. -/
structure FatPullbackAlong {K C : SSet.{u}} {p q : K ⟶ C} (b : SSet.Homotopy p q) where
  thin : PullbackAlong b
  functor : fatOvercategory q ⟶ fatOvercategory p
  comparison : AreHomotopic (fatOvercategoryComparison q ≫ functor)
    (thin.functor ≫ fatOvercategoryComparison p)

/-- A pullback of thin cones determines one of fat cones. -/
theorem PullbackAlong.exists_fatPullbackAlong {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) : ∃ B' : FatPullbackAlong b, B'.thin = B := by
  obtain ⟨s, hs, _⟩ := exists_comparisonInverse q
  refine ⟨⟨B, s ≫ B.functor ≫ fatOvercategoryComparison p, ?_⟩, rfl⟩
  simpa only [Category.assoc, Category.id_comp] using
    hs.comp_right (B.functor ≫ fatOvercategoryComparison p)

/-- The pullback of fat cones is determined up to homotopy by that of thin cones. -/
theorem FatPullbackAlong.areHomotopic_functor {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B B' : FatPullbackAlong b) (e : B.thin = B'.thin) :
    AreHomotopic B.functor B'.functor := by
  obtain ⟨s, _, hs⟩ := exists_comparisonInverse q
  have h := (B.comparison.trans (e ▸ B'.comparison.symm)).comp_left s
  have h' := (hs.comp_right B.functor).symm.trans
    ((by simpa only [Category.assoc] using h : AreHomotopic _ _).trans (hs.comp_right B'.functor))
  simpa only [Category.id_comp] using h'

/-- Every map out of a thin slice extends to the fat slice, up to homotopy.
This supplies the two maps in `FatPullbackAlong.comparison_apex`. -/
theorem exists_fatExtension {K C X : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    (k : simplicialOvercategory p ⟶ X) :
    ∃ w : fatOvercategory p ⟶ X, AreHomotopic (fatOvercategoryComparison p ≫ w) k := by
  obtain ⟨s, hs, _⟩ := exists_comparisonInverse p
  exact ⟨s ≫ k, by simpa only [Category.assoc, Category.id_comp] using hs.comp_right k⟩

/-- The pullback of fat cones is computed at the apices of the limiting cones.
Here `u` and `v` compare the fat slices with the arrow slices at these apices,
and the map between the arrow slices is given by actual pullback squares. -/
theorem FatPullbackAlong.comparison_apex {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : FatPullbackAlong b)
    {u : fatOvercategory p ⟶ SliceAdjunction.ArrowSlice _}
    {v : fatOvercategory q ⟶ SliceAdjunction.ArrowSlice _}
    (hu : AreHomotopic (fatOvercategoryComparison p ≫ u) B.thin.sourceComparison.functor)
    (hv : AreHomotopic (fatOvercategoryComparison q ≫ v) B.thin.targetComparison.functor) :
    AreHomotopic (B.functor ≫ u)
      (v ≫ eqToHom (congrArg SliceAdjunction.ArrowSlice (B.thin.limits.endpoint_apex 1).symm) ≫
        B.thin.arrowPullback ≫
        eqToHom (congrArg SliceAdjunction.ArrowSlice (B.thin.limits.endpoint_apex 0))) := by
  obtain ⟨s, _, hs⟩ := exists_comparisonInverse q
  let r := eqToHom (congrArg SliceAdjunction.ArrowSlice (B.thin.limits.endpoint_apex 1).symm) ≫
    B.thin.arrowPullback ≫
    eqToHom (congrArg SliceAdjunction.ArrowSlice (B.thin.limits.endpoint_apex 0))
  have h₁ : AreHomotopic (fatOvercategoryComparison q ≫ B.functor ≫ u)
      (B.thin.functor ≫ B.thin.sourceComparison.functor) := by
    have h := (B.comparison.comp_right u).trans
      (by simpa only [Category.assoc] using hu.comp_left B.thin.functor)
    simpa only [Category.assoc] using h
  have h₂ : AreHomotopic (fatOvercategoryComparison q ≫ B.functor ≫ u)
      (fatOvercategoryComparison q ≫ v ≫ r) :=
    (h₁.trans B.thin.comparison).trans
      (by simpa only [Category.assoc] using (hv.comp_right r).symm)
  have h₃ := h₂.comp_left s
  have h₄ := (hs.comp_right (B.functor ≫ u)).symm.trans
    ((by simpa only [Category.assoc] using h₃ : AreHomotopic _ _).trans
      (by simpa only [Category.assoc] using hs.comp_right (v ≫ r)))
  simpa only [Category.id_comp] using h₄

/-- For every mixed diagram, every transport along `h` and every pullback along
the mate of `h`, the two composites on fat slices are adjoint. -/
theorem MixedDiagram.isLeftAdjoint_fatPostcomposition {K C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g}
    {p₀ : K ⟶ C} {p₁ : K ⟶ D} {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h)
    (t : FatPostcomposition h) (B : FatPullbackAlong d.mate.transformation)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    IsQuasicategoryLeftAdjoint (fatOvercategoryPostcomp p₀ f ≫ t.functor)
      (fatOvercategoryPostcomp p₁ g ≫ B.functor) := by
  obtain ⟨t'⟩ := exists_postcomposition h
  have hB' := d.isLeftAdjoint_postcomposition t' B.thin hPB
  let : (fatOvercategory p₀).Quasicategory := quasicategory_fatOvercategory p₀
  let : (fatOvercategory p₁).Quasicategory := quasicategory_fatOvercategory p₁
  let : (simplicialOvercategory p₀).Quasicategory := quasicategory_simplicialOvercategory p₀
  let : (simplicialOvercategory p₁).Quasicategory := quasicategory_simplicialOvercategory p₁
  have hL : AreHomotopic
      ((simplicialOvercategoryPostcomp p₀ f ≫ t'.functor) ≫ fatOvercategoryComparison p₁)
      (fatOvercategoryComparison p₀ ≫ fatOvercategoryPostcomp p₀ f ≫ t.functor) := by
    have e := (t.comparison t').comp_left (simplicialOvercategoryPostcomp p₀ f)
    rwa [postcomp_fatOvercategoryComparison_assoc, ← Category.assoc] at e
  have hR : AreHomotopic
      ((simplicialOvercategoryPostcomp p₁ g ≫ B.thin.functor) ≫ fatOvercategoryComparison p₀)
      (fatOvercategoryComparison p₁ ≫ fatOvercategoryPostcomp p₁ g ≫ B.functor) := by
    have e := B.comparison.symm.comp_left (simplicialOvercategoryPostcomp p₁ g)
    rwa [postcomp_fatOvercategoryComparison_assoc, ← Category.assoc] at e
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_comparisonInverse p₀
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_comparisonInverse p₁
  have hA := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₀' hs₀)
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ hB'
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁ hs₁'))
  refine (hA.of_areHomotopic_left ?_).of_areHomotopic_right ?_
  · have e := (hL.comp_left s₀).trans (by
      simpa only [Category.assoc] using
        hs₀'.comp_right (fatOvercategoryPostcomp p₀ f ≫ t.functor))
    simpa only [Category.assoc, Category.id_comp] using e
  · have e := (hR.comp_left s₁).trans (by
      simpa only [Category.assoc] using
        hs₁'.comp_right (fatOvercategoryPostcomp p₁ g ≫ B.functor))
    simpa only [Category.assoc, Category.id_comp] using e

/-- **HTT Lemma 5.2.5.2 (1–2)** (April 2017, printed p. 354, PDF p. 372), for
the overcategories `C^{/p}` of the printed statement. Postcomposition with `f`
followed by any transport along `h` is left adjoint to postcomposition with `g`
followed by pullback along the mate of `h`. -/
theorem exists_rightAdjoint_fatPostcomposition {K C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (hAdj : IsQuasicategoryLeftAdjoint f g)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c)
    (hLim : HasDiagramLimits K C) (t : FatPostcomposition h) :
    ∃ (η : AdjunctionUnitTransformation f g) (_ : η.IsUnit) (d : MixedDiagram η h)
      (B : FatPullbackAlong d.mate.transformation),
      IsQuasicategoryLeftAdjoint (fatOvercategoryPostcomp p₀ f ≫ t.functor)
        (fatOvercategoryPostcomp p₁ g ≫ B.functor) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hAdj
  obtain ⟨d⟩ := exists_mixedDiagram η hη h
  obtain ⟨B'⟩ := exists_pullbackAlong hPB hLim d.mate.transformation
  obtain ⟨B, _⟩ := B'.exists_fatPullbackAlong
  exact ⟨η, hη, d, B, d.isLeftAdjoint_fatPostcomposition t B hPB⟩

end
end HigherToposTheory.DiagramSliceAdjunction
