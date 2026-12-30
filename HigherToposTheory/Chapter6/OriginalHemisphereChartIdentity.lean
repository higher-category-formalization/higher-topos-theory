module

import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictHemisphereVarying
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# Identity-fiber comparison for the original hemisphere boundary

The boundary in HTT Remark 6.5.1.5 (printed p. 660, PDF p. 678) uses
restriction followed by the two specified zero-truncation units.
Here the comparison is performed over the literal iterated slice of
the original triangle.

<https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678>
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

private abbrev I := SSet.coherentIso.{u}
private abbrev Pt := (Δ[0] : SSet.{u})

/-- Both endpoints and the full projection of a prism in a slice. -/
structure HemisphereChartPrism {S : SSet.{u}} {A R : Over S} (f g : A ⟶ R) where
  map : A.left ⊗ I ⟶ R.left
  zero : endInclusion _ SSet.coherentIso.x₀ ≫ map = f.left
  one : endInclusion _ SSet.coherentIso.x₁ ≫ map = g.left
  base : map ≫ R.hom = fst _ _ ≫ A.hom

namespace HemisphereChartPrism

variable {S : SSet.{u}} {A B C D : Over S}

def refl (f : A ⟶ B) : HemisphereChartPrism f f :=
  ⟨fst _ _ ≫ f.left, lift_fst_assoc _ _ _, lift_fst_assoc _ _ _,
    by rw [Category.assoc, CategoryTheory.Over.w]⟩

def whisker (a : A ⟶ B) (b : C ⟶ D) {f g : B ⟶ C}
    (H : HemisphereChartPrism f g) : HemisphereChartPrism (a ≫ f ≫ b) (a ≫ g ≫ b) :=
  ⟨(a.left ▷ I) ≫ H.map ≫ b.left,
    by rw [(reassoc_of% endInclusion_natural _ _), (reassoc_of% H.zero)]; rfl,
    by rw [(reassoc_of% endInclusion_natural _ _), (reassoc_of% H.one)]; rfl,
    by rw [Category.assoc, Category.assoc, CategoryTheory.Over.w, H.base, whiskerRight_fst_assoc, CategoryTheory.Over.w]⟩

private abbrev pointLift {R : Over S} {v : Pt ⟶ S} (f : Over.mk v ⟶ R) :
    Pt ⟶ pullback R.hom v :=
  pullback.lift f.left (𝟙 _) (by rw [Category.id_comp]; exact CategoryTheory.Over.w f)

private def fiberInterval {R : Over S} {v : Pt ⟶ S} {f g : Over.mk v ⟶ R}
    (H : HemisphereChartPrism f g) : I ⟶ pullback R.hom v :=
  pullback.lift (lift (SSet.stdSimplex.isTerminalObj₀.from I) (𝟙 _) ≫ H.map)
    (SSet.stdSimplex.isTerminalObj₀.from I) (by rw [Category.assoc, H.base]; change _ ≫ fst Pt I ≫ v = _; rw [lift_fst_assoc])

private theorem fiberInterval_end {R : Over S} {v : Pt ⟶ S} {f g : Over.mk v ⟶ R}
    (H : HemisphereChartPrism f g) (i : I _⦋0⦌) (l : Over.mk v ⟶ R)
    (hi : endInclusion Pt i ≫ H.map = l.left) :
    SSet.const i ≫ H.fiberInterval = pointLift l := by
  apply pullback.hom_ext
  · simp only [fiberInterval, Category.assoc, pullback.lift_fst, pointLift]
    have he : (SSet.const i : Pt ⟶ I) ≫ lift (SSet.stdSimplex.isTerminalObj₀.from I) (𝟙 I) =
        endInclusion Pt i := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, he, hi]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Concatenate comparison prisms at a specified point by composing the
paths in its actual Kan fiber. The new interval has the prescribed endpoint maps. -/
theorem transAtPoint {R : Over S} (hR : rightFibrations R.hom) {v : Pt ⟶ S}
    {f g h : Over.mk v ⟶ R} (H : HemisphereChartPrism f g) (K : HemisphereChartPrism g h) :
    Nonempty (HemisphereChartPrism f h) := by
  let : Pt.KanComplex := kanComplex_standardPoint
  let : (pullback R.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hR _
  let J (l : Over.mk v ⟶ R) := SSet.yonedaEquiv (pointLift l)
  have endpoint {f g : Over.mk v ⟶ R} (L : HemisphereChartPrism f g)
      (i : I _⦋0⦌) (l : Over.mk v ⟶ R) (hi : endInclusion Pt i ≫ L.map = l.left) :
      L.fiberInterval.app (op ⦋0⦌) i = J l := by
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv (L.fiberInterval_end i l hi)
  let : IsIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩
  let pr (L : I ⟶ pullback R.hom v) :=
    (mapHomotopyCategory L).mapIso (asIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}))
  have liftIso {f g : Over.mk v ⟶ R} (L : HemisphereChartPrism f g) :
      Nonempty (HomotopyCategory.mk (J f) ≅ HomotopyCategory.mk (J g)) := by
    have e := pr L.fiberInterval
    change HomotopyCategory.mk (L.fiberInterval.app (op ⦋0⦌) SSet.coherentIso.x₀) ≅
      HomotopyCategory.mk (L.fiberInterval.app (op ⦋0⦌) SSet.coherentIso.x₁) at e
    rw [endpoint L _ f L.zero, endpoint L _ g L.one] at e
    exact ⟨e⟩
  obtain ⟨e⟩ := liftIso H
  obtain ⟨e'⟩ := liftIso K
  obtain ⟨L, h₀, h₁⟩ := exists_coherentIso_of_isomorphic_vertices (e ≪≫ e')
  let W : Pt ⊗ I ⟶ R.left := snd _ _ ≫ L ≫ pullback.fst _ _
  have hEnd (i : I _⦋0⦌) (l : Over.mk v ⟶ R) (hi : L.app (op ⦋0⦌) i = J l) :
      endInclusion Pt i ≫ W = l.left := by
    have he : (SSet.const i : Pt ⟶ I) ≫ L = pointLift l := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hi
    rw [show W = snd _ _ ≫ L ≫ pullback.fst _ _ from rfl, lift_snd_assoc,
      reassoc_of% he, pullback.lift_fst]
  refine ⟨⟨W, hEnd _ f h₀, hEnd _ h h₁, ?_⟩⟩
  have he : snd Pt I ≫ L ≫ pullback.snd R.hom v = fst Pt I :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [W, Category.assoc, pullback.condition]
  exact (reassoc_of% he) _

/-- Reverse a prism over its unchanged projection. -/
theorem nonempty_symm {f g : A ⟶ B} (H : HemisphereChartPrism f g) :
    Nonempty (HemisphereChartPrism g f) := by
  let : IsIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩
  obtain ⟨v, h₀, h₁⟩ := exists_coherentIso_of_isomorphic_vertices
    (asIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u})).symm
  have move (i j : I _⦋0⦌) (h : v.app (op ⦋0⦌) i = j) :
      endInclusion A.left i ≫ (A.left ◁ v) = endInclusion A.left j := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.const_comp, h, lift_snd]
  exact ⟨⟨(A.left ◁ v) ≫ H.map,
    by rw [← Category.assoc, move _ _ h₀, H.one],
    by rw [← Category.assoc, move _ _ h₁, H.zero],
    by rw [Category.assoc, H.base, whiskerLeft_fst_assoc]⟩⟩

/-- Two lifts through a trivial Kan fibration give a prism over the
projected coordinates, hence over the original base. -/
theorem of_trivialLift {f g : A ⟶ B} (q : B ⟶ C)
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q.left) (h : f ≫ q = g ≫ q) :
    Nonempty (HemisphereChartPrism f g) := by
  obtain ⟨H, h₀, h₁, hb⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hq
    (rfl : f.left ≫ q.left = _) (congrArg Over.Hom.left h.symm)
  refine ⟨⟨H, h₀, h₁, ?_⟩⟩
  rw [← CategoryTheory.Over.w q, ← Category.assoc, hb]
  simp only [Category.assoc, CategoryTheory.Over.w]

end HemisphereChartPrism

private abbrev chartIdentity {S : SSet.{u}} (a : S _⦋0⦌) :
    Over.mk (pointClass a) ⟶ pointRepresentable a :=
  Over.homMk (SSet.const (overcategoryVertex (Edge.id a))) (pointProjection_edge (Edge.id a))

private theorem representable_rightFibrations {S : SSet.{u}} [S.Quasicategory] (a : S _⦋0⦌) :
    rightFibrations (pointRepresentable a).hom :=
  (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)

private theorem classifierTarget_rightFibrations {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ) :
    rightFibrations (fatHemisphereTargetInSlice e i).hom :=
  rightFibrations.of_isPullback (IsPullback.of_hasPullback
    (fatHemisphereTargetEvaluation e i) (fatBoundaryBaseMap e))
    (fatHemisphereTargetEvaluation_rightFibrations e i)

/-- The inverse comparison can be chosen with the reverse comparison at
any specified identity probe. Both inverse homotopies live over the base. -/
private theorem exists_inverse_at_chartIdentity {S : SSet.{u}} [S.Quasicategory]
    {a b : S _⦋0⦌} (f : pointRepresentable b ⟶ pointRepresentable a)
    (hf : categoricalEquivalences f.left) :
    ∃ g : pointRepresentable a ⟶ pointRepresentable b,
      categoricalEquivalences g.left ∧
      Nonempty (HemisphereChartPrism (chartIdentity a) (chartIdentity a ≫ g ≫ f)) := by
  let j := chartIdentity a
  let : (pointRepresentable a).left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (pointRepresentable b).left.Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨g, H, hg, h₀, h₁, hb⟩ := exists_coherentInverseOverRightFibration f hf
    (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨k, K, _, k₀, k₁, kb⟩ := exists_coherentInverseOverRightFibration g hg
    (isRightFibration_simplicialOvercategoryProjection _)
  let H' : HemisphereChartPrism (f ≫ g) (𝟙 (pointRepresentable b)) := ⟨H, h₀, h₁, hb⟩
  let K' : HemisphereChartPrism (g ≫ k) (𝟙 (pointRepresentable a)) := ⟨K, k₀, k₁, kb⟩
  have h₁' : HemisphereChartPrism (j ≫ g ≫ f ≫ g ≫ k) (j ≫ g ≫ k) := by
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using H'.whisker (j ≫ g) k
  have h₂' : HemisphereChartPrism (j ≫ g ≫ f ≫ g ≫ k) (j ≫ g ≫ f) := by
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using K'.whisker (j ≫ g ≫ f) (𝟙 (pointRepresentable a))
  have h₃' : HemisphereChartPrism (j ≫ g ≫ k) j := by
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using K'.whisker j (𝟙 (pointRepresentable a))
  obtain ⟨h₁''⟩ := h₁'.nonempty_symm
  obtain ⟨h₃''⟩ := h₃'.nonempty_symm
  obtain ⟨Q⟩ := h₃''.transAtPoint (representable_rightFibrations a) h₁''
  exact ⟨g, hg, Q.transAtPoint (representable_rightFibrations a) h₂'⟩

/-- Two lifts of the same marked edge with a common terminal vertex induce
a coherent interval at its source in the actual right-fibration fiber. -/
private theorem exists_chartPrism_of_edgeLifts {S : SSet.{u}} {R : Over S}
    (hR : rightFibrations R.hom) {v : Pt ⟶ S} {a b : Over.mk v ⟶ R}
    (k : (Δ[1] : SSet.{u}) ⟶ S) (hk : stdSimplex.δ 1 ≫ k = v)
    (L M : (Δ[1] : SSet.{u}) ⟶ R.left)
    (hL : L ≫ R.hom = k) (hM : M ≫ R.hom = k)
    (h₀ : stdSimplex.δ 1 ≫ L = a.left) (h₁ : stdSimplex.δ 1 ≫ M = b.left)
    (h₂ : stdSimplex.δ 0 ≫ L = stdSimplex.δ 0 ≫ M) :
    Nonempty (HemisphereChartPrism a b) := by
  let E := sectionSpaceHomEquiv R.hom k Pt
  let asSection (l : (Δ[1] : SSet.{u}) ⟶ R.left) (hl : l ≫ R.hom = k) :=
    E.symm ⟨fst _ _ ≫ l, by rw [Category.assoc, hl]⟩
  have eval (l : (Δ[1] : SSet.{u}) ⟶ R.left) (hl : l ≫ R.hom = k) (i : Fin 2) :
      asSection l hl ≫ edgeSectionEvaluation R.hom k i ≫
        pullback.fst R.hom (stdSimplex.δ i ≫ k) = stdSimplex.δ i ≫ l := by
    rw [edgeSectionEvaluation_fst_eq_family]
    change _ ≫ stdSimplex.δ i ▷ Pt ≫ (E (asSection l hl)).val = _
    rw [Equiv.apply_symm_apply]
    rw [whiskerRight_fst_assoc, lift_fst_assoc]
    have hId : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Pt ⟶ Pt) = 𝟙 Pt :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId, Category.id_comp]
  have hterm : asSection L hL ≫ edgeSectionEvaluation R.hom k 0 =
      asSection M hM ≫ edgeSectionEvaluation R.hom k 0 := by
    apply pullback.hom_ext
    · simp only [Category.assoc, eval L hL, eval M hM, h₂]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨H, hl, hm, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations R.hom hR k) rfl hterm.symm
  let V := H ≫ edgeSectionEvaluation R.hom k 1
  refine ⟨⟨V ≫ pullback.fst _ _, ?_, ?_, ?_⟩⟩
  · change lift (𝟙 Pt) (SSet.const SSet.coherentIso.x₀) ≫ _ = _
    simp only [V, Category.assoc, reassoc_of% hl, eval L hL, h₀]
  · change lift (𝟙 Pt) (SSet.const SSet.coherentIso.x₁) ≫ _ = _
    simp only [V, Category.assoc, reassoc_of% hm, eval M hM, h₁]
  · rw [Category.assoc, pullback.condition]
    have hv : V ≫ pullback.snd R.hom (stdSimplex.δ 1 ≫ k) = fst Pt I :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hv, hk]
    rfl

/-- Read a literal marked restriction edge as a based comparison with its
represented map. The terminal value is the prescribed target identity. -/
private theorem exists_restrictionPrism_of_markedEdge
    {S : SSet.{u}} {R : Over S} (hR : rightFibrations R.hom)
    {a b : S _⦋0⦌} (r : pointRepresentable a ⟶ pointRepresentable b)
    (T : pointRepresentable b ⟶ R) (s : Over.mk (pointClass a) ⟶ R)
    (L : (Δ[1] : SSet.{u}) ⟶ R.left)
    (hL : L ≫ R.hom = SSet.yonedaEquiv.symm (representedEdge r).edge)
    (h₀ : stdSimplex.δ 1 ≫ L = s.left)
    (h₁ : stdSimplex.δ 0 ≫ L = (chartIdentity b ≫ T).left) :
    Nonempty (HemisphereChartPrism s (chartIdentity a ≫ r ≫ T)) := by
  let e := representedEdge r
  let w := triangleEdgeInSlice (Edge.CompStruct.compId e)
  let M := SSet.yonedaEquiv.symm w.edge ≫ T.left
  have hM : M ≫ R.hom = SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc, CategoryTheory.Over.w]
    exact (SSet.yonedaEquiv_symm_comp w.edge (pointRepresentable b).hom).trans
      (triangleEdgeInSlice_projection (Edge.CompStruct.compId e))
  have hm₀ : stdSimplex.δ 1 ≫ M = (chartIdentity a ≫ r ≫ T).left := by
    rw [← Category.assoc, w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      representedEdge_value]
    rfl
  have hm₁ : stdSimplex.δ 0 ≫ M = (chartIdentity b ≫ T).left := by
    rw [← Category.assoc, w.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rfl
  exact exists_chartPrism_of_edgeLifts hR _ (e.δ_one_yonedaEquiv_symm.trans
    (SSet.yonedaEquiv_symm_zero a)) L M hL hM h₀ hm₀ (h₁.trans hm₁.symm)

section Native

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
  {e : Edge x y} {i : ℕ} {τ : SphereTruncation y (i + 1)}
  {P : BoundarySourceProduct e τ} {υ : SphereTruncation (overcategoryVertex e) i}

private abbrev nativeSourceLeg (e : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct e τ) :=
  (sourceRepresentableComparisonData e i τ P).val ≫ thinToFatSourceInSlice e i

private abbrev nativeJoinedLeg (e : Edge x y) (i : ℕ) :=
  nativeTargetIncl e i ≫ thinToFatTargetInSlice e i

/-- The exact identity interval and its extension to the whole
representable, with the same comparison maps. -/
structure HemisphereIdentityComparison {D : SSet.{u}} {a b c d : D _⦋0⦌}
    (n : pointRepresentable a ⟶ pointRepresentable b)
    (r : pointRepresentable c ⟶ pointRepresentable d) where
  source : pointRepresentable a ⟶ pointRepresentable c
  target : pointRepresentable b ⟶ pointRepresentable d
  source_equivalence : categoricalEquivalences source.left
  target_equivalence : categoricalEquivalences target.left
  interval : HemisphereChartPrism (chartIdentity a ≫ n ≫ target) (chartIdentity a ≫ source ≫ r)
  prism : HemisphereChartPrism (n ≫ target) (source ≫ r)
  restrict_prism : ((chartIdentity a).left ▷ I) ≫ prism.map = interval.map

set_option maxHeartbeats 550000 in
private theorem exists_identityComparison_of_marks {D : SSet.{u}} [D.Quasicategory]
    {a b c d : D _⦋0⦌} {A B : Over D}
    (N : pointRepresentable a ⟶ pointRepresentable b)
    (r : pointRepresentable c ⟶ pointRepresentable d)
    (m : pointRepresentable c ⟶ pointRepresentable a)
    (s : pointRepresentable a ⟶ pointRepresentable c)
    (t : pointRepresentable b ⟶ pointRepresentable d)
    (U : pointRepresentable a ⟶ A) (S : pointRepresentable c ⟶ A)
    (F : A ⟶ B) (V : B ⟶ pointRepresentable b) (T : pointRepresentable d ⟶ B)
    (hs : categoricalEquivalences s.left) (ht : categoricalEquivalences t.left)
    (hF : rightFibrations B.hom)
    (hN : N = U ≫ F ≫ V)
    (invProduct : HemisphereChartPrism (chartIdentity a) (chartIdentity a ≫ s ≫ m))
    (sourceMark : HemisphereChartPrism (m ≫ U) S)
    (restriction : HemisphereChartPrism
      (chartIdentity c ≫ S ≫ F) (chartIdentity c ≫ r ≫ T))
    (Ht' : HemisphereChartPrism ((T ≫ V) ≫ t) (𝟙 (pointRepresentable d))) :
    ∃ W : HemisphereIdentityComparison N r, W.source = s ∧ W.target = t := by
  let j := chartIdentity a
  let v := T ≫ V
  have H₀ : HemisphereChartPrism (j ≫ N ≫ t) (j ≫ s ≫ m ≫ U ≫ F ≫ V ≫ t) := by
    simpa only [Category.assoc, Category.id_comp, hN] using invProduct.whisker
      (𝟙 (Over.mk (pointClass a))) (U ≫ F ≫ V ≫ t)
  have H₁ : HemisphereChartPrism (j ≫ s ≫ m ≫ U ≫ F ≫ V ≫ t) (j ≫ s ≫ S ≫ F ≫ V ≫ t) := by
    simpa only [Category.assoc] using sourceMark.whisker (j ≫ s) (F ≫ V ≫ t)
  -- Extend at the strict source identity before evaluating at the image
  -- of the original point.
  obtain ⟨H, h₀', h₁', _, hbase⟩ := exists_representedPrism_of_identityInterval
    hF (S ≫ F) (r ≫ T) restriction.map restriction.zero restriction.one restriction.base
  let H' : HemisphereChartPrism (S ≫ F) (r ≫ T) := ⟨H, h₀', h₁', hbase⟩
  have H₂ : HemisphereChartPrism (j ≫ s ≫ S ≫ F ≫ V ≫ t) (j ≫ s ≫ r ≫ v ≫ t) := by
    simpa only [v, Category.assoc] using H'.whisker (j ≫ s) (V ≫ t)
  have H₃ : HemisphereChartPrism (j ≫ s ≫ r ≫ v ≫ t) (j ≫ s ≫ r) := by
    simpa only [v, Category.assoc, Category.id_comp, Category.comp_id] using
      Ht'.whisker (j ≫ s ≫ r) (𝟙 (pointRepresentable d))
  let hb := representable_rightFibrations d
  obtain ⟨W₁⟩ := H₀.transAtPoint hb H₁
  obtain ⟨W₂⟩ := W₁.transAtPoint hb H₂
  obtain ⟨W⟩ := W₂.transAtPoint hb H₃
  obtain ⟨H, hH₀, hH₁, hW, hHb⟩ := exists_representedPrism_of_identityInterval
    hb (N ≫ t) (s ≫ r) W.map W.zero W.one W.base
  exact ⟨⟨s, t, hs, ht, W, ⟨H, hH₀, hH₁, hHb⟩, hW⟩, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
/-- Construct both comparisons and the identity interval from a marked
classifier diagram. The restriction input is a lift of the literal strict
edge, with the strict source and target probe values at its ends. -/
theorem exists_originalHemisphereIdentityComparison
    {a b c d : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (productEval : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (inclusion : pointRepresentable d ⟶ pointRepresentable b)
    (equator : pointRepresentable d ⟶ nativeTargetCones e i)
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i)
    (hp : categoricalEquivalences product.left)
    (hpEval : categoricalEquivalences productEval.left)
    (hι : categoricalEquivalences inclusion.left)
    (heq : categoricalEquivalences equator.left)
    (sourceMark : HemisphereChartPrism (product ≫ productEval ≫ nativeSourceLeg e i τ P) S)
    (targetMark : inclusion ≫ T = equator ≫ nativeJoinedLeg e i)
    (L : (Δ[1] : SSet.{u}) ⟶ (fatHemisphereTargetInSlice e i).left)
    (hL : L ≫ (fatHemisphereTargetInSlice e i).hom = SSet.yonedaEquiv.symm (representedEdge r).edge)
    (h₀ : stdSimplex.δ 1 ≫ L = (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e i).left)
    (h₁ : stdSimplex.δ 0 ≫ L = (chartIdentity b ≫ T).left) :
    ∃ W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e i τ P υ) r,
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ product ≫ productEval)) ∧
      ∃ q : nativeTargetCones e i ⟶ nativeTargetCones e i,
        categoricalEquivalences q.left ∧ Nonempty (HemisphereChartPrism
          (equator ≫ q ≫ evaluatedSphereToRepresentable e i υ ≫ W.target) inclusion) := by
  let N := nativeBoundaryRepresentableMap e i τ P υ
  let F := fatHemisphereRestrictionInSlice e i
  let U := nativeSourceLeg e i τ P
  let J := nativeJoinedLeg e i
  obtain ⟨U', V, _, q, G, _, hU', _, hV, hq, hN, _, hG₁, _, _, _, hjoined, _⟩ :=
    exists_nativeBoundaryFatComparisonPrism e i τ P υ
  change U' = U at hU'
  subst U'
  let m := product ≫ productEval
  have hm : categoricalEquivalences m.left := categoricalEquivalences.comp_mem _ _ hp hpEval
  obtain ⟨s, hs, ⟨invProduct⟩⟩ := exists_inverse_at_chartIdentity m hm
  have hT : categoricalEquivalences T.left := by
    apply categoricalEquivalences.of_precomp _ _ hι
    change categoricalEquivalences (inclusion ≫ T).left
    rw [targetMark]
    exact categoricalEquivalences.comp_mem _ _ heq
      (categoricalEquivalences.comp_mem _ _ (nativeTargetComparison_categoricalEquivalences e i)
        (thinToFatTargetInSlice_categorical e i))
  let v := T ≫ V
  let : (pointRepresentable (overcategoryVertex υ.evaluation)).left.Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨t, Ht, ht, ht₀, ht₁, htBase⟩ := exists_coherentInverseOverRightFibration v
    (categoricalEquivalences.comp_mem _ _ hT hV) (isRightFibration_simplicialOvercategoryProjection _)
  let Ht' : HemisphereChartPrism (v ≫ t) (𝟙 (pointRepresentable b)) := ⟨Ht, ht₀, ht₁, htBase⟩
  have hJV : J ≫ V = q ≫ evaluatedSphereToRepresentable e i υ := by
    apply Over.OverMorphism.ext
    change J.left ≫ V.left = (q ≫ evaluatedSphereToRepresentable e i υ).left
    calc
      _ = (J.left ≫ endInclusion _ SSet.coherentIso.x₁) ≫ G := by
        rw [Category.assoc, hG₁]
      _ = endInclusion _ SSet.coherentIso.x₁ ≫ ((J.left ▷ I) ≫ G) := by
        rw [← Category.assoc, endInclusion_natural]
      _ = _ := by
        rw [show (J.left ▷ I) ≫ G = fst _ _ ≫
          (q ≫ evaluatedSphereToRepresentable e i υ).left from hjoined]
        rw [lift_fst_assoc, Category.id_comp]
  have hιv : inclusion ≫ v = equator ≫ q ≫ evaluatedSphereToRepresentable e i υ := by
    change inclusion ≫ T ≫ V = _
    rw [← Category.assoc inclusion T, targetMark, Category.assoc, hJV]
  have hEquator : HemisphereChartPrism
      (equator ≫ q ≫ evaluatedSphereToRepresentable e i υ ≫ t) inclusion := by
    have h : HemisphereChartPrism ((inclusion ≫ v) ≫ t) inclusion := by
      simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
        Ht'.whisker inclusion (𝟙 (pointRepresentable b))
    rw [hιv] at h
    simpa only [Category.assoc] using h
  obtain ⟨restriction⟩ := exists_restrictionPrism_of_markedEdge
    (classifierTarget_rightFibrations e i) r T (chartIdentity a ≫ S ≫ F) L hL h₀ h₁
  have mark : HemisphereChartPrism (m ≫ U) S := by
    simpa only [m, Category.assoc] using sourceMark
  obtain ⟨W, hSource, hTarget⟩ := exists_identityComparison_of_marks
    N r m s t U S F V T hs ht (classifierTarget_rightFibrations e i) hN
    invProduct mark restriction Ht'
  refine ⟨W, ⟨?_⟩, q, hq, ⟨?_⟩⟩
  · rw [hSource]
    exact invProduct
  · rw [hTarget]
    exact hEquator

/-- In thin coordinates the source comparison is a trivial lift of the
sphere and its last-vertex base. Agreement of those projections supplies
the source mark after including the thin classifier. -/
theorem exists_hemisphereSourceMark_of_pairProjection
    {a c : (boundarySlice e) _⦋0⦌}
    (p : pointRepresentable a ⟶ pointRepresentable c)
    (c₀ : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (v : pointRepresentable a ⟶ sourceOver e i)
    (hpair : (p ≫ c₀ ≫ (sourceRepresentableComparisonData e i τ P).val).left ≫
      hemisphereSourceComparison e i = v.left ≫ hemisphereSourceComparison e i) :
    Nonempty (HemisphereChartPrism (p ≫ c₀ ≫ nativeSourceLeg e i τ P)
      (v ≫ thinToFatSourceInSlice e i)) := by
  let ev := coneEvaluation y (sphereLast i)
  let d := edgeTargetSlice e
  let Q : Over (boundarySlice e) := Over.mk (pullback.snd ev d ≫ (nativeBaseIso e).inv)
  let q : sourceOver e i ⟶ Q := Over.homMk (hemisphereSourceComparison e i) (by
    change _ ≫ (pullback.snd ev d ≫ (nativeBaseIso e).inv) =
      hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv
    rw [← Category.assoc, hemisphereSourceComparison_projection])
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q.left :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ hemisphereSourceComparison_trivialKanFibrations e i
  obtain ⟨H⟩ := HemisphereChartPrism.of_trivialLift q hq (Over.OverMorphism.ext hpair)
  exact ⟨by simpa only [Category.id_comp, Category.assoc] using
    H.whisker (𝟙 (pointRepresentable a)) (thinToFatSourceInSlice e i)⟩

/-- The marked comparison has a square in the original iterated slice
whose two triangles share the literal native composite as diagonal. -/
theorem HemisphereIdentityComparison.exists_square
    {a b : (boundarySlice e) _⦋0⦌}
    {r : pointRepresentable a ⟶ pointRepresentable b}
    (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e i τ P υ) r) :
    ∃ V : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ boundarySlice e,
      SSet.ι₀ ≫ V = SSet.yonedaEquiv.symm (nativeBoundaryEdge e i τ P υ).edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ V = SSet.yonedaEquiv.symm (representedEdge W.target).edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ V = SSet.yonedaEquiv.symm (representedEdge W.source).edge ∧
      SSet.ι₁ ≫ V = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      SimplicialSquareGluing.diagonal ≫ V = SSet.yonedaEquiv.symm
        (representedEdge (nativeBoundaryRepresentableMap e i τ P υ ≫ W.target)).edge :=
  exists_representedBoundarySquare_of_prism _ W.source W.target r W.prism.map
    W.prism.zero W.prism.one W.prism.base

end Native

section Reflection

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

variable {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z} {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}

set_option maxHeartbeats 900000 in
/-- Reflect the marked square through the supplied source unit and supplied
equator unit. Both comparison triangles use their original projected edges. -/
theorem HemisphereIdentityComparison.exists_reflected
    {F : pointSlice C y ⟶ pointSlice C x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    {a b : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    {r : pointRepresentable a ⟶ pointRepresentable b}
    (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ) r)
    {a' b' : (pointSlice C x) _⦋0⦌}
    (η : Edge ((triangleBoundaryProjection σ).app _ a) a')
    (θ : Edge ((triangleBoundaryProjection σ).app _ b) b')
    (δ : Edge a' b')
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm η.edge))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm θ.edge))
    (hδ : ⟪η⟫ ≫ ⟪δ⟫ = ⟪(representedEdge r).map (triangleBoundaryProjection σ)⟫ ≫ ⟪θ⟫) :
    ∃ (s' : Edge _ a') (t' : Edge _ b'), IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
      ⟪B.sourceUnit⟫ ≫ ⟪s'⟫ =
        ⟪(representedEdge W.source).map (triangleBoundaryProjection σ)⟫ ≫ ⟪η⟫ ∧
      ⟪υ.unit.map (triangleBoundaryProjection σ)⟫ ≫ ⟪t'⟫ =
        ⟪(representedEdge W.target).map (triangleBoundaryProjection σ)⟫ ≫ ⟪θ⟫ ∧
      ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ :=
  B.exists_reflectedComparison_of_prism W.source W.source_equivalence W.target W.target_equivalence
    r W.prism.map W.prism.zero W.prism.one W.prism.base η θ δ hη hθ hδ

end Reflection

end

end HigherToposTheory.RelativeHomotopyBoundary
