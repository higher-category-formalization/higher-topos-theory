module

import all HigherToposTheory.Chapter6.OriginalHemisphere.TargetEvaluationCoherentInverse
import all HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereStrictSlice
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictCoherentHemisphere
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison

/-!
The fixed native boundary and the evaluation-preserving comparison use one
fat classifier and one coherent interval over the original iterated slice.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

/-- Extend an interval of comparisons over a fixed base along a monomorphic
categorical equivalence, prescribing its terminal endpoint on the entire
larger family. -/
private theorem extendComparisonFromTerminal {S : SSet.{u}} {A B R : Over S}
    (j : A ⟶ B) [Mono j.left] (hj : categoricalEquivalences j.left)
    (hp : categoricalFibrations R.hom)
    (t : B ⟶ R) (H : A.left ⊗ SSet.coherentIso.{u} ⟶ R.left)
    (h₁ : endInclusion A.left SSet.coherentIso.x₁ ≫ H = (j ≫ t).left)
    (hbase : H ≫ R.hom = fst _ _ ≫ A.hom) :
    ∃ G : B.left ⊗ SSet.coherentIso.{u} ⟶ R.left,
      endInclusion B.left SSet.coherentIso.x₁ ≫ G = t.left ∧
      (j.left ▷ SSet.coherentIso.{u}) ≫ G = H ∧
      G ≫ R.hom = fst _ _ ≫ B.hom := by
  let I := SSet.coherentIso.{u}
  let P := (Δ[0] : SSet.{u})
  let i : P ⟶ I := SSet.const SSet.coherentIso.x₁
  let : Mono i := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j.left i
  have hi (T : SSet.{u}) : fst T P ≫ endInclusion T SSet.coherentIso.x₁ = T ◁ i := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id,
        CartesianMonoidalCategory.whiskerLeft_fst]
    · simp [i, SSet.comp_const]
  let b : B.left ⊗ P ⟶ R.left := fst _ _ ≫ t.left
  have hcompat : (j.left ▷ P) ≫ b = (A.left ◁ i) ≫ H := by
    rw [← hi, Category.assoc, h₁]
    simp [b]
  let c := Q.isPushout.desc b H hcompat
  have hleft : Q.inl ≫ Q.ι = B.left ◁ i := Q.inl_ι
  have hright : Q.inr ≫ Q.ι = j.left ▷ I := Q.inr_ι
  let sq : CommSq c Q.ι R.hom (fst B.left I ≫ B.hom) := ⟨by
    apply Q.isPushout.hom_ext
    · rw [reassoc_of% (Q.isPushout.inl_desc b H hcompat), reassoc_of% hleft]
      simp only [b, Category.assoc, CategoryTheory.Over.w, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [reassoc_of% (Q.isPushout.inr_desc b H hcompat), reassoc_of% hright, hbase,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, CategoryTheory.Over.w]⟩
  let : sq.HasLift := (hp _ (categoricalAnodyneExtensions_pushoutObjObjι Q (Or.inl hj))).sq_hasLift sq
  have htop : (B.left ◁ i) ≫ sq.lift = b := by
    rw [← hleft, Category.assoc, sq.fac_left, Q.isPushout.inl_desc]
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · let sec : B.left ⟶ B.left ⊗ P := lift (𝟙 B.left) (SSet.stdSimplex.isTerminalObj₀.from _)
    have hsec : sec ≫ fst B.left P = 𝟙 B.left := CartesianMonoidalCategory.lift_fst _ _
    let : Epi (fst B.left P) := epi_of_epi_fac hsec
    apply (cancel_epi (fst B.left P)).1
    rw [← Category.assoc, hi, htop]
  · rw [← hright, Category.assoc, sq.fac_left, Q.isPushout.inr_desc]

/-- The two target comparisons extend together to the fat classifier.
The fixed endpoint restricts to the Book's exact comparison. At the other
endpoint the joined equator uses the supplied last vertex and the recorded
change of choice, throughout the coherent interval. -/
theorem exists_nativeFatTargetComparisonPrism
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (k : targetOver e i ⟶ nativeTargetCones e i)
      (a : nativeTargetCones e i ⟶ nativeTargetCones e i)
      (G : (fatHemisphereTargetInSlice e i).left ⊗ SSet.coherentIso.{u} ⟶ _),
      categoricalEquivalences t.left ∧ categoricalEquivalences a.left ∧
      thinToFatTargetInSlice e i ≫ t = (targetRepresentableComparisonData e i υ).val ∧
      nativeTargetIncl e i ≫ k = 𝟙 _ ∧
      (thinToFatTargetInSlice e i).left ≫ endInclusion _ SSet.coherentIso.x₀ ≫ G =
        (k ≫ a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ G = t.left ∧
      ((nativeTargetIncl e i ≫ thinToFatTargetInSlice e i).left ▷ SSet.coherentIso.{u}) ≫ G =
        fst _ _ ≫ (a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      G ≫ (pointRepresentable (overcategoryVertex υ.evaluation)).hom =
        fst _ _ ≫ (fatHemisphereTargetInSlice e i).hom := by
  obtain ⟨t, ht, htEq⟩ := exists_nativeFatTargetComparison e i υ
  obtain ⟨k, a, H, hk, ha, h₀, h₁, hrel, hb⟩ := exists_nativeTarget_fixedChoiceTransport e i υ
  let j := thinToFatTargetInSlice e i
  let R := pointRepresentable (overcategoryVertex υ.evaluation)
  let : Mono j.left := thinToFatTargetInSlice_mono e i
  have hR : categoricalFibrations R.hom :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection _))
  obtain ⟨G, hG₁, hGj, hGb⟩ := extendComparisonFromTerminal j
    (thinToFatTargetInSlice_categorical e i) hR t H (h₁.trans (congrArg Over.Hom.left ht).symm) hb
  refine ⟨t, k, a, G, htEq, ha, ht, hk, ?_, hG₁, ?_, hGb⟩
  · rw [← Category.assoc, ← endInclusion_natural, Category.assoc, hGj, h₀]
  · change (((nativeTargetIncl e i).left ≫ j.left) ▷ SSet.coherentIso.{u}) ≫ G = _
    rw [comp_whiskerRight_assoc, hGj, hrel]

/-- The fixed represented boundary and the coherently transported last-vertex
evaluation use exactly the same fat restriction and the same source map.
The whole prism projects to the specified base in the iterated slice. -/
theorem exists_nativeBoundaryFatComparisonPrism
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (τ : SphereTruncation y (i + 1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ fatHemisphereSourceInSlice e i)
      (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (k : targetOver e i ⟶ nativeTargetCones e i)
      (a : nativeTargetCones e i ⟶ nativeTargetCones e i)
      (G : (fatHemisphereTargetInSlice e i).left ⊗ SSet.coherentIso.{u} ⟶ _)
      (H : (pointRepresentable (overcategoryVertex P.evaluation)).left ⊗ SSet.coherentIso.{u} ⟶ _),
      s = (sourceRepresentableComparisonData e i τ P).val ≫ thinToFatSourceInSlice e i ∧
      categoricalEquivalences s.left ∧ categoricalEquivalences t.left ∧ categoricalEquivalences a.left ∧
      nativeBoundaryRepresentableMap e i τ P υ = s ≫ fatHemisphereRestrictionInSlice e i ≫ t ∧
      nativeTargetIncl e i ≫ k = 𝟙 _ ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ G = t.left ∧
      H = ((s ≫ fatHemisphereRestrictionInSlice e i).left ▷ SSet.coherentIso.{u}) ≫ G ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ H =
        ((sourceRepresentableComparisonData e i τ P).val ≫ nativeHemisphereRestriction e i ≫
          k ≫ a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ H = (nativeBoundaryRepresentableMap e i τ P υ).left ∧
      ((nativeTargetIncl e i ≫ thinToFatTargetInSlice e i).left ▷ SSet.coherentIso.{u}) ≫ G =
        fst _ _ ≫ (a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      H ≫ (pointRepresentable (overcategoryVertex υ.evaluation)).hom =
        fst _ _ ≫ (pointRepresentable (overcategoryVertex P.evaluation)).hom := by
  let b := (sourceRepresentableComparisonData e i τ P).val
  let s := b ≫ thinToFatSourceInSlice e i
  let r := fatHemisphereRestrictionInSlice e i
  obtain ⟨t, k, a, G, htEq, ha, ht, hk, hG₀, hG₁, hrel, hGb⟩ :=
    exists_nativeFatTargetComparisonPrism e i υ
  have hw : nativeBoundaryRepresentableMap e i τ P υ = s ≫ r ≫ t := by
    change b ≫ nativeHemisphereRestriction e i ≫ (targetRepresentableComparisonData e i υ).val = _
    rw [← ht, ← Category.assoc (nativeHemisphereRestriction e i),
      hemisphereRestriction_thinToFatInSlice, Category.assoc, Category.assoc]
  refine ⟨s, t, k, a, G, ((s ≫ r).left ▷ SSet.coherentIso.{u}) ≫ G, rfl,
    categoricalEquivalences.comp_mem _ _ (sourceRepresentableComparisonData e i τ P).property
      (thinToFatSourceInSlice_categorical e i), htEq, ha, hw, hk, hG₁, rfl, ?_, ?_, hrel, ?_⟩
  · rw [← Category.assoc, endInclusion_natural, Category.assoc]
    have hsr : s ≫ r = (b ≫ nativeHemisphereRestriction e i) ≫ thinToFatTargetInSlice e i := by
      simp only [s, r, Category.assoc, ← hemisphereRestriction_thinToFatInSlice]
    rw [hsr, Over.comp_left, Category.assoc, hG₀]
    simp only [Over.comp_left, Category.assoc]
    rfl
  · rw [← Category.assoc, endInclusion_natural, Category.assoc, hG₁, hw]
    simp only [Category.assoc, Over.comp_left]
  · rw [Category.assoc, hGb, CartesianMonoidalCategory.whiskerRight_fst_assoc, CategoryTheory.Over.w]

/-- A source and target family with literal fat restriction lift together
along a single probe of the original iterated slice. Only the source
evaluation is needed to identify the base of both lifts. -/
theorem exists_liftedHemisphereRestrictionProbe {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : Edge x y) (i : ℕ) (A : Over (boundarySlice e))
    (v : A.left ⟶ fatHemisphereSource e i)
    (w : A.left ⟶ fatHemisphereTarget e i)
    (h : v ≫ fatHemisphereRestriction e i = w)
    (hbase : v ≫ fatHemisphereSourceEvaluation e i = A.hom ≫ fatBoundaryBaseMap e) :
    ∃ (v' : A ⟶ fatHemisphereSourceInSlice e i) (w' : A ⟶ fatHemisphereTargetInSlice e i),
      v'.left ≫ pullback.fst _ _ = v ∧
      w'.left ≫ pullback.fst _ _ = w ∧ v' ≫ fatHemisphereRestrictionInSlice e i = w' := by
  have hbase' : w ≫ fatHemisphereTargetEvaluation e i = A.hom ≫ fatBoundaryBaseMap e := by
    rw [← h, Category.assoc, fatHemisphereRestriction_evaluation, hbase]
  let v' := liftToClassifierPullback (fatBoundaryBaseMap e) A (Over.mk (fatHemisphereSourceEvaluation e i)) v hbase
  let w' := liftToClassifierPullback (fatBoundaryBaseMap e) A (Over.mk (fatHemisphereTargetEvaluation e i)) w hbase'
  refine ⟨v', w', pullback.lift_fst _ _ _, pullback.lift_fst _ _ _, ?_⟩
  let n : Over.mk (fatHemisphereSourceEvaluation e i) ⟶
      Over.mk (fatHemisphereTargetEvaluation e i) :=
    Over.homMk (fatHemisphereRestriction e i) (fatHemisphereRestriction_evaluation e i)
  have eq := (liftToClassifierPullback_naturality (fatBoundaryBaseMap e) (𝟙 A) n
    v w hbase hbase' (by
      change 𝟙 A.left ≫ w = v ≫ fatHemisphereRestriction e i
      rw [Category.id_comp, h])).symm
  change v' ≫ (Over.pullback (fatBoundaryBaseMap e)).map n = w'
  rw [eq, Category.id_comp]

variable {V : SmallSimplicialCategory.{u}} {B C : V} {D : SSet.{u}}

set_option maxHeartbeats 800000 in
/-- The lower/equator comparison is literal in the iterated slice once
the last vertex of the lower family is lifted. Both legs are classified
using the same composition prism with the given arrow on its base. -/
theorem exists_coherentHemisphereProbe_inSlice
    (J : simplicialNerveFunctor.obj V ⟶ D) (e : CoherentNerveEdge B C) (i : ℕ)
    {A : V} (T : Over (boundarySlice (chartArrow J e)))
    (l : T.left ⊗ Lower i ⟶ (A ⟶[SSet.{u}] B))
    (g : T.left ⊗ Sphere i ⟶ (A ⟶[SSet.{u}] C))
    (w : (T.left ◁ lowerSphere i) ≫ g =
      l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C e)))
    (hbase : coherentLiftClassifier J e ((T.left ◁ lowerPoint i) ≫ l) ≫
      fatRestrict edgeParameter (by rw [cylinderDiagram, CartesianMonoidalCategory.lift_snd_assoc,
        Category.id_comp]) = T.hom ≫ fatBoundaryBaseMap (chartArrow J e)) :
    ∃ (v' : T ⟶ fatHemisphereSourceInSlice (chartArrow J e) i)
      (w' : T ⟶ fatHemisphereTargetInSlice (chartArrow J e) i),
      v'.left ≫ pullback.fst _ _ = coherentHemisphereSource J e i l g w ∧
      w'.left ≫ pullback.fst _ _ = coherentHemisphereTarget J e i
        ((T.left ◁ equatorLower i) ≫ l) ((T.left ◁ upperSphere i) ≫ g)
        (coherentHemisphere_compatible e i l g w) ∧
      v' ≫ fatHemisphereRestrictionInSlice (chartArrow J e) i = w' := by
  apply exists_liftedHemisphereRestrictionProbe
  · exact coherentHemisphere_restriction J e i l g w
  · rw [coherentHemisphereSource_evaluation]
    exact hbase

section Represented

variable {S : SSet.{u}} [S.Quasicategory]
variable {a b c d : S _⦋0⦌}

omit [S.Quasicategory] in
/-- A homotopy over the base gives equal edge classes when evaluated at
the actual identity probe. The simplex witnessing the equality is in
the original point slice of the common target. -/
theorem representedEdge_homMk_eq_of_overPrism
    (r₀ r₁ : pointRepresentable c ⟶ pointRepresentable d)
    (H : (pointRepresentable c).left ⊗ SSet.coherentIso.{u} ⟶ (pointRepresentable d).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H = r₀.left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = r₁.left)
    (hb : H ≫ (pointRepresentable d).hom = fst _ _ ≫ (pointRepresentable c).hom) :
    HomotopyCategory.homMk (representedEdge r₀) = HomotopyCategory.homMk (representedEdge r₁) := by
  let I := SSet.coherentIso.{u}
  let v : I ⟶ (pointRepresentable c).left := SSet.const (overcategoryVertex (Edge.id c))
  let F : I ⟶ (pointRepresentable d).left := lift v (𝟙 I) ≫ H
  have hv (x : I _⦋0⦌) : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ I) ≫ F =
      (SSet.const (overcategoryVertex (Edge.id c)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        endInclusion (pointRepresentable c).left x ≫ H := by
    dsimp only [F]
    rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_lift,
      SSet.comp_const, show (SSet.const (overcategoryVertex (Edge.id c)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        𝟙 (pointRepresentable c).left = _ from Category.comp_id _]
    exact congrArg (fun j : (Δ[0] : SSet.{u}) ⟶ (pointRepresentable c).left ↦
      lift j (SSet.const x) ≫ H)
      (SSet.comp_const (SSet.const x : (Δ[0] : SSet.{u}) ⟶ I) (overcategoryVertex (Edge.id c)))
  have value (x : I _⦋0⦌) (m : pointRepresentable c ⟶ pointRepresentable d)
      (hm : endInclusion _ x ≫ H = m.left) :
      F.app _ x = overcategoryVertex (representedEdge m) := by
    have he : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ I) ≫ F =
        SSet.const (overcategoryVertex (representedEdge m)) := by
      rw [hv, hm]
      exact (representedEdge_value m).symm
    simpa only [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] using congrArg SSet.yonedaEquiv he
  have ha := value _ _ h₀
  have hd := value _ _ h₁
  let e := (SSet.coherentIso.hom.map F).ofEq ha hd
  have hp : SSet.yonedaEquiv.symm e.edge ≫ simplicialOvercategoryProjection (pointClass d) =
      SSet.yonedaEquiv.symm (Edge.id c).edge := by
    change SSet.yonedaEquiv.symm (F.app _ SSet.coherentIso.hom.edge) ≫
      (pointRepresentable d).hom = _
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, show F ≫ (pointRepresentable d).hom =
        SSet.const c from ?_]
    · rw [SSet.comp_const, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    · change (lift v (𝟙 I) ≫ H) ≫ (pointRepresentable d).hom = _
      rw [Category.assoc, hb, lift_fst_assoc]
      have hv' : v = SSet.stdSimplex.isTerminalObj₀.from I ≫
          SSet.const (overcategoryVertex (Edge.id c)) := (SSet.comp_const _ _).symm
      rw [hv', Category.assoc]
      change _ ≫ (SSet.const (overcategoryVertex (Edge.id c)) ≫
        simplicialOvercategoryProjection (pointClass c)) = _
      rw [pointProjection_edge, pointClass, SSet.comp_const]
  obtain ⟨σ⟩ := compStruct_of_sliceEdge e hp
  rw [← HomotopyCategory.homMk_comp_homMk σ, HomotopyCategory.homMk_id, Category.id_comp]

/-- If the source comparison is a monomorphic equivalence, the prescribed
prism of represented maps can be realized by a commuting square over the
unchanged base. The change of the right-hand restriction is coherent and
fixes its edge class in the original slice. -/
theorem exists_representedBoundarySquare_of_monoPrism
    (m : pointRepresentable a ⟶ pointRepresentable b)
    (s : pointRepresentable a ⟶ pointRepresentable c) [Mono s.left]
    (hs : categoricalEquivalences s.left)
    (t : pointRepresentable b ⟶ pointRepresentable d)
    (r : pointRepresentable c ⟶ pointRepresentable d)
    (H : (pointRepresentable a).left ⊗ SSet.coherentIso.{u} ⟶ (pointRepresentable d).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H = (m ≫ t).left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = (s ≫ r).left)
    (hb : H ≫ (pointRepresentable d).hom = fst _ _ ≫ (pointRepresentable a).hom) :
    ∃ r' : pointRepresentable c ⟶ pointRepresentable d,
      m ≫ t = s ≫ r' ∧ HomotopyCategory.homMk (representedEdge r') =
        HomotopyCategory.homMk (representedEdge r) := by
  have hp : categoricalFibrations (pointRepresentable d).hom :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection _))
  obtain ⟨G, hG₁, hGs, hGb⟩ := extendComparisonFromTerminal s hs hp r H h₁ hb
  let r' : pointRepresentable c ⟶ pointRepresentable d :=
    Over.homMk (endInclusion _ SSet.coherentIso.x₀ ≫ G) (by
      rw [Category.assoc, hGb, lift_fst_assoc, Category.id_comp])
  have hw : m ≫ t = s ≫ r' := by
    apply Over.OverMorphism.ext
    change _ = s.left ≫ endInclusion _ SSet.coherentIso.x₀ ≫ G
    rw [← Category.assoc, ← endInclusion_natural, Category.assoc, hGs, h₀]
  exact ⟨r', hw, representedEdge_homMk_eq_of_overPrism r' r G rfl hG₁ hGb⟩

end Represented

section Triangle

variable {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}
  {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

/-- The relative prism gives the comparison of the actual unreflected
edge using the prescribed strict restriction class. -/
theorem triangleBoundaryEdge_compare_of_monoPrism
    {a b : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ pointRepresentable a)
    [Mono s.left] (hs : categoricalEquivalences s.left)
    (t : pointRepresentable (overcategoryVertex υ.evaluation) ⟶ pointRepresentable b)
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (H : (pointRepresentable (overcategoryVertex P.evaluation)).left ⊗ SSet.coherentIso.{u} ⟶
      (pointRepresentable b).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H =
      (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ ≫ t).left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = (s ≫ r).left)
    (hb : H ≫ (pointRepresentable b).hom =
      fst _ _ ≫ (pointRepresentable (overcategoryVertex P.evaluation)).hom) :
    ⟪triangleBoundaryEdge σ i τ P υ⟫ ≫
      ⟪(representedEdge t).map (triangleBoundaryProjection σ)⟫ =
    ⟪(representedEdge s).map (triangleBoundaryProjection σ)⟫ ≫
      ⟪(representedEdge r).map (triangleBoundaryProjection σ)⟫ := by
  obtain ⟨r', hsquare, hr⟩ := exists_representedBoundarySquare_of_monoPrism
    (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ) s hs t r H h₀ h₁ hb
  have w := triangleBoundaryEdge_compare_represented r' s t hsquare
  have eq := congrArg (SSet.mapHomotopyCategory (triangleBoundaryProjection σ)).map hr
  simp only [mapHomotopyCategory_map_homMk] at eq
  rwa [eq] at w

set_option maxHeartbeats 800000 in
/-- Once the represented prism is available, the comparison descends
through both literal truncation units of the original boundary. -/
theorem OriginalTriangleBoundary.exists_reflectedComparison_of_monoPrism
    {F : pointSlice C y ⟶ pointSlice C x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    {a b : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ pointRepresentable a)
    [Mono s.left] (hs : categoricalEquivalences s.left)
    (t : pointRepresentable (overcategoryVertex υ.evaluation) ⟶ pointRepresentable b)
    (ht : categoricalEquivalences t.left)
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (H : (pointRepresentable (overcategoryVertex P.evaluation)).left ⊗ SSet.coherentIso.{u} ⟶
      (pointRepresentable b).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H =
      (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ ≫ t).left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = (s ≫ r).left)
    (hb : H ≫ (pointRepresentable b).hom =
      fst _ _ ≫ (pointRepresentable (overcategoryVertex P.evaluation)).hom)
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
      ⟪B.sourceUnit⟫ ≫ ⟪s'⟫ = ⟪(representedEdge s).map (triangleBoundaryProjection σ)⟫ ≫ ⟪η⟫ ∧
      ⟪υ.unit.map (triangleBoundaryProjection σ)⟫ ≫ ⟪t'⟫ =
        ⟪(representedEdge t).map (triangleBoundaryProjection σ)⟫ ≫ ⟪θ⟫ ∧
      ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ := by
  let Q := triangleBoundaryProjection σ
  have isoMap {v w : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
      (k : pointRepresentable v ⟶ pointRepresentable w) (hk : categoricalEquivalences k.left) :
      IsIso ⟪(representedEdge k).map Q⟫ := by
    let : IsIso ⟪representedEdge k⟫ := representedEdge_isIso k hk
    rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  exact B.exists_reflectedComparison η θ _ δ hη hθ hδ _ _ (isoMap s hs) (isoMap t ht)
    (triangleBoundaryEdge_compare_of_monoPrism s hs t r H h₀ h₁ hb)

end Triangle

end

end HigherToposTheory.RelativeHomotopyBoundary
