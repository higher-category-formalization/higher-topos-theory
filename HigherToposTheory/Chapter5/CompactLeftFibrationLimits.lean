module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter4.RelativeNerveOverBase
import HigherToposTheory.Chapter5.ContinuousFunctorLimits
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter4.SimplexCategoryCardinality
import LeanFormalizations.Quasicategories.CofinalComposition
import all LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter2.BifibrationFiberwiseEquivalence
import HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations

/-!
# Homotopy limits of compact left fibrations

[HTT Lemma 5.3.4.8 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=415),
April 9, 2017, printed p. 397.
For `C` with small `κ`-filtered colimits, `κ`-compact left fibrations over `C` are stable under
`κ`-small homotopy limits for the covariant model structure on `Over C`.

An injectively fibrant diagram `F : J ⥤ Over C` is extended to the right Kan extension `Φ` on `J`
with an initial object added, whose value at the new object is the limit of `F`. The relative nerve
of `Φ` is a left fibration over the product of `C` with the nerve. It classifies a cone in
`Fun(C, 𝒮)`, which is a limit cone by the lifting property of the relative nerve. The functors in
its base classify the values of `F`, hence are `κ`-continuous, and Lemma 5.3.4.7 applies.

* `IsCovariantHomotopyLimit`: homotopy limit cones in terms of the covariant classes, compared with
  `IsHomotopyLimit` in `isCovariantHomotopyLimit_iff_isHomotopyLimit`.
* `IsKappaCompactLeftFibration.of_isCovariantHomotopyLimit`: Lemma 5.3.4.8 (3).
* `IsKappaCompactLeftFibration.piObj`: products of `κ`-small families.
* `isKappaCompactLeftFibration_limit`: the limit of an injectively fibrant diagram.
* `hasCardinalLT_nerve_nonDegenerate_of_arrow`: for uncountable `κ`, the smallness condition on the
  index category only counts arrows.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

/-! ### Limit cones and sections of a left fibration -/

private theorem geometric_sectionRestriction_iff {K L X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : leftFibrations p) (i : K ⟶ L) (g : L ⟶ Y) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p g) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i p g) := by
  let : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (i ≫ g)).KanComplex := kanComplex_sectionSpace_left hp _
  exact geometric_iff_homotopyInverse (B := sectionSpace p (i ≫ g)) _

/-- For `Q` classifying a left fibration `p` over `S`, a cone over `S` with left anodyne apex in
`W` is sent by `Q` to a limit cone exactly when sections of `p` over `W` restrict to sections over
the diagram of the cone by a homotopy equivalence. -/
private theorem isLimitDiagram_classifiedCone_iff {E S W K : SSet.{u}} {p : E ⟶ S}
    (hp : leftFibrations p) (Q : UL.obj S ⟶ spaces.{u})
    (hQ : LeftFibrationCovariantZigzag (Over.mk (UL.map p))
      (Over.mk (pullback.snd pointedSpacesProjection Q)))
    (c : simplicialLeftCone K ⟶ W)
    (hc : leftAnodyneExtensions (simplicialLeftConePoint.app K ≫ c)) (g : W ⟶ S) :
    IsLimitDiagram ((liftLeftConeIso.{u, u + 1} K).inv ≫ UL.map (c ≫ g) ≫ Q) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K ≫ c) p g) := by
  have h₀ : IsLimitDiagram ((liftLeftConeIso.{u, u + 1} K).inv ≫ UL.map (c ≫ g) ≫ Q) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (c ≫ g)) := by
    have h : (liftLeftConeIso.{u, u + 1} K).inv ≫ UL.map (c ≫ g) ≫ Q =
        ((liftLeftConeIso.{u, u + 1} K).inv ≫ UL.map (c ≫ g)) ≫ Q := (Category.assoc _ _ _).symm
    refine (iff_of_eq (congrArg IsLimitDiagram h)).trans ?_
    rw [isLimitDiagram_iff_pointedSectionRestriction,
      sectionRestriction_iff_comp leftFibrations_pointedSpacesProjection]
    refine (hQ.sectionRestriction_iff _ _).symm.trans ?_
    refine hasSimplicialHomotopyInverse_uliftSectionRestriction_iff
      (simplicialLeftConeDiagram.app K) hp (c ≫ g)
      (Iso.refl _) (liftLeftConeIso.{u, u + 1} K) _ ?_
    rw [Iso.refl_hom, Category.id_comp]
    exact liftLeftConeIso_inclusion.{u, u + 1} K
  have hK : ∀ {A : SSet.{u}} (a : A ⟶ S), (sectionSpace p a).KanComplex :=
    fun a ↦ kanComplex_sectionSpace_left hp a
  let i := simplicialLeftConeDiagram.app K
  have hcof : IsLeftCofinal c := (isLeftCofinal_comp_iff (isLeftCofinal_of_leftAnodyne
    (leftAnodyneExtensions_simplicialJoinInl_point K)) c).1 (isLeftCofinal_of_leftAnodyne hc)
  let : (sectionSpace p g).KanComplex := hK g
  let : (sectionSpace p (c ≫ g)).KanComplex := hK _
  let : (sectionSpace p (i ≫ c ≫ g)).KanComplex := hK _
  have hr := (geometric_iff_homotopyInverse _).2
    (hcof.hasSimplicialHomotopyInverse_restriction hp g)
  have h : sectionSpaceRestriction c p g ≫ sectionSpaceRestriction i p (c ≫ g) =
      sectionSpaceRestriction (i ≫ c) p g := sectionSpaceRestrictTo_comp p c i rfl rfl
  have hcomp : HasSimplicialHomotopyInverse (sectionSpaceRestriction (i ≫ c) p g) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction c p g ≫ sectionSpaceRestriction i p (c ≫ g)) := by
    rw [h]
    exact (geometric_iff_homotopyInverse (B := sectionSpace p (i ≫ c ≫ g)) _).symm
  have h₂ : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [h₀, hcomp, ← geometric_iff_homotopyInverse]
  exact ⟨fun h ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ hr h,
    fun h ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ hr h⟩

/-- A classifying map restricts to a classifying map of a base change. -/
private theorem classified_of_isPullback {E E' S S' : SSet.{u}} {p : E ⟶ S} {p' : E' ⟶ S'}
    {a : E' ⟶ E} {b : S' ⟶ S} (h : IsPullback a p' p b) (hp : leftFibrations p)
    (Q : UL.obj S ⟶ spaces.{u})
    (hQ : LeftFibrationCovariantZigzag (Over.mk (UL.map p))
      (Over.mk (pullback.snd pointedSpacesProjection Q))) :
    LeftFibrationCovariantZigzag (Over.mk (UL.map p'))
      (Over.mk (pullback.snd pointedSpacesProjection (UL.map b ≫ Q))) := by
  let : PreservesLimitsOfShape WalkingCospan UL.{u} := by
    unfold UL SSet.uliftFunctor
    infer_instance
  have hU := h.map UL.{u}
  let e : Over.mk (UL.map p') ≅ (Over.pullback (UL.map b)).obj (Over.mk (UL.map p)) :=
    Over.isoMk hU.isoPullback hU.isoPullback_hom_snd
  let e' : Over.mk (pullback.snd pointedSpacesProjection (UL.map b ≫ Q)) ≅
      (Over.pullback (UL.map b)).obj (Over.mk (pullback.snd pointedSpacesProjection Q)) :=
    (Over.pullbackComp (UL.map b) Q).app (Over.mk pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso e
    (leftFibrations_pullbackObject _ _ (leftFibrations_uliftFunctor_map hp)))
    (Relation.EqvGen.trans _ _ _ (compactPullbackZigzag hQ (UL.map b))
      (LeftFibrationCovariantZigzag.of_iso e'.symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection)))

/-! ### The family of functors classified by a left fibration over a product -/

private theorem functionSpaceVertexEquiv_symm_curry_app {A T X : SSet.{u}} (φ : A ⊗ T ⟶ X)
    (t : T _⦋0⦌) : (functionSpaceVertexEquiv A X).symm ((curry φ).app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ φ := by
  apply (functionSpaceVertexEquiv A X).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (𝟙 A) (SSet.const t) ≫ φ) ≫ 𝟙 _))
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

variable {C T : SSet.{u}}

/-- A vertex as a vertex of the universe lift. -/
private def liftVertex {X : SSet.{u}} (x : X _⦋0⦌) : (UL.obj X) _⦋0⦌ := ULift.up x

/-- The family of functors on the lift of `C`, indexed by the lift of `T`, given by a functor on
the lift of `C × T`. -/
private def liftedFamily (Q : UL.obj (C ⊗ T) ⟶ spaces.{u}) :
    UL.obj T ⟶ (ihom (UL.obj C)).obj spaces.{u} :=
  curry ((Functor.Monoidal.μIso UL C T).hom ≫ Q)

private theorem liftedFamily_vertex (Q : UL.obj (C ⊗ T) ⟶ spaces.{u}) (t : T _⦋0⦌) :
    (functionSpaceVertexEquiv _ spaces.{u}).symm ((liftedFamily Q).app (op ⦋0⦌) (liftVertex t)) =
      UL.map (lift (𝟙 C) (SSet.const t)) ≫ Q := by
  rw [liftedFamily, functionSpaceVertexEquiv_symm_curry_app, ← Category.assoc]
  congr 1
  rw [← Iso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Functor.Monoidal.μIso_inv, Category.assoc, Functor.OplaxMonoidal.δ_fst, ← Functor.map_comp,
      lift_fst, lift_fst]
    rfl
  · rw [Functor.Monoidal.μIso_inv, Category.assoc, Functor.OplaxMonoidal.δ_snd, ← Functor.map_comp,
      lift_snd, lift_snd]
    rfl

private theorem liftedFamily_evalAtVertex (Q : UL.obj (C ⊗ T) ⟶ spaces.{u}) (x : C _⦋0⦌) :
    liftedFamily Q ≫ evalAtVertex (liftVertex x) spaces.{u} =
      UL.map (lift (stdSimplex.isTerminalObj₀.from T ≫ SSet.const x) (𝟙 T)) ≫ Q := by
  rw [comp_evalAtVertex, liftedFamily, uncurry_curry, ← Category.assoc]
  congr 1
  rw [← Iso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Functor.Monoidal.μIso_inv, Category.assoc, Functor.OplaxMonoidal.δ_fst, ← Functor.map_comp,
      lift_fst, lift_fst]
    rfl
  · rw [Functor.Monoidal.μIso_inv, Category.assoc, Functor.OplaxMonoidal.δ_snd, ← Functor.map_comp,
      lift_snd, lift_snd]
    rfl

private def liftedCone {K : SSet.{u}} (Q : UL.obj (C ⊗ T) ⟶ spaces.{u})
    (c : simplicialLeftCone K ⟶ T) :
    simplicialLeftCone (UL.obj K) ⟶ (ihom (UL.obj C)).obj spaces.{u} :=
  (liftLeftConeIso.{u, u + 1} K).inv ≫ UL.map c ≫ liftedFamily Q

private theorem liftedCone_base {K : SSet.{u}} (Q : UL.obj (C ⊗ T) ⟶ spaces.{u})
    (c : simplicialLeftCone K ⟶ T) (l : K _⦋0⦌) :
    (functionSpaceVertexEquiv _ spaces.{u}).symm ((liftedCone Q c).app (op ⦋0⦌)
      (leftConeBaseVertex (K := UL.obj K) (liftVertex l))) =
        UL.map (lift (𝟙 C) (SSet.const
          ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) l))) ≫ Q := by
  refine Eq.trans (congrArg _ ?_) (liftedFamily_vertex Q _)
  have h : simplicialLeftConeDiagram.app (UL.obj K) ≫ liftedCone Q c =
      UL.map (simplicialLeftConeDiagram.app K ≫ c) ≫ liftedFamily Q := by
    rw [liftedCone, ← liftLeftConeIso_inclusion.{u, u + 1} K, Category.assoc,
      Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc]
  have hl := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (liftVertex (X := K) l)
  exact hl

private theorem liftedCone_point {K : SSet.{u}} (Q : UL.obj (C ⊗ T) ⟶ spaces.{u})
    (c : simplicialLeftCone K ⟶ T) {t : T _⦋0⦌}
    (ht : simplicialLeftConePoint.app K ≫ c = SSet.const t) :
    (functionSpaceVertexEquiv _ spaces.{u}).symm ((liftedCone Q c).app (op ⦋0⦌)
      (simplicialLeftConeVertex (UL.obj K))) = UL.map (lift (𝟙 C) (SSet.const t)) ≫ Q := by
  refine Eq.trans (congrArg _ ?_) (liftedFamily_vertex Q _)
  have h : simplicialLeftConePoint.app (UL.obj K) ≫ liftedCone Q c =
      SSet.const (liftVertex t) ≫ liftedFamily Q := by
    have h : UL.map (simplicialLeftConePoint.app K) ≫ (liftLeftConeIso.{u, u + 1} K).hom =
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialLeftConePoint.app (UL.obj K) :=
      uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ K
    have h' : simplicialLeftConePoint.app (UL.obj K) ≫ (liftLeftConeIso.{u, u + 1} K).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ UL.map (simplicialLeftConePoint.app K) := by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    have ht' : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        UL.map (simplicialLeftConePoint.app K) ≫ UL.map c = SSet.const (liftVertex t) := by
      rw [← Functor.map_comp, ht]
      rfl
    rw [liftedCone, ← Category.assoc, h', Category.assoc, ← ht', Category.assoc, Category.assoc]
  rw [simplicialLeftConeVertex_eq]
  have hl := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have hv : (SSet.const (liftVertex t) : (Δ[0] : SSet.{u + 1}) ⟶ _).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = liftVertex t := by
    change (UL.obj T).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (liftVertex t) = liftVertex t
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
      SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _), op_id]
    exact ConcreteCategory.congr_hom ((UL.obj T).map_id (op ⦋0⦌)) _
  exact hl.trans (congrArg ((liftedFamily Q).app (op ⦋0⦌)) hv)

/-! ### Limits of injectively fibrant diagrams -/

private theorem hasCardinalLT_uliftFunctor {K : SSet.{u}} {κ : Cardinal.{v}}
    (hK : HasCardinalLT K.N κ) : HasCardinalLT (UL.obj K).N κ :=
  (hasCardinalLT_iff_of_equiv (uliftNonDegenerateEquiv.{u, u + 1} K) κ).2 hK

variable {J D : Type u} [SmallCategory J] [SmallCategory D]

/-- The coherent cone classified by the relative nerve of a diagram extended
to an initial index. Its legs come from the same relative nerve as its vertices. -/
def relativeNerveClassifiedCone {ι : J ⥤ D} {d₀ : D} (hd₀ : IsInitial d₀)
    (Φ : D ⥤ Over C) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve J)) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C)).obj spaces.{u} :=
  let t : Cone ι := ⟨d₀, { app _j := hd₀.to _, naturality _ _ _ := hd₀.hom_ext _ _ }⟩
  liftedCone (smallLeftFibrationDiagram (relativeNerveOverProjection Φ)) (nerveLeftCone t)


/-- Evaluating the classified cone at an original diagram vertex restricts the
single relative-nerve classifier to that vertex. -/
theorem relativeNerveClassifiedCone_base {ι : J ⥤ D} {d₀ : D} (hd₀ : IsInitial d₀)
    (Φ : D ⥤ Over C) (j : J) :
    let U := SSet.uliftFunctor.{u + 1, u}
    let q := relativeNerveClassifiedCone (ι := ι) hd₀ Φ
    (functionSpaceVertexEquiv _ spaces.{u}).symm
        ((simplicialLeftConeDiagram.app _ ≫ q).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j))) =
      U.map (lift (𝟙 C) (SSet.const (nerveEquiv.symm (ι.obj j)))) ≫
        smallLeftFibrationDiagram (relativeNerveOverProjection Φ) := by
  let t : Cone ι := ⟨d₀, { app j := hd₀.to _, naturality _ _ _ := hd₀.hom_ext _ _ }⟩
  let Q := smallLeftFibrationDiagram (relativeNerveOverProjection Φ)
  have hr := liftedCone_base Q (nerveLeftCone t) (nerveEquiv.symm j)
  rw [simplicialLeftConeDiagram_nerveLeftCone] at hr
  have he : (nerveMap ι).app (op ⦋0⦌) (nerveEquiv.symm j) = nerveEquiv.symm (ι.obj j) := by
    apply nerveEquiv.injective
    rfl
  rw [he] at hr
  exact hr

/-- Evaluating the classified cone at its apex restricts the same classifier
to the initial vertex of the right Kan extension. -/
theorem relativeNerveClassifiedCone_apex {ι : J ⥤ D} {d₀ : D} (hd₀ : IsInitial d₀)
    (Φ : D ⥤ Over C) :
    let U := SSet.uliftFunctor.{u + 1, u}
    let q := relativeNerveClassifiedCone (ι := ι) hd₀ Φ
    (functionSpaceVertexEquiv _ spaces.{u}).symm
        (q.app (op ⦋0⦌) (simplicialLeftConeVertex _)) =
      U.map (lift (𝟙 C) (SSet.const (nerveEquiv.symm d₀))) ≫
        smallLeftFibrationDiagram (relativeNerveOverProjection Φ) := by
  let t : Cone ι := ⟨d₀, { app j := hd₀.to _, naturality _ _ _ := hd₀.hom_ext _ _ }⟩
  exact liftedCone_point _ (nerveLeftCone t) (simplicialLeftConePoint_nerveLeftCone t)

/-- The rank-free limit comparison for the original relative nerve. Its restriction
to an index vertex classifies the literal value at that vertex. -/
theorem isLimitDiagram_relativeNerveClassifiedCone
    {ι : J ⥤ D} [ι.Full] [ι.Faithful] [Mono (nerveMap ι)] {d₀ : D} (hd₀ : IsInitial d₀)
    {Φ : D ⥤ Over C} {F : J ⥤ Over C} (α : ι ⋙ Φ ⟶ F) [Φ.IsRightKanExtension α]
    (hF : IsCovariantInjectivelyFibrant F) :
    IsLimitDiagram (relativeNerveClassifiedCone (ι := ι) hd₀ Φ) := by
  let p := relativeNerveOverProjection Φ
  have hp : leftFibrations p := leftFibrations_relativeNerveOverProjection α hF
  let Q := smallLeftFibrationDiagram p
  have hQ := smallLeftFibration_classification p hp
  let t : Cone ι := ⟨d₀, { app j := hd₀.to _, naturality _ _ _ := hd₀.hom_ext _ _ }⟩
  let c := nerveLeftCone t
  change IsLimitDiagram (liftedCone Q c)
  have hcb : simplicialLeftConeDiagram.app _ ≫ c = nerveMap ι :=
    simplicialLeftConeDiagram_nerveLeftCone t
  have hcp : simplicialLeftConePoint.app _ ≫ c = SSet.const (nerveEquiv.symm d₀) :=
    simplicialLeftConePoint_nerveLeftCone t
  have ha : leftAnodyneExtensions (simplicialLeftConePoint.app _ ≫ c) := by
    rw [hcp]
    exact ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨hd₀⟩).leftAnodyneExtensions_point
  apply isLimitDiagram_functor_of_pointwise
  intro x
  obtain ⟨x, rfl⟩ : ∃ x' : C _⦋0⦌, liftVertex x' = x := ⟨x.down, rfl⟩
  have h : liftedCone Q c ≫ evalAtVertex (liftVertex x) spaces.{u} =
      (liftLeftConeIso.{u, u + 1} (nerve J)).inv ≫
        UL.map (c ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const x) (𝟙 (nerve D))) ≫ Q := by
    rw [liftedCone, Category.assoc, Category.assoc, liftedFamily_evalAtVertex, Functor.map_comp,
      Category.assoc]
  refine (iff_of_eq (congrArg IsLimitDiagram h)).2 ?_
  refine (isLimitDiagram_classifiedCone_iff hp Q hQ c ha _).2 ?_
  rw [hcb]
  exact (geometric_sectionRestriction_iff hp _ _).1
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_sectionSpaceRestriction_relativeNerveOver α hF (SSet.const x)))

/-- The full classifying family restricts at each index to the actual diagram value. -/
theorem relativeNerveClassifiedCone_classifies_value
    {ι : J ⥤ D} {Φ : D ⥤ Over C} {F : J ⥤ Over C} (α : ι ⋙ Φ ⟶ F)
    [Φ.IsRightKanExtension α] (hF : IsCovariantInjectivelyFibrant F) (d : D) :
    let U := SSet.uliftFunctor.{u + 1, u}
    let Q := smallLeftFibrationDiagram (relativeNerveOverProjection Φ)
    LeftFibrationCovariantZigzag (Over.mk (U.map (Φ.obj d).hom))
      (Over.mk (pullback.snd pointedSpacesProjection
        (U.map (lift (𝟙 C) (SSet.const (nerveEquiv.symm d))) ≫ Q))) := by
  let p := relativeNerveOverProjection Φ
  have hp : leftFibrations p := leftFibrations_relativeNerveOverProjection α hF
  exact classified_of_isPullback (isPullback_relativeNerveOverProjection Φ d) hp _
    (smallLeftFibration_classification p hp)

/-- A right Kan extension of an injectively fibrant diagram of compact left fibrations to a
category with an initial object has compact value there. -/
private theorem isKappaCompactLeftFibration_rightKan_initial [UnivLE.{w, u}] {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hJ : HasCardinalLT (nerve J).N κ)
    {ι : J ⥤ D} [ι.Full] [ι.Faithful] [Mono (nerveMap ι)] {Φ : D ⥤ Over C} {F : J ⥤ Over C}
    (α : ι ⋙ Φ ⟶ F) [Φ.IsRightKanExtension α] (hF : IsCovariantInjectivelyFibrant F)
    {d₀ : D} (hd₀ : IsInitial d₀)
    (hΦ : ∀ j, IsKappaCompactLeftFibration.{u, v, w} κ (Φ.obj (ι.obj j))) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Φ.obj d₀) := by
  let p := relativeNerveOverProjection Φ
  have hp : leftFibrations p := leftFibrations_relativeNerveOverProjection α hF
  let Q := smallLeftFibrationDiagram p
  have hQ := smallLeftFibration_classification p hp
  have hfib (d : D) := isPullback_relativeNerveOverProjection Φ d
  have hl (d : D) : leftFibrations (Φ.obj d).hom := leftFibrations.of_isPullback (hfib d) hp
  have hclass (d : D) : IsKappaCompactLeftFibration.{u, v, w} κ (Φ.obj d) ↔
      IsSmallKappaContinuous.{u + 1, v, w}
        (UL.map (lift (𝟙 C) (SSet.const (nerveEquiv.symm d))) ≫ Q) κ :=
    isKappaCompactLeftFibration_iff_of_classification (hl d) _
      (classified_of_isPullback (hfib d) hp Q hQ)
  let t : Cone ι := ⟨d₀, { app j := hd₀.to _, naturality _ _ _ := hd₀.hom_ext _ _ }⟩
  let c := nerveLeftCone t
  have hcb : simplicialLeftConeDiagram.app _ ≫ c = nerveMap ι :=
    simplicialLeftConeDiagram_nerveLeftCone t
  have hcp : simplicialLeftConePoint.app _ ≫ c = SSet.const (nerveEquiv.symm d₀) :=
    simplicialLeftConePoint_nerveLeftCone t
  have hlim : IsLimitDiagram (liftedCone Q c) :=
    isLimitDiagram_relativeNerveClassifiedCone hd₀ α hF
  let : FunctorToTypes.Small.{u} (UL.obj (nerve J)) := IndAmbient.small_lift.{u, u + 1} _
  have h := IsSmallKappaContinuous.of_isLimitDiagram.{u, v, w}
    (hasSmallKappaFilteredColimits_ulift_iff.2 hC) (hasCardinalLT_uliftFunctor hJ)
    (liftedCone Q c) hlim (fun l ↦ by
      obtain ⟨l, rfl⟩ : ∃ l' : (nerve J) _⦋0⦌, liftVertex l' = l := ⟨l.down, rfl⟩
      obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective l
      have hb := liftedCone_base Q c (nerveEquiv.symm j)
      have hv : (nerveMap ι).app (op ⦋0⦌) (nerveEquiv.symm j) = nerveEquiv.symm (ι.obj j) :=
        nerveEquiv.injective rfl
      rw [hcb, hv] at hb
      exact (iff_of_eq (congrArg (IsSmallKappaContinuous.{u + 1, v, w} · κ) hb)).2
        ((hclass (ι.obj j)).1 (hΦ j)))
  exact (hclass d₀).2 ((iff_of_eq (congrArg (IsSmallKappaContinuous.{u + 1, v, w} · κ)
    (liftedCone_point Q c hcp))).1 h)

private theorem heq_of_map_heq (ι : J ⥤ D) [ι.Faithful] (hι : Function.Injective ι.obj)
    {a b a' b' : J} (f : a ⟶ b) (g : a' ⟶ b') (ha : ι.obj a = ι.obj a') (hb : ι.obj b = ι.obj b')
    (h : HEq (ι.map f) (ι.map g)) : HEq f g := by
  obtain rfl := hι ha
  obtain rfl := hι hb
  exact heq_of_eq (ι.map_injective (eq_of_heq h))

private theorem mono_nerveMap (ι : J ⥤ D) [ι.Faithful] (hι : Function.Injective ι.obj) :
    Mono (nerveMap ι) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((nerveMap ι).app n) := by
    rw [mono_iff_injective]
    intro σ τ h
    change σ ⋙ ι = τ ⋙ ι at h
    have ho (i) : ι.obj (σ.obj i) = ι.obj (τ.obj i) := Functor.congr_obj h i
    exact Functor.hext (fun i ↦ hι (ho i)) fun i j f ↦
      heq_of_map_heq ι hι _ _ (ho i) (ho j) (Functor.hcongr_hom h f)
  exact NatTrans.mono_of_mono_app _

/-- The value at the initial object of the right Kan extension of `F` to `WithInitial J` is the
limit of `F`. -/
private def rightKanInitialIso (F : J ⥤ Over C) :
    ((WithInitial.incl : J ⥤ WithInitial J).ran.obj F).obj .star ≅ limit F := by
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let Φ := ι.ran.obj F
  let α := ι.ranCounit.app F
  let i (j : J) : (WithInitial.star : WithInitial J) ⟶ ι.obj j := WithInitial.starInitial.to _
  have hi {j k : J} (f : j ⟶ k) : i j ≫ ι.map f = i k := WithInitial.starInitial.hom_ext _ _
  let t : Cone F := ⟨Φ.obj .star, {
    app j := Φ.map (i j) ≫ α.app j
    naturality j k f := by
      have h : Φ.map (ι.map f) ≫ α.app k = α.app j ≫ F.map f := α.naturality f
      change 𝟙 _ ≫ Φ.map (i k) ≫ α.app k = (Φ.map (i j) ≫ α.app j) ≫ F.map f
      rw [Category.id_comp, Category.assoc, ← h, ← hi f, Φ.map_comp, Category.assoc] }⟩
  let h := ι.isPointwiseRightKanExtensionRanCounit F .star
  -- Every arrow out of the initial object is the canonical one.
  let r (s : Cone F) : Cone (StructuredArrow.proj WithInitial.star ι ⋙ F) :=
    ⟨s.pt, { app f := s.π.app f.right
             naturality f g a := s.π.naturality a.right }⟩
  have ht : IsLimit t :=
    { lift s := h.lift (r s)
      fac s j := h.fac (r s) (StructuredArrow.mk (i j))
      uniq s m hm := h.uniq (r s) m fun f ↦ by
        have hf : f.hom = i f.right := WithInitial.starInitial.hom_ext _ _
        change m ≫ Φ.map f.hom ≫ α.app f.right = s.π.app f.right
        rw [hf]
        exact hm f.right }
  exact ht.conePointUniqueUpToIso (limit.isLimit F)

/-- The values of an injectively fibrant diagram are left fibrations. -/
theorem leftFibrations_of_isCovariantInjectivelyFibrant {F : J ⥤ Over C}
    (hF : IsCovariantInjectivelyFibrant F) (j : J) : leftFibrations (F.obj j).hom := by
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let α := ι.ranCounit.app F
  have h := leftFibrations.of_isPullback
    (isPullback_relativeNerveOverProjection (ι.ran.obj F) (ι.obj j))
    (leftFibrations_relativeNerveOverProjection α hF)
  let e := (asIso (α.app j)).symm
  have he : e.hom.left ≫ ((ι.ran.obj F).obj (ι.obj j)).hom = (F.obj j).hom := Over.w e.hom
  rw [← he]
  exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso _) h

/-- The limit of an injectively fibrant `κ`-small diagram of `κ`-compact left fibrations is a
`κ`-compact left fibration. A diagram of left fibrations need not have a strict cone which is a
homotopy limit; the limit of an injectively fibrant replacement is then the homotopy limit. -/
theorem isKappaCompactLeftFibration_limit [UnivLE.{w, u}] {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hJ : HasCardinalLT (nerve J).N κ)
    {F : J ⥤ Over C} (hF : IsCovariantInjectivelyFibrant F)
    (hF' : ∀ j, IsKappaCompactLeftFibration.{u, v, w} κ (F.obj j)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (limit F) := by
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let : Mono (nerveMap ι) := mono_nerveMap ι fun a b h ↦ by
    injection h
  let α := ι.ranCounit.app F
  have transport {P Q : Over C} (e : P ≅ Q) (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) :
      IsKappaCompactLeftFibration.{u, v, w} κ Q := by
    have hQ : leftFibrations Q.hom := by
      rw [← Over.w e.inv]
      exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso _) hP.2.1
    exact ((LeftFibrationCovariantZigzag.of_iso e hQ).isKappaCompactLeftFibration_iff
      hP.2.1 hQ).1 hP
  refine transport (rightKanInitialIso F) ?_
  exact isKappaCompactLeftFibration_rightKan_initial hC hJ α hF WithInitial.starInitial fun j ↦
    transport (asIso (α.app j)).symm (hF' j)

/-! ### HTT Lemma 5.3.4.8 (3) -/

section HomotopyLimit

/-- For an uncountable `κ`, the nerve of a category is `κ`-small as soon as the category has fewer
than `κ` arrows. For `κ = ℵ₀` this fails: the nerve of a nontrivial finite group has
nondegenerate simplices in all dimensions. -/
theorem hasCardinalLT_nerve_nonDegenerate_of_arrow {A : Type u} [Category.{v} A]
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 < κ) (hA : HasCardinalLT (Arrow A) κ) :
    HasCardinalLT (nerve A).N κ :=
  (hasCardinalLT_simplices_nerve_of_arrow hκ hA).of_injective SSet.N.toS
    fun x y h ↦ (SSet.N.ext_iff x y).2 h

/-- A cone over a diagram in `Over C` exhibits a homotopy limit for the covariant model structure:
the diagram has a pointwise covariant equivalence to an injectively fibrant one, and the comparison
of the cone with the ordinary limit of the latter is a covariant equivalence. See
`isCovariantHomotopyLimit_iff_isHomotopyLimit` for the comparison with the homotopy limits of
HTT §A.2.8. -/
@[expose] def IsCovariantHomotopyLimit {F : J ⥤ Over C} (c : Cone F) : Prop :=
  ∃ (G : J ⥤ Over C) (η : F ⟶ G), IsCovariantInjectivelyFibrant G ∧
    (∀ j, covariantHEquivalences C (η.app j)) ∧
      covariantHEquivalences C (limit.lift G ((Cone.postcompose η).obj c))

/-- Injective fibrancy, tested on the classes of the covariant model structure. -/
theorem isCovariantInjectivelyFibrant_iff [HomotopicalAlgebra.ModelCategory (Over C)]
    (hCof : HomotopicalAlgebra.cofibrations (Over C) = covariantCofibrations C)
    (hW : HomotopicalAlgebra.weakEquivalences (Over C) = covariantHEquivalences C)
    (F : J ⥤ Over C) : IsCovariantInjectivelyFibrant F ↔ IsInjectivelyFibrant F := by
  have hc {X Y : J ⥤ Over C} (i : X ⟶ Y) :
      injectiveCofibrations J (Over C) i ↔ ∀ j, Mono (i.app j).left := by
    change (∀ j, HomotopicalAlgebra.cofibrations (Over C) (i.app j)) ↔ _
    rw [hCof]
    exact forall_congr' fun j ↦ covariantCofibrations_iff _
  have hw {X Y : J ⥤ Over C} (i : X ⟶ Y) :
      diagramWeakEquivalences J (Over C) i ↔ ∀ j, covariantHEquivalences C (i.app j) := by
    change (∀ j, HomotopicalAlgebra.weakEquivalences (Over C) (i.app j)) ↔ _
    rw [hW]
  let hT := Functor.isTerminalConst J (terminalIsTerminal (C := Over C))
  constructor
  · rintro h X Y i ⟨hi, hi'⟩
    refine ⟨fun {a b} _ ↦ ?_⟩
    obtain ⟨l, hl⟩ := h i ((hc i).1 hi) ((hw i).1 hi') a
    exact ⟨⟨l, hl, hT.hom_ext _ _⟩⟩
  · intro h X Y i hi hi' a
    have : HasLiftingProperty i (hT.from F) := h i ⟨(hc i).2 hi, (hw i).2 hi'⟩
    have sq : CommSq a i (hT.from F) (hT.from Y) := ⟨hT.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩

/-- Homotopy limits for the covariant classes are the homotopy limits of HTT §A.2.8 for the
covariant model structure. -/
theorem isCovariantHomotopyLimit_iff_isHomotopyLimit [HomotopicalAlgebra.ModelCategory (Over C)]
    (hCof : HomotopicalAlgebra.cofibrations (Over C) = covariantCofibrations C)
    (hW : HomotopicalAlgebra.weakEquivalences (Over C) = covariantHEquivalences C)
    {F : J ⥤ Over C} (c : Cone F) : IsCovariantHomotopyLimit c ↔ IsHomotopyLimit c := by
  have hw {X Y : Over C} (f : X ⟶ Y) :
      covariantHEquivalences C f ↔ HomotopicalAlgebra.WeakEquivalence f := by
    rw [← hW]
    exact (HomotopicalAlgebra.weakEquivalence_iff f).symm
  constructor
  · rintro ⟨G, η, hG, hη, hc⟩
    exact ⟨⟨G, η, fun j ↦ hW ▸ hη j, (isCovariantInjectivelyFibrant_iff hCof hW G).1 hG⟩,
      (hw _).1 hc⟩
  · rintro ⟨R, hR⟩
    exact ⟨R.diagram, R.hom, (isCovariantInjectivelyFibrant_iff hCof hW _).2 R.fibrant,
      fun j ↦ hW ▸ R.weakEquivalence j, (hw _).2 hR⟩



private theorem uliftZigzag_of_covariantComparison {A B : Over C} (m : A ⟶ B)
    (hA : leftFibrations A.hom) (hB : leftFibrations B.hom)
    (hm : covariantHEquivalences C m) :
    LeftFibrationCovariantZigzag ((Over.post UL).obj A) ((Over.post UL).obj B) := by
  have hcat := categoricalEquivalence_of_leftFibration_vertexFibers m.left B.hom m.w
    ((isLeftFibration_iff_leftFibrations _).2 hA) ((isLeftFibration_iff_leftFibrations _).2 hB)
    (fun x ↦ by
      let v : Δ[0] ⟶ C := SSet.const x
      have hw := (covariantHEquivalences_iff_geometric_vertexFibres m hA hB).1 hm v
      let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
      let : (pullback A.hom v).KanComplex := kanComplex_pullback_of_leftFibrations _ hA v
      let : (pullback B.hom v).KanComplex := kanComplex_pullback_of_leftFibrations _ hB v
      have hw' : simplicialGeometricWeakEquivalences (baseChangeMap m.w v) := hw
      exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
          ((geometric_iff_homotopyInverse _).1 hw')))
  exact Relation.EqvGen.rel _ _ ⟨leftFibrations_uliftFunctor_map hA,
    leftFibrations_uliftFunctor_map hB, (Over.post UL).map m,
    covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence _
      (categoricalEquivalences_uliftFunctor_map hcat.categoricalEquivalences)⟩

/-- A supplied covariant homotopy limit cone gives a coherent limiting cone of
classifying presheaves. The original diagram is compared to the classified
diagram through one natural transformation, and the apex comparison comes
from the supplied cone. -/
theorem exists_classifyingCone_of_isCovariantHomotopyLimit
    {F : J ⥤ Over C} {c : Cone F} (hc : IsCovariantHomotopyLimit c)
    (hV : ∀ j, leftFibrations (F.obj j).hom) (hA : leftFibrations c.pt.hom) :
    let U := SSet.uliftFunctor.{u + 1, u}
    ∃ (G : J ⥤ Over C) (η : F ⟶ G),
      (∀ j, covariantHEquivalences C (η.app j)) ∧
      covariantHEquivalences C (limit.lift G ((Cone.postcompose η).obj c)) ∧
      let ι : J ⥤ WithInitial J := WithInitial.incl
      let Φ := ι.ran.obj G
      let q := relativeNerveClassifiedCone (ι := ι) WithInitial.starInitial Φ
      let Q := smallLeftFibrationDiagram (relativeNerveOverProjection Φ)
      IsLimitDiagram q ∧
      (∀ j, LeftFibrationCovariantZigzag (Over.mk (U.map (F.obj j).hom))
        (Over.mk (pullback.snd pointedSpacesProjection
          (U.map (lift (𝟙 C) (SSet.const (nerveEquiv.symm (ι.obj j)))) ≫ Q)))) ∧
      LeftFibrationCovariantZigzag (Over.mk (U.map c.pt.hom))
        (Over.mk (pullback.snd pointedSpacesProjection
          (U.map (lift (𝟙 C) (SSet.const (nerveEquiv.symm (WithInitial.star : WithInitial J)))) ≫ Q))) := by
  obtain ⟨G, η, hG, hη, hlim⟩ := hc
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let : Mono (nerveMap ι) := mono_nerveMap ι (by intro a b h; injection h)
  let Φ := ι.ran.obj G
  let α := ι.ranCounit.app G
  have hΦ (d : WithInitial J) : leftFibrations (Φ.obj d).hom := leftFibrations.of_isPullback
    (isPullback_relativeNerveOverProjection Φ d) (leftFibrations_relativeNerveOverProjection α hG)
  let e := rightKanInitialIso G
  have hmap : covariantHEquivalences C (limit.lift G ((Cone.postcompose η).obj c) ≫ e.inv) :=
    covariantHEquivalences_comp hlim (covariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _))
  refine ⟨G, η, hη, hlim, isLimitDiagram_relativeNerveClassifiedCone WithInitial.starInitial α hG,
    fun j ↦ ?_, ?_⟩
  · have he : covariantHEquivalences C (η.app j ≫ inv (α.app j)) :=
      covariantHEquivalences_comp (hη j) (covariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _))
    exact Relation.EqvGen.trans _ _ _
      (uliftZigzag_of_covariantComparison _ (hV j) (hΦ (ι.obj j)) he)
      (relativeNerveClassifiedCone_classifies_value α hG (ι.obj j))
  · exact Relation.EqvGen.trans _ _ _
      (uliftZigzag_of_covariantComparison _ hA (hΦ WithInitial.star) hmap)
      (relativeNerveClassifiedCone_classifies_value α hG WithInitial.star)

/-- **HTT Lemma 5.3.4.8 (3).** A `κ`-small homotopy limit of `κ`-compact left fibrations over `C`
is `κ`-compact. The indexing category `J` is `κ`-small when its nerve has fewer than `κ`
nondegenerate simplices. This includes finite products and homotopy pullbacks for every `κ`, and
homotopy limits of towers for uncountable `κ`. The index category lies in the universe of `C`; a
category in `Type`, such as the shape of cospans, is lifted to it by `AsSmall`. -/
theorem IsKappaCompactLeftFibration.of_isCovariantHomotopyLimit [UnivLE.{w, u}]
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    (hJ : HasCardinalLT (nerve J).N κ) {F : J ⥤ Over C}
    (hF : ∀ j, IsKappaCompactLeftFibration.{u, v, w} κ (F.obj j)) {c : Cone F}
    (hc : IsCovariantHomotopyLimit c) (hpt : leftFibrations c.pt.hom) :
    IsKappaCompactLeftFibration.{u, v, w} κ c.pt := by
  obtain ⟨G, η, hG, hη, hlim⟩ := hc
  have hl := leftFibrations_of_isCovariantInjectivelyFibrant hG
  have h := isKappaCompactLeftFibration_limit hC hJ hG fun j ↦
    ((LeftFibrationCovariantZigzag.isKappaCompactLeftFibration_iff
      (Relation.EqvGen.rel _ _ ⟨(hF j).2.1, hl j, η.app j, hη j⟩) (hF j).2.1 (hl j)).1 (hF j))
  exact (LeftFibrationCovariantZigzag.isKappaCompactLeftFibration_iff
    (Relation.EqvGen.rel _ _ ⟨hpt, h.2.1, _, hlim⟩) hpt h.2.1).2 h

/-- A family of left fibrations is injectively fibrant as a discrete diagram. -/
private theorem isCovariantInjectivelyFibrant_discrete {I : Type u} {P : I → Over C}
    (hP : ∀ i, leftFibrations (P i).hom) :
    IsCovariantInjectivelyFibrant (Discrete.functor P) := by
  intro X Y i hi hw a
  have h (j : Discrete I) : ∃ b : Y.obj j ⟶ (Discrete.functor P).obj j, i.app j ≫ b = a.app j := by
    have hf := (covariantHFibrations_iff _).1
      (covariantHFibrations_to_terminal (hP j.as) Over.mkIdTerminal (Over.mkIdTerminal.from _))
    have := hf (i.app j) ((covariantCofibrations_iff _).2 (hi j)) (hw j)
    have sq : CommSq (a.app j) (i.app j) (Over.mkIdTerminal.from (P j.as))
      (Over.mkIdTerminal.from (Y.obj j)) := ⟨Over.mkIdTerminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  choose b hb using h
  exact ⟨Discrete.natTrans b, by ext j : 2; exact hb j⟩

/-- **HTT Lemma 5.3.4.8 (3)**, for products. The product over `C` of a `κ`-small family of
`κ`-compact left fibrations is a `κ`-compact left fibration. -/
theorem IsKappaCompactLeftFibration.piObj [UnivLE.{w, u}] {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) {I : Type u} (hI : HasCardinalLT I κ)
    {P : I → Over C} (hP : ∀ i, IsKappaCompactLeftFibration.{u, v, w} κ (P i)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (∏ᶜ P) :=
  isKappaCompactLeftFibration_limit hC (hasCardinalLT_discreteNerve_nonDegenerate hI)
    (isCovariantInjectivelyFibrant_discrete fun i ↦ (hP i).2.1) fun j ↦ hP j.as

end HomotopyLimit

end

end HigherToposTheory
