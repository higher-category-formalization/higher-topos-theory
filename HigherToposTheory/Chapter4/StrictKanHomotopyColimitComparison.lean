module

public import HigherToposTheory.Chapter4.StrictKanHomotopyColimits
public import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import HigherToposTheory.Chapter1.HomotopyLeftKanExtension
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanLimit
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
# Mapping-space tests for homotopy colimits of simplicial sets

HTT Remark A.3.3.13 tests a homotopy colimit on mapping spaces, and
HTT §A.2.8 tests it with a projectively cofibrant replacement. For the
Kan–Quillen model structure the two tests agree: a cocone of simplicial sets is a
homotopy colimit exactly when, for every Kan complex `W`, the cone of mapping
complexes into `W` is a homotopy limit
(`isHomotopyColimit_iff_forall_contravariantHom`). This is the colimit form of the
implication (3) ⇒ (1) of HTT Proposition A.3.3.12 for simplicial sets, together with
its converse.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

/-! ### The two self-enrichments of simplicial sets -/

private abbrev cartesianEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

private theorem cartesianEnrichment_eComp (X Y Z : SSet.{u}) :
    @eComp SSet.{u} _ _ SSet.{u} cartesianEnrichment.toEnrichedCategory X Y Z =
      eComp SSet.{u} X Y Z := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  apply Functor.HomObj.ext
  funext m y
  apply ConcreteCategory.hom_ext
  intro z
  have hy : (ConcreteCategory.hom ((coyoneda.rightOp.map y).unop.app m))
      (𝟙 (Opposite.unop (Opposite.op m))) = y := by
    simp
  change (b.app m _).hom ((a.app m _).hom z) = (b.app m y).hom ((a.app m y).hom z)
  rw [hy]

private theorem cartesianEnrichment_eHomEquiv {X Y : SSet.{u}} (f : X ⟶ Y) :
    @eHomEquiv SSet.{u} _ _ SSet.{u} _ cartesianEnrichment X Y f = eHomEquiv SSet.{u} f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply Functor.HomObj.ext
  funext m y
  apply ConcreteCategory.hom_ext
  intro z
  rfl

/-- Precomposition into `W` is the same functor for the Cartesian self-enrichment
and for Mathlib's simplicial-object self-enrichment. -/
private theorem cartesianEnrichment_contravariantHom (W : SSet.{u}) :
    (@eHomFunctor SSet.{u} _ _ SSet.{u} _ cartesianEnrichment).flip.obj W =
      (eHomFunctor SSet.{u} SSet.{u}).flip.obj W := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change @eHomWhiskerRight SSet.{u} _ _ SSet.{u} _ cartesianEnrichment _ _ f.unop W =
    eHomWhiskerRight SSet.{u} f.unop W
  simp only [eHomWhiskerRight]
  rw [cartesianEnrichment_eComp, cartesianEnrichment_eHomEquiv]
  rfl

/-- Precomposition into `W`, for the default self-enrichment, is restriction of
the internal Hom. -/
theorem contravariantHom_map_eq_pre (W : SSet.{u}) {X Y : SSet.{u}ᵒᵖ} (f : X ⟶ Y) :
    ((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).map f = (pre f.unop).app W := by
  refine (Functor.congr_hom (cartesianEnrichment_contravariantHom W).symm f).trans ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact enrichedOrdinaryCategorySelf_eHomWhiskerRight SSet.{u} f.unop W

/-! ### Comparison of the two tests -/

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

private theorem kanBoundary_rlp' :
    SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]

private theorem kanLocallyPresentable' : IsLocallyPresentable.{u} SSet.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

/-- Every diagram of simplicial sets on a small category has an injectively fibrant
replacement for the Kan–Quillen model structure. -/
theorem exists_injectiveFibrantReplacement_sSet {K : Type u} [SmallCategory K]
    (G : K ⥤ SSet.{u}) : Nonempty (InjectiveFibrantReplacement G) := by
  let := kanLocallyPresentable'.{u}
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  exact exists_injectiveFibrantReplacement kanBoundary_rlp'
    SSet.modelCategoryQuillen.fibrations_eq.symm G

private theorem exists_projectiveCofibrantReplacement_sSet (G : I ⥤ SSet.{u}) :
    Nonempty (ProjectiveCofibrantReplacement G) := by
  let := kanLocallyPresentable'.{u}
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  exact exists_projectiveCofibrantReplacement kanBoundary_rlp'
    SSet.modelCategoryQuillen.fibrations_eq.symm G

private theorem isHomotopyLimit_iff_sSet {K : Type u} [SmallCategory K] {G : K ⥤ SSet.{u}}
    (s : Cone G) (R : InjectiveFibrantReplacement G) :
    IsHomotopyLimit s ↔ WeakEquivalence (R.comparison s) := by
  let := kanLocallyPresentable'.{u}
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  exact isHomotopyLimit_iff_of_injectiveReplacement kanBoundary_rlp'
    SSet.modelCategoryQuillen.fibrations_eq.symm s R

private theorem isHomotopyColimit_iff_sSet (c : Cocone F) (R : ProjectiveCofibrantReplacement F) :
    IsHomotopyColimit c ↔ WeakEquivalence (R.comparison c) := by
  let := kanLocallyPresentable'.{u}
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  exact isHomotopyColimit_iff_of_projectiveReplacement kanBoundary_rlp'
    SSet.modelCategoryQuillen.fibrations_eq.symm c R

/-- Restriction of mapping complexes into a Kan complex along a weak equivalence
is a weak equivalence. -/
theorem weakEquivalence_contravariantHom_map {X Y : SSet.{u}} (f : X ⟶ Y) [WeakEquivalence f]
    (W : SSet.{u}) [W.KanComplex] :
    WeakEquivalence (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).map f.op) := by
  rw [contravariantHom_map_eq_pre]
  have : ((ihom X).obj W).KanComplex := inferInstance
  have : ((ihom Y).obj W).KanComplex := inferInstance
  exact (RelativeNerve.weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan
    ((pre f).app W)).2 (hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence
      ((weakEquivalence_iff f).1 ‹_›) W)

/-- Precomposing a cocone with an objectwise weak equivalence of diagrams does not
change whether its mapping-complex cone into a Kan complex is a homotopy limit. -/
theorem isHomotopyLimit_contravariantHom_precompose_iff {P : I ⥤ SSet.{u}} (α : P ⟶ F)
    (hα : ∀ i, WeakEquivalence (α.app i)) (c : Cocone F) (W : SSet.{u}) [W.KanComplex] :
    IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone
        ((Cocone.precompose α).obj c).op) ↔
      IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone c.op) := by
  let Φ := (eHomFunctor SSet.{u} SSet.{u}).flip.obj W
  obtain ⟨R'⟩ := exists_injectiveFibrantReplacement_sSet (P.op ⋙ Φ)
  let R : InjectiveFibrantReplacement (F.op ⋙ Φ) :=
    { diagram := R'.diagram
      hom := Functor.whiskerRight (NatTrans.op α) Φ ≫ R'.hom
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun i ↦ by
        have := hα i.unop
        have := (diagramWeakEquivalences_iff R'.hom).1 R'.weakEquivalence i
        have := weakEquivalence_contravariantHom_map (α.app i.unop) W
        change WeakEquivalence (Φ.map (α.app i.unop).op ≫ R'.hom.app i)
        infer_instance
      fibrant := R'.fibrant }
  have h : R.comparison (Φ.mapCone c.op) =
      R'.comparison (Φ.mapCone ((Cocone.precompose α).obj c).op) := by
    apply limit.hom_ext
    intro i
    refine (limit.lift_π ((Cone.postcompose R.hom).obj (Φ.mapCone c.op)) i).trans
      (Eq.trans ?_ (limit.lift_π ((Cone.postcompose R'.hom).obj
        (Φ.mapCone ((Cocone.precompose α).obj c).op)) i).symm)
    change Φ.map (c.ι.app i.unop).op ≫ Φ.map (α.app i.unop).op ≫ R'.hom.app i =
      Φ.map (α.app i.unop ≫ c.ι.app i.unop).op ≫ R'.hom.app i
    rw [op_comp, Φ.map_comp, Category.assoc]
  rw [isHomotopyLimit_iff_sSet _ R', isHomotopyLimit_iff_sSet _ R, h]

/-- **HTT Proposition A.3.3.12, (1) ⇒ (3), colimit form, for simplicial sets.**
A homotopy colimit cocone of simplicial sets gives a homotopy limit cone of mapping
complexes into every Kan complex. The diagram need not be projectively cofibrant. -/
theorem isHomotopyLimit_contravariantHom_of_isHomotopyColimit (c : Cocone F)
    (hc : IsHomotopyColimit c) (W : SSet.{u}) [W.KanComplex] :
    IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone c.op) := by
  obtain ⟨R, hR⟩ := hc
  have : IsFibrant W := (kanQuillen_isFibrant_iff_kanComplex W).2 ‹_›
  have h := isHomotopyLimit_kanQuillen_contravariantHom R.cofibrant
    ((Cocone.precompose R.hom).obj c) hR W
  rw [cartesianEnrichment_contravariantHom] at h
  exact (isHomotopyLimit_contravariantHom_precompose_iff R.hom
    ((diagramWeakEquivalences_iff R.hom).1 R.weakEquivalence) c W).1 h

/-- **HTT Proposition A.3.3.12, (3) ⇒ (1), colimit form, for simplicial sets.**
If the mapping complexes into every Kan complex form a homotopy limit cone, then the
cocone is a homotopy colimit. The comparison map is factored as a trivial cofibration
followed by a map that restriction into every Kan complex inverts up to homotopy. -/
theorem isHomotopyColimit_of_forall_contravariantHom (c : Cocone F)
    (h : ∀ (W : SSet.{u}) [W.KanComplex],
      IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone c.op)) :
    IsHomotopyColimit c := by
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement_sSet F
  rw [isHomotopyColimit_iff_sSet c R]
  obtain ⟨Z, j, ψ, hjψ, hj, -⟩ :=
    factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) (R.comparison c)
  have : WeakEquivalence j := ((mem_trivialCofibrations_iff j).1 hj).2
  let d := (colimit.cocone R.diagram).extend j
  have hd : colimit.desc R.diagram d = j := by
    rw [colimit.desc_extend, colimit.desc_cocone, Category.id_comp]
  have hψ (W : SSet.{u}) [W.KanComplex] :
      WeakEquivalence (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).map ψ.op) := by
    let Φ := (eHomFunctor SSet.{u} SSet.{u}).flip.obj W
    have : IsFibrant W := (kanQuillen_isFibrant_iff_kanComplex W).2 ‹_›
    have h₁ := isHomotopyLimit_kanQuillen_contravariantHom R.cofibrant d (hd ▸ inferInstance) W
    rw [cartesianEnrichment_contravariantHom] at h₁
    have h₂ := (isHomotopyLimit_contravariantHom_precompose_iff R.hom
      ((diagramWeakEquivalences_iff R.hom).1 R.weakEquivalence) c W).2 (h W)
    obtain ⟨R''⟩ := exists_injectiveFibrantReplacement_sSet (R.diagram.op ⋙ Φ)
    rw [isHomotopyLimit_iff_sSet _ R''] at h₁ h₂
    have he : R''.comparison (Φ.mapCone ((Cocone.precompose R.hom).obj c).op) =
        Φ.map ψ.op ≫ R''.comparison (Φ.mapCone d.op) := by
      apply limit.hom_ext
      intro i
      simp only [InjectiveFibrantReplacement.comparison, Category.assoc, limit.lift_π]
      change Φ.map (R.hom.app i.unop ≫ c.ι.app i.unop).op ≫ R''.hom.app i =
        Φ.map ψ.op ≫ Φ.map (colimit.ι R.diagram i.unop ≫ j).op ≫ R''.hom.app i
      rw [← R.ι_comparison c i.unop, ← hjψ, ← Category.assoc, op_comp, Φ.map_comp,
        Category.assoc]
    rw [he] at h₂
    exact weakEquivalence_of_postcomp _ (R''.comparison (Φ.mapCone d.op))
  have hgeom : simplicialGeometricWeakEquivalences ψ := by
    rw [simplicialGeometricWeakEquivalences_iff_pre_kanHomotopyEquivalence]
    intro W _
    have := hψ W
    rw [contravariantHom_map_eq_pre] at this
    exact (RelativeNerve.weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan _).1 this
  have : WeakEquivalence ψ := (weakEquivalence_iff ψ).2 hgeom
  rw [← hjψ]
  infer_instance

/-- **Homotopy colimits of simplicial sets are detected by mapping complexes.**
For the Kan–Quillen model structure, a cocone is a homotopy colimit in the sense
of HTT §A.2.8 exactly when its mapping complexes into every Kan complex form a
homotopy limit cone, which is the test of HTT Remark A.3.3.13. -/
theorem isHomotopyColimit_iff_forall_contravariantHom (c : Cocone F) :
    IsHomotopyColimit c ↔ ∀ (W : SSet.{u}) [W.KanComplex],
      IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone c.op) :=
  ⟨fun hc W _ ↦ isHomotopyLimit_contravariantHom_of_isHomotopyColimit c hc W,
    isHomotopyColimit_of_forall_contravariantHom c⟩

end

end HigherToposTheory
