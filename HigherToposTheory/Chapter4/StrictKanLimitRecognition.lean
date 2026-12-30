module

public import HigherToposTheory.Chapter4.StrictKanColimitRecognition
public import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import all HigherToposTheory.Chapter4.FullSubcategoryLimitDetection
import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanLimit
import HigherToposTheory.Chapter7.InjectivelyFibrantMapping
import all HigherToposTheory.Chapter4.StrictKanHomotopyColimitComparison
import all HigherToposTheory.Chapter4.StrictKanColimitRecognition
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.BifibrantSmallFullCones
import all HigherToposTheory.Chapter4.BifibrantSmallFullCocones
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.KanQuillenNerveLimits
import all HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection

/-!
# Strict cones of Kan complexes from the recognition theorem

The limit form of `StrictKanColimitRecognition`. Let `c` be a cone over a diagram `F` of
Kan complexes on a small category, with a Kan complex as its vertex.

* `isHomotopyLimit_iff_forall_covariantHom`: `c` is a homotopy limit in the sense of
  HTT §A.2.8 exactly when its mapping complexes out of every Kan complex form a homotopy
  limit cone. This is the test of HTT Remark A.3.3.13 for limits, against Kan complexes
  (HTT Remark A.3.3.14).
* `bifibrantConeNerve_comp_kanQuillenBifibrantNerveIso`: under
  `kanQuillenBifibrantNerveIso`, the bifibrant cone nerve of `c` is `strictKanConeNerve c`.
* `isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition`: the statement of
  `isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit`, derived from the limit form
  `StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit` of HTT
  Theorem 4.2.4.1, which is proved from `homotopyColimitRecognition` on opposites.

From the limit diagram to the mapping-space tests, the cone is restricted to a full
simplicial subset with `isLimitDiagram_of_fullSubcategory` of
`HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection`; in the
other direction, `isLimitDiagram_of_forall_finite_fullSubcategory` assembles the limit
diagram from the full subsets on the vertices of the cone and finitely many more.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

/-! ### Mapping complexes out of a simplicial set -/

private theorem cartesianEnrichment_covariantHom (W : SSet.{u}) :
    @enrichedHomFunctor SSet.{u} _ _ SSet.{u} _ cartesianEnrichment W =
      enrichedHomFunctor SSet.{u} SSet.{u} W := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [eHomWhiskerLeft]
  rw [cartesianEnrichment_eComp, cartesianEnrichment_eHomEquiv]
  rfl

/-- Postcomposition out of `W`, for the default self-enrichment, is the internal Hom. -/
theorem covariantHom_map_eq_ihom_map (W : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    (enrichedHomFunctor SSet.{u} SSet.{u} W).map f = (ihom W).map f := by
  refine (Functor.congr_hom (cartesianEnrichment_covariantHom W).symm f).trans ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact enrichedOrdinaryCategorySelf_eHomWhiskerLeft SSet.{u} W f

private theorem covariantHom_eq_ihom (W : SSet.{u}) :
    enrichedHomFunctor SSet.{u} SSet.{u} W = ihom W :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact covariantHom_map_eq_ihom_map W f

/-- Postcomposition out of any simplicial set preserves weak equivalences of Kan
complexes. -/
theorem weakEquivalence_covariantHom_map (W : SSet.{u}) {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence ((enrichedHomFunctor SSet.{u} SSet.{u} W).map f) := by
  rw [covariantHom_map_eq_ihom_map]
  have : ((ihom W).obj X).KanComplex := inferInstance
  have : ((ihom W).obj Y).KanComplex := inferInstance
  exact (RelativeNerve.weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan
    ((ihom W).map f)).2 (hasSimplicialHomotopyInverse_ihom_map W
      ((RelativeNerve.weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan f).1 ‹_›))

/-! ### Comparison of the two tests for limits -/

section Comparison

variable {K : Type u} [SmallCategory K]

private theorem isHomotopyLimit_mapCone_postcompose_iff (Ψ : SSet.{u} ⥤ SSet.{u})
    {G G' : K ⥤ SSet.{u}} (β : G ⟶ G') (hβ : ∀ k, WeakEquivalence (Ψ.map (β.app k)))
    (s : Cone G) :
    IsHomotopyLimit (Ψ.mapCone ((Cone.postcompose β).obj s)) ↔ IsHomotopyLimit (Ψ.mapCone s) := by
  obtain ⟨R'⟩ := exists_injectiveFibrantReplacement_sSet (G' ⋙ Ψ)
  let R : InjectiveFibrantReplacement (G ⋙ Ψ) :=
    { diagram := R'.diagram
      hom := Functor.whiskerRight β Ψ ≫ R'.hom
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun k ↦ by
        have := hβ k
        have := (diagramWeakEquivalences_iff R'.hom).1 R'.weakEquivalence k
        change WeakEquivalence (Ψ.map (β.app k) ≫ R'.hom.app k)
        infer_instance
      fibrant := R'.fibrant }
  have h : R.comparison (Ψ.mapCone s) = R'.comparison (Ψ.mapCone ((Cone.postcompose β).obj s)) := by
    apply limit.hom_ext
    intro k
    refine (limit.lift_π ((Cone.postcompose R.hom).obj (Ψ.mapCone s)) k).trans
      (Eq.trans ?_ (limit.lift_π ((Cone.postcompose R'.hom).obj
        (Ψ.mapCone ((Cone.postcompose β).obj s))) k).symm)
    change Ψ.map (s.π.app k) ≫ Ψ.map (β.app k) ≫ R'.hom.app k =
      Ψ.map (s.π.app k ≫ β.app k) ≫ R'.hom.app k
    rw [Ψ.map_comp, Category.assoc]
  rw [isHomotopyLimit_iff_sSet _ R', isHomotopyLimit_iff_sSet _ R, h]

private theorem isHomotopyLimit_postcompose_iff {G G' : K ⥤ SSet.{u}} (β : G ⟶ G')
    (hβ : ∀ k, WeakEquivalence (β.app k)) (s : Cone G) :
    IsHomotopyLimit ((Cone.postcompose β).obj s) ↔ IsHomotopyLimit s := by
  obtain ⟨R'⟩ := exists_injectiveFibrantReplacement_sSet G'
  let R : InjectiveFibrantReplacement G :=
    { diagram := R'.diagram
      hom := β ≫ R'.hom
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun k ↦ by
        have := hβ k
        have := (diagramWeakEquivalences_iff R'.hom).1 R'.weakEquivalence k
        change WeakEquivalence (β.app k ≫ R'.hom.app k)
        infer_instance
      fibrant := R'.fibrant }
  have h : R.comparison s = R'.comparison ((Cone.postcompose β).obj s) := by
    apply limit.hom_ext
    intro k
    refine (limit.lift_π ((Cone.postcompose R.hom).obj s) k).trans
      (Eq.trans ?_ (limit.lift_π ((Cone.postcompose R'.hom).obj
        ((Cone.postcompose β).obj s)) k).symm)
    exact (Category.assoc _ _ _).symm
  rw [isHomotopyLimit_iff_sSet _ R', isHomotopyLimit_iff_sSet _ R, h]

/-- The mapping complexes out of the monoidal unit recover the original cone. -/
private theorem isHomotopyLimit_of_isHomotopyLimit_ihom_unit {G : K ⥤ SSet.{u}} (s : Cone G)
    (h : IsHomotopyLimit ((ihom (𝟙_ SSet.{u})).mapCone s)) : IsHomotopyLimit s := by
  let e : ihom (𝟙_ SSet.{u}) ≅ 𝟭 SSet.{u} := (unitNatIso (C := SSet.{u})).symm
  obtain ⟨R'⟩ := exists_injectiveFibrantReplacement_sSet G
  let R : InjectiveFibrantReplacement (G ⋙ ihom (𝟙_ SSet.{u})) :=
    { diagram := R'.diagram
      hom := Functor.whiskerLeft G e.hom ≫ R'.hom
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun k ↦ by
        have := (diagramWeakEquivalences_iff R'.hom).1 R'.weakEquivalence k
        change WeakEquivalence (e.hom.app (G.obj k) ≫ R'.hom.app k)
        infer_instance
      fibrant := R'.fibrant }
  have hcomp : R.comparison ((ihom (𝟙_ SSet.{u})).mapCone s) =
      e.hom.app s.pt ≫ R'.comparison s := by
    apply limit.hom_ext
    intro k
    refine (limit.lift_π ((Cone.postcompose R.hom).obj ((ihom (𝟙_ SSet.{u})).mapCone s)) k).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (e.hom.app s.pt ≫ ·) (limit.lift_π ((Cone.postcompose R'.hom).obj s) k))).symm)
    change (ihom (𝟙_ SSet.{u})).map (s.π.app k) ≫ e.hom.app (G.obj k) ≫ R'.hom.app k =
      e.hom.app s.pt ≫ s.π.app k ≫ R'.hom.app k
    rw [← Category.assoc, e.hom.naturality, Category.assoc]
    rfl
  rw [isHomotopyLimit_iff_sSet _ R, hcomp] at h
  rw [isHomotopyLimit_iff_sSet _ R']
  exact (weakEquivalence_precomp_iff (e.hom.app s.pt) _).1 h

end Comparison

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- **HTT Proposition A.3.3.12, limit form, for Kan complexes.** A cone of Kan complexes
with a Kan complex as vertex is a homotopy limit in the sense of HTT §A.2.8 exactly when its
mapping complexes out of every Kan complex form a homotopy limit cone. -/
theorem isHomotopyLimit_iff_forall_covariantHom (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) :
    IsHomotopyLimit c ↔ ∀ (W : SSet.{u}) [W.KanComplex],
      IsHomotopyLimit ((enrichedHomFunctor SSet.{u} SSet.{u} W).mapCone c) := by
  constructor
  · intro h W _
    obtain ⟨R⟩ := exists_injectiveFibrantReplacement_sSet F
    have hR (i : I) : WeakEquivalence (R.hom.app i) :=
      (diagramWeakEquivalences_iff R.hom).1 R.weakEquivalence i
    have hc' := (isHomotopyLimit_postcompose_iff R.hom hR c).2 h
    have : IsFibrant ((Cone.postcompose R.hom).obj c).pt :=
      (kanQuillen_isFibrant_iff_kanComplex c.pt).2 hc
    have h₁ := isHomotopyLimit_kanQuillen_covariantHom R.fibrant
      ((Cone.postcompose R.hom).obj c) hc' W
    rw [cartesianEnrichment_covariantHom] at h₁
    refine (isHomotopyLimit_mapCone_postcompose_iff _ R.hom (fun i ↦ ?_) c).1 h₁
    have := hF i
    have := kanComplex_obj_of_isInjectivelyFibrant R.fibrant i
    exact weakEquivalence_covariantHom_map W (R.hom.app i)
  · intro h
    have : (𝟙_ SSet.{u}).KanComplex :=
      inferInstanceAs (SSet.KanComplex ((SimplicialObject.const (Type u)).obj PUnit))
    have h₁ := h (𝟙_ SSet.{u})
    rw [covariantHom_eq_ihom] at h₁
    exact isHomotopyLimit_of_isHomotopyLimit_ihom_unit c h₁

/-! ### The bifibrant cone nerve of a cone of Kan complexes -/

private theorem nerveLeftCone_ordinaryLeftCone :
    nerveLeftCone (OrdinaryLeftCone.cone I) = (ordinaryLeftConeIso I).inv := by
  let f : Discrete PUnit.{u + 1} ⥤ ULift.{u} (Fin 1) := (Functor.const _).obj (ULift.up 0)
  have hcf : coneFunctor (OrdinaryLeftCone.cone I) =
      (Join.mapPair f (𝟭 I) : Join (Discrete PUnit.{u + 1}) I ⥤ OrdinaryLeftCone I) := by
    refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun j k g ↦ ?_
    induction g using Join.homInduction with
    | left i j g =>
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    | right i j g =>
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    | edge i j =>
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
  have hnat : (nerveJoinIso (Discrete PUnit.{u + 1}) I).inv ≫ nerveMap (Join.mapPair f (𝟭 I)) =
      simplicialJoinBifunctor.map (nerveMap f ×ₘ nerveMap (𝟭 I)) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) I).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact nerveJoinIso_naturality f (𝟭 I)
  have hpt : nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) ≫ nerveMap f =
      (stdSimplex.isoNerve 0).hom := by
    apply (cancel_mono (stdSimplex.isoNerve.{u} 0).inv).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change simplicialJoinBifunctor.map
      (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) ×ₘ 𝟙 (nerve I)) ≫
    (nerveJoinIso _ I).inv ≫ nerveMap (coneFunctor (OrdinaryLeftCone.cone I)) = _
  rw [hcf, hnat, ← Category.assoc, ← Functor.map_comp]
  simp only [prod_comp, Category.id_comp, hpt]
  rfl

attribute [local instance] CategoryTheory.uliftCategory uliftEnrichment

private theorem leftConeExtension_kanQuillenBifibrantToKan (c : Cone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    leftConeExtension (pointwiseBifibrantCone (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
        (kanQuillen_bifibrant_of_kanComplex _ hc)) ⋙ bifibrantOrdinary SSet.{u} ⋙
      underlyingFunctor kanQuillenBifibrantToKan =
    strictKanDiagram (coneExtendToLeftCone c) (coneExtendToLeftCone_kanComplex c hF hc) := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun j k f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => rfl
  | right i j f => rfl
  | edge i j => rfl

/-- **The cone nerve in `spaces`.** Under the identification `kanQuillenBifibrantNerveIso`
of the nerve of the bifibrant simplicial sets with `spaces`, the bifibrant cone nerve of a
cone of Kan complexes is its nerve `strictKanConeNerve`. -/
theorem bifibrantConeNerve_comp_kanQuillenBifibrantNerveIso (c : Cone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    bifibrantConeNerve (pointwiseBifibrantCone (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
        (kanQuillen_bifibrant_of_kanComplex _ hc)) ≫ kanQuillenBifibrantNerveIso.hom =
      strictKanConeNerve c hF hc := by
  rw [liftedCone_eq, Category.assoc, ← Functor.assoc,
    liftedStrictDiagramNerve_kanQuillenBifibrantNerveIso _ _ _
      (leftConeExtension_kanQuillenBifibrantToKan c hF hc)]
  unfold strictKanConeNerve strictKanCone
  rw [nerveLeftCone_ordinaryLeftCone]
  rfl

/-- In a small full subcategory containing the vertices of the cone, the limit form of the
recognition theorem identifies the limit property of the lifted cone with the mapping-space
tests at the objects of the subcategory. -/
private theorem isLimitDiagram_kanSmallFullCone_iff (c : Cone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex)
    (T : Set ((modelBifibrantNerve SSet.{u}) _⦋0⦌)) [Small.{u} T]
    (hT : Set.range ((bifibrantConeNerve (pointwiseBifibrantCone
      (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
      (kanQuillen_bifibrant_of_kanComplex _ hc))).app (op ⦋0⦌)) ⊆ T) :
    IsLimitDiagram (ordinaryStrictCone (bifibrantSmallFullCone (pointwiseBifibrantCone
      (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
      (kanQuillen_bifibrant_of_kanComplex _ hc)) T hT)).nerve ↔
    ∀ W : BifibrantSmallFull T, IsHomotopyLimit
      ((enrichedHomFunctor SSet.{u} SSet.{u} (smallFullTestObject T W).obj).mapCone c) := by
  let : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)ᵒᵖ)) :=
    hasTerminal_nativePresheaves _
  rw [StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit _
    kanComplex_discreteSimplicialIndex kanComplex_bifibrantSmallFull_kanQuillen,
    DiscreteIndex.exhibitsHomotopyLimit_iff]
  refine forall_congr' fun W ↦ ?_
  exact iff_of_eq (congrArg (fun p : Σ G : I ⥤ SSet.{u}, Cone G ↦ IsHomotopyLimit p.2)
    (bifibrantSmallFullCone_covariantHom _ T W c _ hT))

/-- **HTT Theorem 4.2.4.1 for strict cones of Kan complexes, mapping-space form.**
The nerve of a cone of Kan complexes, with a Kan complex as vertex, is a limit diagram in
`spaces` exactly when its mapping complexes out of every Kan complex form a homotopy limit
cone. The proof applies the limit form of the recognition theorem in the small full
simplicial subcategories of the Kan complexes containing the vertices of the cone. -/
theorem isLimitDiagram_strictKanConeNerve_iff_forall_covariantHom (c : Cone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsLimitDiagram (strictKanConeNerve c hF hc) ↔ ∀ (W : SSet.{u}) [W.KanComplex],
      IsHomotopyLimit ((enrichedHomFunctor SSet.{u} SSet.{u} W).mapCone c) := by
  let b := pointwiseBifibrantCone (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
    (kanQuillen_bifibrant_of_kanComplex _ hc)
  rw [← bifibrantConeNerve_comp_kanQuillenBifibrantNerveIso c hF hc,
    ← isLimitDiagram_iff_postcomp_iso_aux]
  let V := Set.range ((bifibrantConeNerve b).app (op ⦋0⦌))
  have := small_vertices_of_uliftIso (uliftLeftConeIso.{u, u + 1} (nerve I))
  have : Small.{u} V := small_range _
  constructor
  · intro hlim W _
    let x : (modelBifibrantNerve SSet.{u}) _⦋0⦌ :=
      (modelBifibrantNerveIso SSet.{u}).inv.app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv (BifibrantObjectsSimplicial SSet.{u})).symm
          (ForgetEnrichment.of SSet.{u} (ULift.up ⟨W, kanQuillen_bifibrant_of_kanComplex W ‹_›⟩)))
    let T : Set ((modelBifibrantNerve SSet.{u}) _⦋0⦌) := V ∪ {x}
    have : Small.{u} T := small_union V {x}
    let P := vertexObjectProperty T
    have hq : SSet.Subcomplex.range (bifibrantConeNerve b) ≤ fullSubcategory _ P :=
      range_le_fullSubcategory_of_vertices P _ (fun y ↦ Or.inl ⟨y, rfl⟩)
    let q' := SSet.Subcomplex.lift _ hq
    have hq' : q' ≫ (fullSubcategory _ P).ι = bifibrantConeNerve b :=
      SSet.Subcomplex.lift_ι _ _
    have h₁ : IsLimitDiagram q' :=
      isLimitDiagram_of_fullSubcategory P q' (by rw [hq']; exact hlim)
    have h₂ := (isLimitDiagram_bifibrantSmallFullCone_iff b T Set.subset_union_left q' hq').1 h₁
    have h₃ := (isLimitDiagram_kanSmallFullCone_iff c hF hc T Set.subset_union_left).1 h₂
      (equivShrink T ⟨x, Or.inr rfl⟩)
    have hobj : (smallFullTestObject T (equivShrink T ⟨x, Or.inr rfl⟩)).obj = W := by
      change (ForgetEnrichment.to SSet.{u} (modelBifibrantVertexObject
        ((equivShrink T).symm (equivShrink T ⟨x, Or.inr rfl⟩)).1)).down.obj = W
      rw [Equiv.symm_apply_apply]
      change (ForgetEnrichment.to SSet.{u}
        (simplicialNerveVertexEquiv (BifibrantObjectsSimplicial SSet.{u})
          ((modelBifibrantNerveIso SSet.{u}).hom.app (op ⦋0⦌) x))).down.obj = W
      rw [Iso.inv_hom_id_app_apply, Equiv.apply_symm_apply]
      rfl
    rwa [hobj] at h₃
  · intro htest
    apply isLimitDiagram_of_forall_finite_fullSubcategory
    intro S hS q' hq'
    have : Finite S := hS
    have : Small.{u} (V ∪ S : Set _) := small_union V S
    apply (isLimitDiagram_bifibrantSmallFullCone_iff b (V ∪ S) Set.subset_union_left q' hq').2
    apply (isLimitDiagram_kanSmallFullCone_iff c hF hc (V ∪ S) Set.subset_union_left).2
    intro W
    have : (smallFullTestObject (V ∪ S) W).obj.KanComplex :=
      (kanQuillen_isFibrant_iff_kanComplex _).1 (smallFullTestObject (V ∪ S) W).property.2
    exact htest _

/-- **Homotopy limits of Kan complexes are limits in spaces, from HTT Theorem 4.2.4.1.**
This is `isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit`, derived from the limit form
`StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit` of the recognition
theorem and the comparison `isHomotopyLimit_iff_forall_covariantHom` of the test of HTT
Remark A.3.3.13 with HTT §A.2.8. -/
theorem isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition
    (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsLimitDiagram (strictKanConeNerve c hF hc) ↔ IsHomotopyLimit c :=
  (isLimitDiagram_strictKanConeNerve_iff_forall_covariantHom c hF hc).trans
    (isHomotopyLimit_iff_forall_covariantHom c hF hc).symm

end

end HigherToposTheory
