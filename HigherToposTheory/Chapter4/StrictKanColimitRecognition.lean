module

public import HigherToposTheory.Chapter4.StrictKanHomotopyColimitComparison
public import HigherToposTheory.Chapter4.KanQuillenNerveLimits
public import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
public import HigherToposTheory.Chapter4.BifibrantSmallFullHomTests
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import HigherToposTheory.Chapter4.HomotopyColimitRecognitionTheorem
import HigherToposTheory.Chapter4.FullSubcategoryLimitDetection
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter4.BifibrantSmallFullCocones
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.KanQuillenNerveLimits
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-!
# Strict cocones of Kan complexes from the recognition theorem

[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275) for the
simplicial category of Kan complexes and an ordinary indexing category, derived from the
general theorem `homotopyColimitRecognition`.

Let `c` be a cocone under a diagram `F` of Kan complexes on a small category, with a Kan
complex as its vertex. Its nerve `strictKanCoconeNerve c` is a colimit diagram in
`spaces` exactly when its mapping complexes into every Kan complex form a homotopy limit
cone (`isColimitDiagram_strictKanCoconeNerve_iff_forall_contravariantHom`). With the
comparison `isHomotopyColimit_iff_forall_contravariantHom` of the mapping-space test of
HTT Remark A.3.3.13 with the homotopy colimits of HTT §A.2.8, this gives again
`isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit`, without the relative nerve
(`isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition`).

The proof applies `homotopyColimitRecognition` in the small full simplicial subcategories
of the Kan complexes that contain the vertices of the cocone:

* `bifibrantCoconeNerve_comp_kanQuillenBifibrantNerveIso`: under the isomorphism
  `kanQuillenBifibrantNerveIso` of the nerve of the bifibrant simplicial sets with
  `spaces`, the bifibrant cocone nerve of `c` is `strictKanCoconeNerve c`;
* from a colimit diagram to the mapping-space tests, the cocone is restricted to a full
  simplicial subset with `isColimitDiagram_of_fullSubcategory`; in the other direction,
  `isColimitDiagram_of_forall_finite_fullSubcategory` assembles the colimit diagram from
  the full subsets on the vertices of the cocone and finitely many more.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MorphismProperty Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-! ### The bifibrant cocone nerve of a cocone of Kan complexes -/

attribute [local instance] CategoryTheory.uliftCategory uliftEnrichment kanQuillenModelCategory

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- For the Kan–Quillen model structure, a Kan complex is bifibrant. -/
theorem kanQuillen_bifibrant_of_kanComplex (X : SSet.{u}) (hX : X.KanComplex) :
    IsCofibrant X ∧ IsFibrant X :=
  ⟨kanQuillen_isCofibrant X, (kanQuillen_isFibrant_iff_kanComplex X).2 hX⟩

/-- The nerve of a diagram of bifibrant simplicial sets, followed by the identification
of the bifibrant nerve with `spaces`, is the nerve of the underlying diagram of Kan
complexes. -/
private theorem liftedStrictDiagramNerve_kanQuillenBifibrantNerveIso {J : Type u}
    [SmallCategory J] (G : J ⥤ BifibrantObjectsSimplicial SSet.{u}) (F' : J ⥤ SSet.{u})
    (hF' : ∀ j, (F'.obj j).KanComplex)
    (hG : G ⋙ underlyingFunctor kanQuillenBifibrantToKan = strictKanDiagram F' hF') :
    liftedStrictDiagramNerve (G ⋙ liftedOrdinary SSet.{u}) ≫ kanQuillenBifibrantNerveIso.hom =
      strictKanDiagramNerve F' hF' := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  have hA : (modelBifibrantNerveIso SSet.{u}).hom.app d
      ((liftedStrictDiagramNerve (G ⋙ liftedOrdinary SSet.{u})).app d σ) =
        ordinaryChainSimplex (σ.down ⋙ G) := by
    apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{u + 1, u})
      fullyFaithfulSSetULift).injective
    change enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u})
      (nerveSimplexEquiv (BifibrantObjectsSimplicial SSet.{u}) d
        (ordinaryChainSimplex (σ.down ⋙ G ⋙ liftedOrdinary SSet.{u}))) =
      enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) (ordinaryChainSimplex (σ.down ⋙ G))
    rw [nerveSimplexEquiv_transport]
    exact (OriginalOrdinaryStrictModelComparison.transport_chain G σ.down).symm
  change (SimplicialNerve.map kanQuillenBifibrantToKan).app d
    ((modelBifibrantNerveIso SSet.{u}).hom.app d
      ((liftedStrictDiagramNerve (G ⋙ liftedOrdinary SSet.{u})).app d σ)) =
    ordinaryChainSimplex (σ.down ⋙ strictKanDiagram F' hF')
  rw [hA]
  change (ordinaryChainSimplex (σ.down ⋙ G)).comp SSet.{u} kanQuillenBifibrantToKan = _
  rw [ordinaryChainSimplex_comp, ← hG]
  rfl

private theorem rightConeExtension_kanQuillenBifibrantToKan (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    rightConeExtension (pointwiseBifibrantCocone (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
        (kanQuillen_bifibrant_of_kanComplex _ hc)) ⋙ bifibrantOrdinary SSet.{u} ⋙
      underlyingFunctor kanQuillenBifibrantToKan =
    strictKanDiagram (coconeExtendToRightCone c) (coconeExtendToRightCone_kanComplex c hF hc) := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun j k f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => rfl
  | right i j f => rfl
  | edge i j => rfl

/-- **The cocone nerve in `spaces`.** Under the identification
`kanQuillenBifibrantNerveIso` of the nerve of the bifibrant simplicial sets with
`spaces`, the bifibrant cocone nerve of a cocone of Kan complexes is its nerve
`strictKanCoconeNerve`. -/
theorem bifibrantCoconeNerve_comp_kanQuillenBifibrantNerveIso (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    bifibrantCoconeNerve (pointwiseBifibrantCocone (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
        (kanQuillen_bifibrant_of_kanComplex _ hc)) ≫ kanQuillenBifibrantNerveIso.hom =
      strictKanCoconeNerve c hF hc := by
  rw [liftedCocone_eq, Category.assoc, ← Functor.assoc,
    liftedStrictDiagramNerve_kanQuillenBifibrantNerveIso _ _ _
      (rightConeExtension_kanQuillenBifibrantToKan c hF hc)]
  rfl

/-! ### Colimit diagrams from mapping-space tests -/

private theorem kanComplex_bifibrantSmallFull_kanQuillen
    {T : Set ((modelBifibrantNerve SSet.{u}) _⦋0⦌)} [Small.{u} T] (x y : BifibrantSmallFull T) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  have : (smallFullTestObject T y).obj.KanComplex :=
    (kanQuillen_isFibrant_iff_kanComplex _).1 (smallFullTestObject T y).property.2
  exact inferInstanceAs
    ((CategoryTheory.ihom (smallFullTestObject T x).obj).obj (smallFullTestObject T y).obj).KanComplex

/-- In a small full subcategory containing the vertices of the cocone, the recognition
theorem identifies the colimit property of the lifted cocone with the mapping-space tests
at the objects of the subcategory. -/
private theorem isColimitDiagram_kanSmallFullCocone_iff (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex)
    (T : Set ((modelBifibrantNerve SSet.{u}) _⦋0⦌)) [Small.{u} T]
    (hT : Set.range ((bifibrantCoconeNerve (pointwiseBifibrantCocone
      (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
      (kanQuillen_bifibrant_of_kanComplex _ hc))).app (op ⦋0⦌)) ⊆ T) :
    IsColimitDiagram (ordinaryStrictCocone (bifibrantSmallFullCocone (pointwiseBifibrantCocone
      (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
      (kanQuillen_bifibrant_of_kanComplex _ hc)) T hT)).nerve ↔
    ∀ W : BifibrantSmallFull T, IsHomotopyLimit
      (((eHomFunctor SSet.{u} SSet.{u}).flip.obj (smallFullTestObject T W).obj).mapCone c.op) := by
  let : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I))) :=
    hasTerminal_nativePresheaves _
  rw [← homotopyColimitRecognition _ kanComplex_discreteSimplicialIndex
    kanComplex_bifibrantSmallFull_kanQuillen, DiscreteIndex.exhibitsHomotopyColimit_iff]
  refine forall_congr' fun W ↦ ?_
  exact iff_of_eq (congrArg (fun p : Σ G : Iᵒᵖ ⥤ SSet.{u}, Cone G ↦ IsHomotopyLimit p.2)
    (bifibrantSmallFullCocone_contravariantHom _ T W c _ hT))

/-- **HTT Theorem 4.2.4.1 for strict cocones of Kan complexes, mapping-space form.**
The nerve of a cocone of Kan complexes, with a Kan complex as vertex, is a colimit diagram
in `spaces` exactly when its mapping complexes into every Kan complex form a homotopy limit
cone. The proof applies `homotopyColimitRecognition` in the small full simplicial
subcategories of the Kan complexes containing the vertices of the cocone. -/
theorem isColimitDiagram_strictKanCoconeNerve_iff_forall_contravariantHom (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) ↔ ∀ (W : SSet.{u}) [W.KanComplex],
      IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone c.op) := by
  let b := pointwiseBifibrantCocone (fun j ↦ kanQuillen_bifibrant_of_kanComplex _ (hF j)) c
    (kanQuillen_bifibrant_of_kanComplex _ hc)
  rw [← bifibrantCoconeNerve_comp_kanQuillenBifibrantNerveIso c hF hc,
    isColimitDiagram_postcomp_iso_iff]
  let V := Set.range ((bifibrantCoconeNerve b).app (op ⦋0⦌))
  have := small_vertices_of_uliftIso (uliftRightConeIso.{u, u + 1} (nerve I))
  have : Small.{u} V := small_range _
  constructor
  · intro hcol W _
    let x : (modelBifibrantNerve SSet.{u}) _⦋0⦌ :=
      (modelBifibrantNerveIso SSet.{u}).inv.app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv (BifibrantObjectsSimplicial SSet.{u})).symm
          (ForgetEnrichment.of SSet.{u} (ULift.up ⟨W, kanQuillen_bifibrant_of_kanComplex W ‹_›⟩)))
    let T : Set ((modelBifibrantNerve SSet.{u}) _⦋0⦌) := V ∪ {x}
    have : Small.{u} T := small_union V {x}
    let P := vertexObjectProperty T
    have hq : SSet.Subcomplex.range (bifibrantCoconeNerve b) ≤ fullSubcategory _ P :=
      range_le_fullSubcategory_of_vertices P _ (fun y ↦ Or.inl ⟨y, rfl⟩)
    let q' := SSet.Subcomplex.lift _ hq
    have hq' : q' ≫ (fullSubcategory _ P).ι = bifibrantCoconeNerve b :=
      SSet.Subcomplex.lift_ι _ _
    have h₁ : IsColimitDiagram q' :=
      isColimitDiagram_of_fullSubcategory P q' (by rw [hq']; exact hcol)
    have h₂ := (isColimitDiagram_bifibrantSmallFullCocone_iff b T Set.subset_union_left q' hq').1 h₁
    have h₃ := (isColimitDiagram_kanSmallFullCocone_iff c hF hc T Set.subset_union_left).1 h₂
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
    apply isColimitDiagram_of_forall_finite_fullSubcategory
    intro S hS q' hq'
    have : Finite S := hS
    have : Small.{u} (V ∪ S : Set _) := small_union V S
    apply (isColimitDiagram_bifibrantSmallFullCocone_iff b (V ∪ S) Set.subset_union_left q' hq').2
    apply (isColimitDiagram_kanSmallFullCocone_iff c hF hc (V ∪ S) Set.subset_union_left).2
    intro W
    have : (smallFullTestObject (V ∪ S) W).obj.KanComplex :=
      (kanQuillen_isFibrant_iff_kanComplex _).1 (smallFullTestObject (V ∪ S) W).property.2
    exact htest _

/-- **Homotopy colimits of Kan complexes are colimits in spaces, from HTT Theorem 4.2.4.1.**
This is `isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit`, derived from the
general recognition theorem `homotopyColimitRecognition` and the comparison
`isHomotopyColimit_iff_forall_contravariantHom` of HTT Remark A.3.3.13 with HTT §A.2.8. -/
theorem isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition
    (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) ↔ IsHomotopyColimit c :=
  (isColimitDiagram_strictKanCoconeNerve_iff_forall_contravariantHom c hF hc).trans
    (isHomotopyColimit_iff_forall_contravariantHom c).symm

end

end HigherToposTheory
