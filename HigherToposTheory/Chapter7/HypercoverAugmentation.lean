module

public import HigherToposTheory.Chapter6.HypercompleteModelPresentation
public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
public import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import HigherToposTheory.Chapter6.LocalModelStructure.PushoutStability

/-!
# Localization of an ordinary hypercover augmentation

A strict hypercover of a representable on a small ordinary site is a local equivalence of
simplicial presheaves. Its original augmentation fits into a fibrant replacement square in
the local injective model. Under the model comparison of
[HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688),
the square gives an equivalence in hypercomplete sheaves, with a literal equation for its
image in presheaves. The reflector counits compare that equivalence with the image of the
same presheaf edge under any specified sheafification and hypercompletion adjoints.

This is the localization step used in the ordinary-site hypercover comparison in
[Hoyois, *Higher Galois Theory*, §5](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13),
related to [HTT Example 7.1.6.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733).
-/

public section

open CategoryTheory CategoryTheory.Functor Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open LocalModelStructure

local notation "Shv" J => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hyp" J => SSet.Subcomplex.toSSet (hypercompletion (Shv J))

private theorem hasLocalSimplicialLifts_pathTopology
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {U V : Cᵒᵖ ⥤ SSet.{u}} {p : U ⟶ V} (hp : HasLocalSimplicialLifts J p) :
    HasLocalSimplicialLifts (pathTopology J) (Functor.whiskerLeft (pathEndpoint (C := C)).op p) := by
  intro a n top bottom square b hba
  have hcover := J.pullback_stable (pathEndpoint.map (homOfLE hba)) (hp a.1 n top bottom square)
  refine J.superset_covering ?_ hcover
  intro c f hf
  let r := b.extend f
  have hrb : r ≤ b := b.extend_le f
  have hr : pathEndpoint.map (homOfLE (hrb.trans hba)) =
      f ≫ pathEndpoint.map (homOfLE hba) := by
    have : (homOfLE (hrb.trans hba) : r ⟶ a) = homOfLE hrb ≫ homOfLE hba := rfl
    rw [this, pathEndpoint.map_comp, pathEndpoint_extend]
    rfl
  have hf' : HasStrictLift (p.app (op c))
      (top ≫ U.map (pathEndpoint.map (homOfLE (hrb.trans hba))).op)
      (bottom ≫ V.map (pathEndpoint.map (homOfLE (hrb.trans hba))).op) := by
    rw [hr]
    exact hf
  refine ⟨c, 𝟙 c, f, ⟨r, hrb, hf', rfl, ?_⟩, Category.id_comp f⟩
  change 𝟙 (pathEndpoint.obj r) ≫ pathEndpoint.map (homOfLE hrb) = f
  rw [Category.id_comp]
  exact pathEndpoint_extend b f

/-- A strict local acyclic fibration of simplicial presheaves is a local equivalence. -/
theorem StrictLocalLifting.StrictLocalAcyclic.isLocalEquivalence
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {U V : Cᵒᵖ ⥤ SSet.{u}} {p : U ⟶ V} (hp : StrictLocalLifting.StrictLocalAcyclic J p) :
    IsLocalEquivalence J p := by
  let K := pathTopology J
  let p' := Functor.whiskerLeft (pathEndpoint (C := C)).op p
  have hlifts : HasLocalSimplicialLifts K p' := hasLocalSimplicialLifts_pathTopology J
    ((StrictLocalLifting.strictLocalAcyclic_iff J p).1 hp)
  exact (isLocalEquivalence_iff_pathTopology J p).2
    ((isLocalEquivalence_iff_boolLocSimplicial K p').2
      (diagramWeakEquivalences_le_localEquivalences _ _
        (simplicialGeometricWeakEquivalences_boolLocSimplicial K p' hlifts)))

namespace HypercoverFiniteRefinement

/-- The original augmentation of a strict hypercover is a local equivalence. -/
theorem hypercover_isLocalEquivalence
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {X : C} {U : Cᵒᵖ ⥤ SSet.{u}} {p : U ⟶ representableSSet X} (hp : IsHypercover J p) :
    IsLocalEquivalence J p :=
  hp.1.isLocalEquivalence

/-- In a model with the site's local weak equivalences, the original augmentation has a
commuting replacement square with trivial cofibrations and a trivial fibration between fibrant
presheaves. -/
theorem exists_fibrantAugmentation
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {X : C} {U : Cᵒᵖ ⥤ SSet.{u}} {p : U ⟶ representableSSet X}
    (hp : IsHypercover J p)
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) :
    letI := M
    ∃ (A B : Cᵒᵖ ⥤ SSet.{u}) (i : U ⟶ A)
      (j : representableSSet X ⟶ B) (q : A ⟶ B),
      i ≫ q = p ≫ j ∧ trivialCofibrations _ i ∧ trivialCofibrations _ j ∧
        trivialFibrations _ q ∧ IsFibrant A ∧ IsFibrant B := by
  let := M
  let Y := representableSSet X
  let t := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _) (terminal.from Y)
  let d := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _) (p ≫ t.i)
  have hB : IsFibrant t.Z := by
    have ht : t.p = terminal.from t.Z := terminal.hom_ext _ _
    refine (isFibrant_iff _).2 ?_
    rw [← ht, fibration_iff]
    exact t.hp
  have hq : Fibration d.p := (fibration_iff _).2 d.hp
  have hA : IsFibrant d.Z := isFibrant_of_fibration d.p
  have hi : (localEquivalences J) d.i := hMw ▸ d.hi.2
  have hj : (localEquivalences J) t.i := hMw ▸ t.hi.2
  have hcomp : (localEquivalences J) (d.i ≫ d.p) := by
    rw [d.fac]
    exact (localEquivalences J).comp_mem _ _ (hypercover_isLocalEquivalence J hp) hj
  have hweak : (localEquivalences J) d.p :=
    (localEquivalences J).of_precomp _ _ hi hcomp
  exact ⟨d.Z, t.Z, d.i, t.i, d.p, d.fac, d.hi, t.hi, ⟨d.hp, hMw.symm ▸ hweak⟩, hA, hB⟩

end HypercoverFiniteRefinement

section Comparison

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

/-- The inclusion of the local model into the global injective model sends the strict edge of a
map to the strict edge of that same map. -/
theorem LocalModelStructure.strictBifibrantArrow_inclusion {A B : Cᵒᵖ ⥤ SSet.{u}}
    (hA : BifibrantFor M A) (hB : BifibrantFor M B) (q : A ⟶ B) :
    strictBifibrantArrow M hA hB q ≫ bifibrantNerveInclusion J M I hMcof hMw hIcof hIw =
      strictBifibrantArrow I (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hA)
        (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hB) q := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  apply EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl)
  intro a b
  simp only [eqToHom_refl]
  apply Category.comp_id

private theorem isEquivalenceEdge_of_hypercompletion_image {D : SSet.{u + 1}} [D.Quasicategory]
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (hypercompletion D : SSet.{u + 1}))
    (he : e ≫ hypercompletionInclusion D ∈ infinityConnectiveEdges D) :
    IsEquivalenceEdge e := by
  let P := hypercompleteObjects D
  let incl := hypercompletionInclusion D
  have hsrc : LocalEquivalences.IsLocal (infinityConnectiveEdges D) (edgeSource (e ≫ incl)) :=
    (mem_fullSubcategory_obj_zero P _).1 (edgeSource e).property
  have htgt : LocalEquivalences.IsLocal (infinityConnectiveEdges D) (edgeTarget (e ≫ incl)) :=
    (mem_fullSubcategory_obj_zero P _).1 (edgeTarget e).property
  have h : IsEquivalenceEdge (e ≫ incl) :=
    isEquivalenceEdge_of_isSEquivalence
      (isSEquivalence_of_mem he) hsrc htgt
  let : (hypercompletion D : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  have hm : IsIso ((mapHomotopyCategory incl).map
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))) :=
    isIso_homMk_of_edge_eq _ ((Edge.mk' (SSet.yonedaEquiv e)).map incl)
      (SSet.yonedaEquiv_comp e _) h
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ ff _ _
    (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) hm

namespace HypercoverFiniteRefinement

/-- The local fibrant replacement of the original augmentation induces an equivalence in
hypercomplete sheaves. The model comparison and the replacement edge have the specified
presheaf images. -/
theorem exists_hypercompletionAugmentation
    {X : C} {U : Cᵒᵖ ⥤ SSet.{u}} {p : U ⟶ representableSSet X}
    (hp : IsHypercover J p) :
    letI := M
    ∃ (F : bifibrantNerve M ⟶ (Hyp J)),
      SSet.categoricalEquivalences F ∧
      F ≫ (hypercompletion (Shv J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
        bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫
          injectivePresheafComparison C I hIcof hIw ∧
      ∃ (A B : Cᵒᵖ ⥤ SSet.{u}) (i : U ⟶ A)
        (j : representableSSet X ⟶ B) (q : A ⟶ B)
        (hA : BifibrantFor M A) (hB : BifibrantFor M B),
        i ≫ q = p ≫ j ∧ trivialCofibrations _ i ∧ trivialCofibrations _ j ∧
          trivialFibrations _ q ∧
          (strictBifibrantArrow M hA hB q ≫ F) ≫ (hypercompletion (Shv J)).ι ≫
              (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
            strictBifibrantArrow I (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hA)
              (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hB) q ≫
                injectivePresheafComparison C I hIcof hIw ∧
          IsEquivalenceEdge (strictBifibrantArrow M hA hB q ≫ F) := by
  let := M
  obtain ⟨F, hF, heF⟩ :=
    exists_categoricalEquivalence_hypercompletion_localModel_unconditional J M I hMcof hMw hIcof hIw
  obtain ⟨A, B, i, j, q, hq, hi, hj, hqTriv, hA, hB⟩ := exists_fibrantAugmentation J hp M hMw
  let hA' : BifibrantFor M A := ⟨isCofibrant_injective M hMcof A, hA⟩
  let hB' : BifibrantFor M B := ⟨isCofibrant_injective M hMcof B, hB⟩
  let s := strictBifibrantArrow M hA' hB' q
  let inc := bifibrantNerveInclusion J M I hMcof hMw hIcof hIw
  let e := s ≫ F
  let g := e ≫ (hypercompletion (Shv J)).ι
  have hg : g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
      (s ≫ inc) ≫ injectivePresheafComparison C I hIcof hIw := by
    simpa only [g, e, inc, Category.assoc] using congrArg (fun t ↦ s ≫ t) hF
  have hStrict := LocalModelStructure.strictBifibrantArrow_inclusion J M I hMcof hMw hIcof hIw hA' hB' q
  have hlocal : (s ≫ inc) ∈ localEquivalenceEdges J I := by
    change IsLocalEquivalence J (edgePresheafMap I
      (strictBifibrantArrow M hA' hB' q ≫ bifibrantNerveInclusion J M I hMcof hMw hIcof hIw))
    erw [hStrict, edgePresheafMap_strictBifibrantArrow]
    change localEquivalences J q
    rw [← hMw]
    exact hqTriv.2
  have hconn := (mem_localEquivalenceEdges_iff_mem_infinityConnectiveEdges
    J I hIcof hIw (s ≫ inc) g hg).1 hlocal
  let : (Shv J).Quasicategory := fullSubcategory_quasicategory _
  have hImage := hg
  change g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    (strictBifibrantArrow M hA' hB' q ≫ bifibrantNerveInclusion J M I hMcof hMw hIcof hIw) ≫ _ at hImage
  erw [hStrict] at hImage
  exact ⟨F, heF, hF, A, B, i, j, q, hA', hB', hq, hi, hj, hqTriv,
    by simpa only [g, e, s, Category.assoc] using hImage,
    isEquivalenceEdge_of_hypercompletion_image e hconn⟩

end HypercoverFiniteRefinement

end Comparison

open HypercompletePresentation in
private theorem reflectedArrow_iso {P D : SSet.{u}} [P.Quasicategory] [D.Quasicategory]
    {a : P ⟶ D} {i : D ⟶ P} (hi : SimplicialMap.IsFullyFaithful i)
    (ha : IsQuasicategoryLeftAdjoint a i) (e : (Δ[1] : SSet.{u}) ⟶ D) :
    Nonempty (arrowOf (e ≫ i ≫ a) ≅ arrowOf e) := by
  obtain ⟨adj⟩ := ha.nonempty_adjunction
  have := hi.ordinary.some.full
  have := hi.ordinary.some.faithful
  have : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  rw [← Category.assoc, arrowOf_comp, arrowOf_comp]
  exact ⟨Arrow.isoMk (asIso (adj.counit.app (arrowOf e).left))
    (asIso (adj.counit.app (arrowOf e).right)) (adj.counit.naturality (arrowOf e).hom).symm⟩

namespace HypercoverFiniteRefinement

open HypercompletePresentation

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- Given the presheaf image equation of `exists_hypercompletionAugmentation`, applying the
specified sheafification `a` and hypercompletion `L` to that image gives an equivalence.
The two reflector counits give an isomorphism with the original comparison arrow in the
arrow category of the homotopy category of hypersheaves. -/
theorem compare_sheafification_hypercompletion
    {a : presheaves (nerve C) ⟶ Shv J} {L : (Shv J) ⟶ Hyp J}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Shv J)).ι)
    {t : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C)} {e : (Δ[1] : SSet.{u + 1}) ⟶ Hyp J}
    (hImage : e ≫ (hypercompletion (Shv J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι = t)
    (he : IsEquivalenceEdge e) :
    IsEquivalenceEdge (t ≫ a ≫ L) ∧ Nonempty (arrowOf (t ≫ a ≫ L) ≅ arrowOf e) := by
  let : (Shv J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp J).Quasicategory := fullSubcategory_quasicategory _
  let iS := (SiteSheaves.sheavesOnSite (nerveTopology J)).ι
  let iH := (hypercompletion (Shv J)).ι
  rw [← hImage]
  refine ⟨?_, ?_⟩
  · simpa only [Category.assoc] using
      LocalModelStructure.isEquivalenceEdge_comp e (iH ≫ iS ≫ a ≫ L) he
  · obtain ⟨sheafCounit⟩ := reflectedArrow_iso (isFullyFaithful_fullSubcategory_ι _) ha (e ≫ iH)
    obtain ⟨hyperCounit⟩ := reflectedArrow_iso (isFullyFaithful_fullSubcategory_ι _) hL e
    refine ⟨?_⟩
    calc
      arrowOf ((e ≫ iH ≫ iS) ≫ a ≫ L) ≅ arrowOf (((e ≫ iH) ≫ iS ≫ a) ≫ L) :=
        eqToIso (by simp only [Category.assoc])
      _ ≅ arrowOf ((e ≫ iH) ≫ L) := eqToIso (arrowOf_comp _ L) ≪≫
        (mapHomotopyCategory L).mapArrow.mapIso sheafCounit ≪≫ eqToIso (arrowOf_comp _ L).symm
      _ ≅ arrowOf (e ≫ iH ≫ L) := eqToIso (by rw [Category.assoc])
      _ ≅ arrowOf e := hyperCounit

end HypercoverFiniteRefinement

end HigherToposTheory
