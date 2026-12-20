module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.Localizations
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The unit criterion for localization endofunctors

[HTT Proposition 5.2.7.4, April 2017, printed pp. 365–367](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=383).
The reflector is the corestriction of the given endofunctor to its essential
image. Naturality on the full enriched mapping objects proves universality
of the given transformation.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H
local notation "ho" => SSet.HomotopyCategory.homMk

variable {A C D : SSet.{u}}

/-- The essential-image object property of a simplicial map, computed in the
homotopy category of its codomain. -/
abbrev essentialImageProperty (f : A ⟶ C) : ObjectProperty C.HomotopyCategory :=
  (SSet.mapHomotopyCategory f).essImage

/-- The full subcategory on the essential image of a simplicial map. -/
abbrev essentialImageSubcategory (f : A ⟶ C) : C.Subcomplex :=
  fullSubcategory C (essentialImageProperty f)

/-- The original map corestricted to its actual essential image. -/
@[expose]
def toEssentialImage (f : A ⟶ C) : A ⟶ (essentialImageSubcategory f : SSet.{u}) :=
  Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ f fun a ↦
    ⟨SSet.HomotopyCategory.mk a, ⟨Iso.refl _⟩⟩)

@[reassoc (attr := simp)]
theorem toEssentialImage_ι (f : A ⟶ C) :
    toEssentialImage f ≫ (essentialImageSubcategory f).ι = f :=
  Subcomplex.lift_ι _ _

/-- The unit of a localization endofunctor is a transformation on the given endofunctor. -/
abbrev LocalizationUnit (L : C ⟶ C) := SSet.Homotopy (𝟙 C) L

namespace LocalizationUnit

variable {L : C ⟶ C}

/-- The actual component of the transformation at a source vertex. -/
def app (η : LocalizationUnit L) (x : C _⦋0⦌) : Edge x (L.app (op ⦋0⦌) x) :=
  Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x

/-- Whisker the unit by the original endofunctor on the source. -/
@[expose]
def whiskerLeft (η : LocalizationUnit L) : SSet.Homotopy L (L ≫ L) :=
  simplicialHomotopyOfCylinder ((L ▷ (Δ[1] : SSet.{u})) ≫ η.h)
    (by
      change IntervalCorrespondence.intervalFace C 0 ≫ _ = _
      rw [← Category.assoc, intervalFace_comp_whiskerRight, Category.assoc]
      change L ≫ SSet.ι₀ ≫ η.h = L
      rw [η.h₀, Category.comp_id])
    (by
      change IntervalCorrespondence.intervalFace C 1 ≫ _ = _
      rw [← Category.assoc, intervalFace_comp_whiskerRight, Category.assoc]
      change L ≫ SSet.ι₁ ≫ η.h = L ≫ L
      rw [η.h₁])

/-- Whisker the unit by the original endofunctor on the target. -/
@[expose]
def whiskerRight (η : LocalizationUnit L) : SSet.Homotopy L (L ≫ L) :=
  simplicialHomotopyOfCylinder (η.h ≫ L)
    (by rw [← Category.assoc, η.h₀, Category.id_comp])
    (by rw [← Category.assoc, η.h₁])

/-- Source whiskering evaluates the unit on the image vertex. -/
theorem whiskerLeft_app (η : LocalizationUnit L) (x : C _⦋0⦌) :
    Edge.ofSimplicialObjectHomotopy η.whiskerLeft.toSimplicialObjectHomotopy x =
      η.app (L.app (op ⦋0⦌) x) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, LocalizationUnit.app, simplicialHomotopy_component_yoneda]
  exact vertexEvaluation_whiskerRight x L η.h

/-- Target whiskering applies the endofunctor to the original component edge. -/
theorem whiskerRight_app (η : LocalizationUnit L) (x : C _⦋0⦌) :
    Edge.ofSimplicialObjectHomotopy η.whiskerRight.toSimplicialObjectHomotopy x =
      (η.app x).map L := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    LocalizationUnit.app, simplicialHomotopy_component_yoneda]
  exact vertexEvaluation_postcomp x η.h L

/-- The two unit whiskerings are pointwise equivalences. -/
@[expose]
def HasInvertibleWhiskerings (η : LocalizationUnit L) : Prop :=
  ∀ x : C _⦋0⦌, IsIso (ho ((η.app x).map L)) ∧ IsIso (ho (η.app (L.app (op ⦋0⦌) x)))

/-- The componentwise condition tests the two distinct whiskered cylinders. -/
theorem hasInvertibleWhiskerings_iff (η : LocalizationUnit L) :
    η.HasInvertibleWhiskerings ↔ ∀ x : C _⦋0⦌,
      IsIso (ho (Edge.ofSimplicialObjectHomotopy η.whiskerRight.toSimplicialObjectHomotopy x)) ∧
      IsIso (ho (Edge.ofSimplicialObjectHomotopy η.whiskerLeft.toSimplicialObjectHomotopy x)) := by
  simp only [HasInvertibleWhiskerings, whiskerLeft_app, whiskerRight_app]

end LocalizationUnit

private abbrev eVertex (X : SSet.{u}) (x : X _⦋0⦌) :=
  ForgetEnrichment.of H (vtx X x)

private abbrev eEdge {a b : C _⦋0⦌} (e : Edge a b) : eVertex C a ⟶ eVertex C b :=
  ForgetEnrichment.homOf H (homotopyEnrichmentEdge e)

private abbrev hMap (f : A ⟶ C) (x y : A _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEnrichmentEdge_raw (e : (Δ[1] : SSet.{u}) ⟶ C) :
    homotopyEnrichmentEdge (edgeOfSimplicialMap e) = SimplicialMap.homotopyEnrichmentEdge e := by
  unfold homotopyEnrichmentEdge SimplicialMap.homotopyEnrichmentEdge
  have aux (d : (Δ[1] : SSet.{u}) ⟶ C) (hd : d = e)
      (ha : d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _)
      (hb : d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _) :
      hEdgePoint d ha hb = hEdgePoint e rfl rfl := by
    subst d
    rfl
  exact aux _ (Equiv.symm_apply_apply _ _) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem eEdge_eq {a b : C _⦋0⦌} (e : Edge a b) :
    eEdge e =
      eqToHom (hoToForgetEnrichment_obj a).symm ≫
        (hoToForgetEnrichment C).map (ho e) ≫ eqToHom (hoToForgetEnrichment_obj b) := by
  have h (f : (Δ[1] : SSet.{u}) ⟶ C) :
      eEdge (edgeOfSimplicialMap f) =
        eqToHom (hoToForgetEnrichment_obj _).symm ≫
          (hoToForgetEnrichment C).map (ho (edgeOfSimplicialMap f)) ≫
            eqToHom (hoToForgetEnrichment_obj _) := by
    unfold eEdge
    rw [homotopyEnrichmentEdge_raw, hoToForgetEnrichment_homMk_edge]
  let f := SSet.yonedaEquiv.symm e.edge
  have he : (edgeOfSimplicialMap f).edge = e.edge := Equiv.apply_symm_apply _ _
  have ha := edgeMap_source e
  have hb := edgeMap_target e
  change f.app (op ⦋0⦌) _ = a at ha
  change f.app (op ⦋0⦌) _ = b at hb
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha' : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb' : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      eEdge e' = eqToHom (hoToForgetEnrichment_obj a').symm ≫
        (hoToForgetEnrichment C).map (ho e') ≫ eqToHom (hoToForgetEnrichment_obj b') := by
    subst a' b'
    rw [← Edge.ext he']
    exact h f
  exact step e ha hb he

private def hoToForgetEnrichmentFF (X : SSet.{u}) : (hoToForgetEnrichment X).FullyFaithful := by
  unfold hoToForgetEnrichment
  exact (Cat.equivOfIso (coherentRealizationComponentsIso.app X).symm).fullyFaithfulFunctor.comp
    (SimplicialFunctor.geometricComponentComparisonFullyFaithful (coherentRealization.obj X))

private theorem isIso_eEdge_iff {a b : C _⦋0⦌} (e : Edge a b) :
    IsIso (eEdge e) ↔ IsIso (ho e) := by
  rw [eEdge_eq, isIso_comp_left_iff, isIso_comp_right_iff]
  exact ⟨fun h ↦ (hoToForgetEnrichmentFF C).isIso_of_isIso_map _, fun h ↦ inferInstance⟩

private theorem eEdge_comp {a b c : C _⦋0⦌} {e : Edge a b} {d : Edge b c} {k : Edge a c}
    (t : e.CompStruct d k) : eEdge e ≫ eEdge d = eEdge k := by
  rw [eEdge_eq e, eEdge_eq d, eEdge_eq k]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp_assoc, HomotopyCategory.homMk_comp_homMk t]

private theorem isIso_geometricMap_iff {f : A ⟶ C} :
    IsIso ((Q).map f) ↔ IsIso (toKanHomotopyCategory.map f) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let K := toKanHomotopyCategory.{u}
  have h := Localization.inverts K W
  have eq := Localization.fac K h Q
  constructor
  · intro hf
    exact (NatIso.isIso_map_iff eq f).1
      (Functor.map_isIso (Localization.lift K h Q) ((Q).map f))
  · intro hf
    exact Localization.inverts Q W f
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hf)

/-- The unit test is equivalent to invertibility of its actual geometric Hom maps. -/
theorem AdjunctionUnitTransformation.isUnit_iff_isIso_geometricHomMap
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    η.IsUnit ↔ ∀ x y, IsIso (η.geometricHomMap x y) := by
  refine ⟨fun h ↦ η.isIso_geometricHomMap h, fun h x y ↦ ?_⟩
  have eq := η.mappingSpaceComparison_geometricHomMap x y
  have := h x y
  let : C.op.Quasicategory := quasicategory_op
  let i := (rightMappingSpaceHomotopyIso (SSet.opObjEquiv.symm (g.app (op ⦋0⦌) y))
    (SSet.opObjEquiv.symm x)).hom ≫ (geometricHomOppositeIso x (g.app (op ⦋0⦌) y)).hom
  have hi : IsIso ((Q).map (η.mappingSpaceComparison x y) ≫ i) := by
    change IsIso (_ ≫ _ ≫ _)
    rw [eq]
    infer_instance
  exact isIso_geometricMap_iff.1 (IsIso.of_isIso_comp_right _ i)

private theorem isIso_preHom {E : Type u} [EnrichedCategory H E]
    {a b : ForgetEnrichment H E} (e : a ⟶ b) [IsIso e] (z : ForgetEnrichment H E) :
    IsIso (preHom e z) := by
  change IsIso (((eHomFunctor H (ForgetEnrichment H E)).map e.op).app z)
  infer_instance

private theorem isIso_postHom {E : Type u} [EnrichedCategory H E]
    (z : ForgetEnrichment H E) {a b : ForgetEnrichment H E} (e : a ⟶ b) [IsIso e] :
    IsIso (postHom z e) := by
  change IsIso (((eHomFunctor H (ForgetEnrichment H E)).obj (op z)).map e)
  infer_instance

private theorem isIso_of_preHom {E : Type u} [EnrichedCategory H E]
    {a b : ForgetEnrichment H E} (e : a ⟶ b)
    [IsIso (preHom e a)] [IsIso (preHom e b)] : IsIso e := by
  open LeanFormalizations.Quasicategories.EnrichedEquivalence in
  let k : b ⟶ a := (eHomEquiv H).symm (eHomEquiv H (𝟙 a) ≫ inv (preHom e a))
  have hk : e ≫ k = 𝟙 a := by
    apply (eHomEquiv H).injective
    rw [← LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp, show eHomEquiv H k =
      eHomEquiv H (𝟙 a) ≫ inv (preHom e a) from Equiv.apply_symm_apply _ _, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  refine ⟨k, hk, ?_⟩
  apply (eHomEquiv H).injective
  apply (cancel_mono (preHom e b)).1
  simp only [LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp, ← Category.assoc, hk,
    Category.id_comp, Category.comp_id]

private theorem homotopyEnrichmentEdge_map (f : C ⟶ D) {x y : C _⦋0⦌} (e : Edge x y) :
    homotopyEnrichmentEdge e ≫ hMap f x y = homotopyEnrichmentEdge (e.map f) := by
  rw [homotopyEnrichmentEdge_formula, homotopyEnrichmentEdge_formula]
  exact geometricIntervalEdgePoint_comp _ f _ (by rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp])
    _ _ rfl rfl _ _

set_option backward.isDefEq.respectTransparency false in
private theorem preHom_map (f : C ⟶ D) {x y : C _⦋0⦌} (e : Edge x y) (z : C _⦋0⦌) :
    preHom (eEdge e) (eVertex C z) ≫ hMap f x z =
      hMap f y z ≫ preHom (eEdge (e.map f)) (eVertex D (f.app (op ⦋0⦌) z)) := by
  unfold eEdge
  rw [← homotopyEnrichmentEdge_map]
  simp only [hMap, homotopyHomMap_normalize]
  let F := SimplicialMap.homotopyEnrichedFunctor f
  have aux {a b c : SimplicialMap.homotopyEnrichment C}
      {a' b' c' : SimplicialMap.homotopyEnrichment D}
      (ha : F.obj a = a') (hb : F.obj b = b') (hc : F.obj c = c')
      (p : 𝟙_ H ⟶ (a ⟶[H] b)) :
      preHom (ForgetEnrichment.homOf H p) (ForgetEnrichment.of H c) ≫
        (F.map a c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hc)) =
      (F.map b c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) hb hc)) ≫
        preHom (ForgetEnrichment.homOf H
          (p ≫ (F.map a b ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hb))))
          (ForgetEnrichment.of H c') := by
    subst a' b' c'
    have h := LeanFormalizations.Quasicategories.EnrichedEquivalence.map_precomp F
      (ForgetEnrichment.homOf H p) (ForgetEnrichment.of H c)
    change preHom (ForgetEnrichment.homOf H p) (ForgetEnrichment.of H c) ≫ F.map a c =
      F.map b c ≫ preHom (ForgetEnrichment.homOf H (p ≫ F.map a b))
        (ForgetEnrichment.of H (F.obj c)) at h
    simpa only [eqToHom_refl, Category.comp_id] using h
  exact aux (vertex_map _ _ f x) (vertex_map _ _ f y) (vertex_map _ _ f z) (homotopyEnrichmentEdge e)

private theorem hMap_comp (f : A ⟶ C) (g : C ⟶ D) (x y : A _⦋0⦌) :
    hMap f x y ≫ hMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
      hMap (f ≫ g) x y :=
  homotopyHomMap_comp f g _ rfl rfl rfl rfl rfl rfl rfl

set_option backward.isDefEq.respectTransparency false in
private theorem hMap_id (x y : C _⦋0⦌) : hMap (𝟙 C) x y = 𝟙 _ := by
  unfold hMap homotopyHomMap
  rw [LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_id _ _ rfl]
  exact (Q).map_id _

private theorem isIso_hMap_of_fullyFaithful (f : A ⟶ C) (hf : SimplicialMap.IsFullyFaithful f)
    (x y : A _⦋0⦌) : IsIso (hMap f x y) :=
  (SimplicialMap.isFullyFaithful_iff Q f).1 hf x y

private abbrev atVertex {f g : A ⟶ C} (α : SSet.Homotopy f g) (x : A _⦋0⦌) :=
  Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy x

set_option backward.isDefEq.respectTransparency false in
private theorem preHom_naturality {L : C ⟶ C} (η : LocalizationUnit L) (x y : C _⦋0⦌) :
    postHom (eVertex C x) (eEdge (η.app y)) =
      hMap L x y ≫ preHom (eEdge (η.app x)) (eVertex C (L.app (op ⦋0⦌) y)) := by
  have h := homotopyEnrichment_cylinder_naturality η.h (𝟙 C) L x y
    (by rw [unit_cylinder_end_zero, η.h₀]) (by rw [unit_cylinder_end_one, η.h₁])
    (η.app x) (η.app y) (simplicialHomotopy_component_yoneda η x).symm
    (simplicialHomotopy_component_yoneda η y).symm
  change hMap (𝟙 C) x y ≫ postHom (eVertex C x) (eEdge (η.app y)) =
    hMap L x y ≫ preHom (eEdge (η.app x)) (eVertex C (L.app (op ⦋0⦌) y)) at h
  rw [hMap_id, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_preHom_of_invertibleWhiskerings {L : C ⟶ C}
    (η : LocalizationUnit L) (hη : η.HasInvertibleWhiskerings) (x y : C _⦋0⦌)
    (hy : IsIso (ho (η.app y))) :
    IsIso (preHom (eEdge (η.app x)) (eVertex C y)) := by
  let lx := L.app (op ⦋0⦌) x
  let ly := L.app (op ⦋0⦌) y
  let p := preHom (eEdge (η.app x)) (eVertex C y)
  have h_y := (isIso_eEdge_iff (η.app y)).2 hy
  have h_lx := (isIso_eEdge_iff (η.app lx)).2 (hη x).2
  have h_map := (isIso_eEdge_iff ((η.app x).map L)).2 (hη x).1
  have hxPost := isIso_postHom (eVertex C x) (eEdge (η.app y))
  have hlxPost := isIso_postHom (eVertex C lx) (eEdge (η.app y))
  have hLxPre := isIso_preHom (eEdge (η.app lx)) (eVertex C ly)
  have hLMap : IsIso (hMap L lx y) := by
    apply (isIso_comp_right_iff _ (preHom (eEdge (η.app lx)) (eVertex C ly))).1
    rw [← preHom_naturality]
    exact hlxPost
  -- Applying L to precomposition factors it through precomposition by L(ηₓ).
  have hMono : Mono p := by
    have := isIso_preHom (eEdge ((η.app x).map L)) (eVertex C ly)
    exact mono_of_mono_fac (preHom_map L (η.app x) y)
  -- Naturality at x and y gives a section after inverting postcomposition by ηᵧ.
  let q := postHom (eVertex C lx) (eEdge (η.app y))
  have hSplit : IsSplitEpi p := IsSplitEpi.mk' ⟨hMap L x y ≫ inv q, by
    apply (cancel_mono (postHom (eVertex C x) (eEdge (η.app y)))).1
    rw [Category.id_comp, Category.assoc, Category.assoc, ← eHom_whisker_exchange,
      IsIso.inv_hom_id_assoc, ← preHom_naturality]⟩
  exact isIso_of_mono_of_isSplitEpi p

private def enrichedVertexIso {a b : C _⦋0⦌}
    (e : SSet.HomotopyCategory.mk a ≅ SSet.HomotopyCategory.mk b) :
    eVertex C a ≅ eVertex C b :=
  eqToIso (hoToForgetEnrichment_obj a).symm ≪≫
    (hoToForgetEnrichment C).mapIso e ≪≫ eqToIso (hoToForgetEnrichment_obj b)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_preHom_of_targetIso {E : Type u} [EnrichedCategory H E]
    {a b y z : ForgetEnrichment H E} (e : a ⟶ b) (i : y ≅ z)
    [IsIso (preHom e y)] : IsIso (preHom e z) := by
  have := isIso_postHom b i.hom
  have := isIso_postHom a i.hom
  apply (isIso_comp_left_iff (postHom b i.hom) _).1
  rw [eHom_whisker_exchange]
  infer_instance

private theorem isIso_preHom_of_image {f : A ⟶ C} {a b : C _⦋0⦌} (e : Edge a b)
    (hf : ∀ x : A _⦋0⦌, IsIso (preHom (eEdge e) (eVertex C (f.app (op ⦋0⦌) x))))
    {y : C _⦋0⦌} (hy : essentialImageProperty f (SSet.HomotopyCategory.mk y)) :
    IsIso (preHom (eEdge e) (eVertex C y)) := by
  obtain ⟨x, ⟨i⟩⟩ := hy
  induction x using SSet.HomotopyCategory.rec with
  | mk x =>
    change SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ SSet.HomotopyCategory.mk y at i
    have := hf x
    exact isIso_preHom_of_targetIso _ (enrichedVertexIso i)

set_option backward.isDefEq.respectTransparency false in
/-- The localization-morphism criterion on a typed edge uses precomposition with the
image of that edge in the Book's geometric Hom. -/
theorem isLocalizationMorphism_iff_isIso_precompose_edge [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b : C _⦋0⦌} (e : Edge a b) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ↔
      P (SSet.HomotopyCategory.mk b) ∧ ∀ z : C _⦋0⦌, P (SSet.HomotopyCategory.mk z) →
        IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e) (vtx C z)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsLocalizationMorphism P f ↔ P (SSet.HomotopyCategory.mk b') ∧
        ∀ z : C _⦋0⦌, P (SSet.HomotopyCategory.mk z) →
          IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e') (vtx C z)) := by
    subst a' b'
    rw [← Edge.ext he', homotopyEnrichmentEdge_raw, isLocalizationMorphism_iff]
    rfl
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

private theorem unit_iff_isIso_preHom [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (hg : SimplicialMap.IsFullyFaithful g)
    (η : AdjunctionUnitTransformation f g) :
    η.IsUnit ↔ ∀ x y, IsIso (preHom (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) y))) := by
  rw [η.isUnit_iff_isIso_geometricHomMap]
  refine forall₂_congr fun x y ↦ ?_
  have := isIso_hMap_of_fullyFaithful g hg (f.app (op ⦋0⦌) x) y
  exact isIso_comp_left_iff (hMap g (f.app (op ⦋0⦌) x) y) _

private theorem isIso_unit_at [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (hg : SimplicialMap.IsFullyFaithful g)
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (y : D _⦋0⦌) :
    IsIso (ho (η.component (g.app (op ⦋0⦌) y))) := by
  let x := g.app (op ⦋0⦌) y
  have h := (unit_iff_isIso_preHom hg η).1 hη x
  have := h y
  have : IsIso (preHom (eEdge (η.component x)) (eVertex C ((f ≫ g).app (op ⦋0⦌) x))) :=
    h (f.app (op ⦋0⦌) x)
  exact (isIso_eEdge_iff _).1 (isIso_of_preHom (eEdge (η.component x)))

private theorem isIso_preHom_of_localizationMorphism [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b : C _⦋0⦌} (e : Edge a b)
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge))
    (z : C _⦋0⦌) (hz : P (SSet.HomotopyCategory.mk z)) :
    IsIso (preHom (eEdge e) (eVertex C z)) :=
  (isLocalizationMorphism_iff_isIso_precompose_edge P e).1 h |>.2 z hz

set_option backward.isDefEq.respectTransparency false in
private theorem whiskerings_eq_of_universalUnit {L : C ⟶ C} (η : LocalizationUnit L)
    (x : C _⦋0⦌)
    [IsIso (preHom (eEdge (η.app x)) (eVertex C (L.app (op ⦋0⦌) (L.app (op ⦋0⦌) x))))] :
    eEdge (η.app (L.app (op ⦋0⦌) x)) = eEdge ((η.app x).map L) := by
  let lx := L.app (op ⦋0⦌) x
  let p := preHom (eEdge (η.app x)) (eVertex C (L.app (op ⦋0⦌) lx))
  open LeanFormalizations.Quasicategories.EnrichedEquivalence in
  apply (eHomEquiv H).injective
  apply (cancel_mono p).1
  change homotopyEnrichmentEdge (η.app lx) ≫ p = homotopyEnrichmentEdge ((η.app x).map L) ≫ p
  calc
    _ = homotopyEnrichmentEdge (η.app x) ≫ postHom (eVertex C x) (eEdge (η.app lx)) :=
      (LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp H (eEdge (η.app x))
        (eEdge (η.app lx))).trans
        (LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp H (eEdge (η.app x))
          (eEdge (η.app lx))).symm
    _ = _ := by
      rw [preHom_naturality, ← Category.assoc, homotopyEnrichmentEdge_map]

/-- With both unit whiskerings invertible, every component of the original unit
is a localization morphism for the actual essential image. -/
theorem LocalizationUnit.isLocalizationMorphism_app [C.Quasicategory] {L : C ⟶ C}
    (η : LocalizationUnit L) (hη : η.HasInvertibleWhiskerings) (x : C _⦋0⦌) :
    IsLocalizationMorphism (essentialImageProperty L) (SSet.yonedaEquiv.symm (η.app x).edge) := by
  apply (isLocalizationMorphism_iff_isIso_precompose_edge _ _).2
  refine ⟨⟨SSet.HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩, fun z hz ↦ ?_⟩
  exact isIso_preHom_of_image (η.app x)
    (fun y ↦ isIso_preHom_of_invertibleWhiskerings η hη x _ (hη y).2) hz

private theorem image_vertex_mem (L : C ⟶ C) (y : (essentialImageSubcategory L : SSet.{u}) _⦋0⦌) :
    essentialImageProperty L (SSet.HomotopyCategory.mk y.val) :=
  (mem_fullSubcategory_obj_zero _ _).1 y.property

private theorem isIso_preHom_atVertex_iff_of_eq {T T' : C ⟶ C} (hT : T = T')
    (α : LocalizationUnit T) (β : LocalizationUnit T') (h : α.h = β.h) (x y : C _⦋0⦌) :
    IsIso (preHom (eEdge (atVertex α x)) (eVertex C y)) ↔
      IsIso (preHom (eEdge (atVertex β x)) (eVertex C y)) := by
  subst T'
  have eq : atVertex α x = atVertex β x := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda, h]
  rw [eq]

private theorem isAdjunctionUnit_of_components_localize [C.Quasicategory] {L : C ⟶ C}
    (η : LocalizationUnit L)
    (hη : ∀ x, IsLocalizationMorphism (essentialImageProperty L)
      (SSet.yonedaEquiv.symm (η.app x).edge)) :
    ∃ η' : AdjunctionUnitTransformation (toEssentialImage L) (essentialImageSubcategory L).ι,
      η'.IsUnit ∧ η'.h = η.h := by
  let i := (essentialImageSubcategory L).ι
  let η' : AdjunctionUnitTransformation (toEssentialImage L) i :=
    simplicialHomotopyOfCylinder η.h η.h₀ (η.h₁.trans (toEssentialImage_ι L).symm)
  refine ⟨η', (unit_iff_isIso_preHom (isFullyFaithful_fullSubcategory_ι _) η').2 ?_, rfl⟩
  intro x y
  exact (isIso_preHom_atVertex_iff_of_eq (toEssentialImage_ι L) η' η rfl x y.val).2
    (isIso_preHom_of_localizationMorphism _ _ (hη x) _ (image_vertex_mem L y))

/-- Condition (3) gives a unit of the adjunction with the original corestriction.
Its cylinder is the original transformation. -/
theorem LocalizationUnit.exists_adjunctionUnit_of_hasInvertibleWhiskerings
    [C.Quasicategory] {L : C ⟶ C}
    (η : LocalizationUnit L) (hη : η.HasInvertibleWhiskerings) :
    ∃ η' : AdjunctionUnitTransformation (toEssentialImage L) (essentialImageSubcategory L).ι,
      η'.IsUnit ∧ η'.h = η.h :=
  isAdjunctionUnit_of_components_localize η (η.isLocalizationMorphism_app hη)

private theorem exists_invertibleWhiskerings_of_leftAdjoint [C.Quasicategory] {L : C ⟶ C}
    (hL : IsQuasicategoryLeftAdjoint (toEssentialImage L) (essentialImageSubcategory L).ι) :
    ∃ η : LocalizationUnit L, η.HasInvertibleWhiskerings := by
  let i := (essentialImageSubcategory L).ι
  obtain ⟨α, hα⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  have hff := isFullyFaithful_fullSubcategory_ι (C := C) (essentialImageProperty L)
  let η : LocalizationUnit L := simplicialHomotopyOfCylinder α.h α.h₀ (α.h₁.trans (toEssentialImage_ι L))
  have h (x : C _⦋0⦌) (y : (essentialImageSubcategory L : SSet.{u}) _⦋0⦌) :
      IsIso (preHom (eEdge (η.app x)) (eVertex C y.val)) := by
    exact (isIso_preHom_atVertex_iff_of_eq (toEssentialImage_ι L) α η rfl x y.val).1
      ((unit_iff_isIso_preHom hff α).1 hα x y)
  have hu (x y : C _⦋0⦌) : IsIso (preHom (eEdge (η.app x)) (eVertex C (L.app (op ⦋0⦌) y))) :=
    h x ((toEssentialImage L).app (op ⦋0⦌) y)
  refine ⟨η, fun x ↦ ?_⟩
  let lx := L.app (op ⦋0⦌) x
  have := hu lx x
  have := hu lx lx
  have := hu x lx
  have hr := isIso_of_preHom (eEdge (η.app lx))
  have hl : IsIso (eEdge ((η.app x).map L)) := whiskerings_eq_of_universalUnit η x ▸ hr
  exact ⟨(isIso_eEdge_iff _).1 hl, (isIso_eEdge_iff _).1 hr⟩

private theorem isIso_atVertex_of_naturallyEquivalent [C.Quasicategory] {f g : A ⟶ C}
    (h : NaturallyEquivalent f g) :
    ∃ β : SSet.Homotopy f g, ∀ x : A _⦋0⦌, IsIso (ho (atVertex β x)) := by
  obtain ⟨b, hb₀, hb₁, hb⟩ := h
  let β := simplicialHomotopyOfCylinder b hb₀ hb₁
  refine ⟨β, fun x ↦ ?_⟩
  have eq : (atVertex β x).edge = cylinderEdge b x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [simplicialHomotopy_component_yoneda, cylinderEdge, Equiv.symm_apply_apply]
    rfl
  exact (isIso_homMk_iff_nonempty_invStruct _).2
    ((hb x).map fun I ↦ I.ofEq eq.symm)

private theorem essentialImageProperty_comp_eq_of_adjoint [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (hg : SimplicialMap.IsFullyFaithful g)
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    essentialImageProperty (f ≫ g) = essentialImageProperty g := by
  ext z
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    induction x using SSet.HomotopyCategory.rec with
    | mk x =>
      exact ⟨SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x), ⟨e⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      have := isIso_unit_at hg η hη y
      exact ⟨SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) y),
        ⟨(asIso (ho (η.component (g.app (op ⦋0⦌) y)))).symm ≪≫ e⟩⟩

private theorem essentialImageProperty_eq_of_naturallyEquivalent [C.Quasicategory] {f g : A ⟶ C}
    (h : NaturallyEquivalent f g) :
    essentialImageProperty f = essentialImageProperty g := by
  obtain ⟨β, hβ⟩ := isIso_atVertex_of_naturallyEquivalent h
  ext z
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    induction a using SSet.HomotopyCategory.rec with
    | mk a =>
      have := hβ a
      exact ⟨SSet.HomotopyCategory.mk a, ⟨(asIso (ho (atVertex β a))).symm ≪≫ e⟩⟩
  · rintro ⟨a, ⟨e⟩⟩
    induction a using SSet.HomotopyCategory.rec with
    | mk a =>
      have := hβ a
      let i := asIso (ho (atVertex β a))
      exact ⟨SSet.HomotopyCategory.mk a, ⟨i ≪≫ e⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_equivalence_to_essentialImage [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : SimplicialMap.IsFullyFaithful g) {L : C ⟶ C}
    (he : essentialImageProperty g = essentialImageProperty L) :
    ∃ q : D ⟶ (essentialImageSubcategory L : SSet.{u}),
      q ≫ (essentialImageSubcategory L).ι = g ∧ SimplicialMap.IsCategoricalEquivalence q := by
  let i := (essentialImageSubcategory L).ι
  let q : D ⟶ (essentialImageSubcategory L : SSet.{u}) := Subcomplex.lift g
    (range_le_fullSubcategory_of_vertices _ g fun y ↦ he ▸
      ⟨SSet.HomotopyCategory.mk y, ⟨Iso.refl _⟩⟩)
  have hq : q ≫ i = g := Subcomplex.lift_ι _ _
  have hi := isFullyFaithful_fullSubcategory_ι (C := C) (essentialImageProperty L)
  have hqFF : SimplicialMap.IsFullyFaithful q := (SimplicialMap.isFullyFaithful_iff Q q).2 fun x y ↦ by
    have := isIso_hMap_of_fullyFaithful i hi (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
    apply (isIso_comp_right_iff _ (hMap i (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))).1
    change IsIso (hMap q x y ≫ hMap i (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))
    rw [hMap_comp q i x y]
    exact (congrArg (fun m : D ⟶ C ↦ IsIso (hMap m x y)) hq).mpr
      (isIso_hMap_of_fullyFaithful g hg x y)
  refine ⟨q, hq, (SimplicialMap.isGeometricEquivalence_iff q).2 ⟨hqFF, ?_⟩⟩
  obtain ⟨hiFF⟩ := hi.ordinary
  change (SSet.mapHomotopyCategory q).EssSurj
  constructor
  intro z
  induction z using SSet.HomotopyCategory.rec with
  | mk z =>
    obtain ⟨y, ⟨e⟩⟩ := he.symm ▸ image_vertex_mem L z
    have hh : SSet.mapHomotopyCategory q ⋙ SSet.mapHomotopyCategory i = SSet.mapHomotopyCategory g := by
      exact (congrArg Cat.Hom.toFunctor ((SSet.hoFunctor.map_comp q i).symm)).trans
        (congrArg SSet.mapHomotopyCategory hq)
    exact ⟨y, ⟨hiFF.preimageIso (eqToIso (Functor.congr_obj hh y) ≪≫ e)⟩⟩

/-- A fully faithful right adjoint in a localization factorization descends to a
categorical equivalence with the essential image of the original endofunctor. -/
theorem exists_equivalence_to_essentialImage_of_localization [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ C} {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hL : NaturallyEquivalent (f ≫ g) L) :
    ∃ q : D ⟶ (essentialImageSubcategory L : SSet.{u}),
      q ≫ (essentialImageSubcategory L).ι = g ∧ SimplicialMap.IsCategoricalEquivalence q := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hAdj
  exact exists_equivalence_to_essentialImage hg
    ((essentialImageProperty_comp_eq_of_adjoint hg η hη).symm.trans
      (essentialImageProperty_eq_of_naturallyEquivalent hL))

private theorem exists_comp_homotopies [C.Quasicategory] {f g k : A ⟶ C}
    (α : SSet.Homotopy f g) (β : SSet.Homotopy g k) :
    ∃ γ : SSet.Homotopy f k, ∀ x,
      Nonempty ((atVertex α x).CompStruct (atVertex β x) (atVertex γ x)) := by
  let a := curry α.h
  let b := curry β.h
  have h₁ : A ◁ stdSimplex.δ (0 : Fin 2) = CartesianMonoidalCategory.fst A Δ[0] ≫ SSet.ι₁ := by
    rw [whiskerLeft_finalEdge]
    rfl
  have h₀ : A ◁ stdSimplex.δ (1 : Fin 2) = CartesianMonoidalCategory.fst A Δ[0] ≫ SSet.ι₀ := by
    rw [whiskerLeft_initialEdge]
    rfl
  have hm : stdSimplex.δ (0 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      h₁, h₀, Category.assoc, Category.assoc, α.h₁, β.h₀]
  have hv : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    have w := congrArg SSet.yonedaEquiv hm
    simpa only [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      yonedaEquiv_const] using w
  let e := edgeOfSimplicialMap a
  let d := (edgeOfSimplicialMap b).ofEq hv.symm rfl
  let t := e.compStruct d
  let T := uncurry (SSet.yonedaEquiv.symm t.simplex)
  have ht₀ : A ◁ stdSimplex.δ (0 : Fin 3) ≫ T = β.h := by
    rw [← uncurry_natural_left, ← uncurry_curry β.h]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀]
    rfl
  have ht₂ : A ◁ stdSimplex.δ (2 : Fin 3) ≫ T = α.h := by
    rw [← uncurry_natural_left, ← uncurry_curry α.h]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
    rfl
  let M := A ◁ stdSimplex.δ (1 : Fin 3) ≫ T
  have start : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ A ◁ stdSimplex.δ (1 : Fin 3) =
      SSet.ι₀ ≫ A ◁ stdSimplex.δ (2 : Fin 3) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        SSet.ι₀_snd_assoc, SSet.const_comp]
      rfl
  have finish : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ A ◁ stdSimplex.δ (1 : Fin 3) =
      SSet.ι₁ ≫ A ◁ stdSimplex.δ (0 : Fin 3) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        SSet.ι₁_snd_assoc, SSet.const_comp]
      rfl
  let γ := simplicialHomotopyOfCylinder M
    (show SSet.ι₀ ≫ M = f by dsimp only [M]; rw [← Category.assoc, start, Category.assoc, ht₂, α.h₀])
    (show SSet.ι₁ ≫ M = k by dsimp only [M]; rw [← Category.assoc, finish, Category.assoc, ht₀, β.h₁])
  exact ⟨γ, fun x ↦ ⟨simplicialHomotopy_components_compStruct x T α β γ ht₂ ht₀ rfl⟩⟩

/-- Condition (1) of HTT Proposition 5.2.7.4. The same fully faithful right
adjoint witnesses the localization and gives the composite equivalent to `L`. -/
@[expose]
def IsLocalizationEndofunctor (L : C ⟶ C) : Prop :=
  ∃ (D : SSet.{u}) (_ : D.Quasicategory) (f : C ⟶ D) (g : D ⟶ C),
    IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧ NaturallyEquivalent (f ≫ g) L

private theorem leftAdjoint_toEssentialImage_of_isLocalizationEndofunctor
    [C.Quasicategory] {L : C ⟶ C} (hL : IsLocalizationEndofunctor L) :
    IsQuasicategoryLeftAdjoint (toEssentialImage L) (essentialImageSubcategory L).ι := by
  obtain ⟨D, hD, f, g, hAdj, hg, hL⟩ := hL
  obtain ⟨q, hq, hqEquiv⟩ := exists_equivalence_to_essentialImage_of_localization hAdj hg hL
  obtain ⟨α, hα⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hAdj
  obtain ⟨β, hβ⟩ := isIso_atVertex_of_naturallyEquivalent hL
  obtain ⟨η, hη⟩ := exists_comp_homotopies α β
  change LocalizationUnit L at η
  let i := (essentialImageSubcategory L).ι
  let qHo := SSet.mapHomotopyCategory q
  have : qHo.IsEquivalence := hqEquiv.isEquivalence_mapHomotopyCategory
  have hpre (x : C _⦋0⦌) (y : (essentialImageSubcategory L : SSet.{u}) _⦋0⦌) :
      IsIso (preHom (eEdge (α.component x)) (eVertex C (i.app (op ⦋0⦌) y))) := by
    obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := qHo) (SSet.HomotopyCategory.mk y)
    induction z using SSet.HomotopyCategory.rec with
    | mk z =>
      let iz := (q ≫ i).app (op ⦋0⦌) z
      have ei : SSet.HomotopyCategory.mk iz ≅ SSet.HomotopyCategory.mk (i.app (op ⦋0⦌) y) :=
        (SSet.mapHomotopyCategory i).mapIso e
      have he : IsIso (preHom (eEdge (α.component x)) (eVertex C iz)) := by
        have w := (unit_iff_isIso_preHom hg α).1 hα x z
        have heq : iz = g.app (op ⦋0⦌) z :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hq _) z
        rwa [← heq] at w
      exact isIso_preHom_of_targetIso _ (enrichedVertexIso ei)
  have hLoc (x : C _⦋0⦌) :
      IsLocalizationMorphism (essentialImageProperty L) (SSet.yonedaEquiv.symm (η.app x).edge) := by
    refine (isLocalizationMorphism_iff_isIso_precompose_edge _ _).2
      ⟨⟨SSet.HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩, fun y hy ↦ ?_⟩
    let y' : (essentialImageSubcategory L : SSet.{u}) _⦋0⦌ :=
      ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hy⟩
    have : IsIso (preHom (eEdge (atVertex α x)) (eVertex C y)) := hpre x y'
    have := (isIso_eEdge_iff (atVertex β x)).2 (hβ x)
    have := isIso_preHom (eEdge (atVertex β x)) (eVertex C y)
    change IsIso (preHom (eEdge (atVertex η x)) (eVertex C y))
    rw [← eEdge_comp (hη x).some, eHomWhiskerRight_comp]
    infer_instance
  obtain ⟨η', hη', _⟩ := isAdjunctionUnit_of_components_localize η hLoc
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η', hη'⟩

/-- **HTT Proposition 5.2.7.4.** A localization factorization up to natural equivalence,
the adjunction of the original functor corestricted to its essential image, and
the existence of a unit with both whiskerings invertible are equivalent. -/
theorem localizationUnitCriterion [C.Quasicategory] (L : C ⟶ C) :
    List.TFAE
      [IsLocalizationEndofunctor L,
        IsQuasicategoryLeftAdjoint (toEssentialImage L) (essentialImageSubcategory L).ι,
        ∃ η : LocalizationUnit L, η.HasInvertibleWhiskerings] := by
  tfae_have 1 → 2 := leftAdjoint_toEssentialImage_of_isLocalizationEndofunctor
  tfae_have 2 → 1 := by
    intro h
    exact ⟨_, inferInstance, _, _, h, isFullyFaithful_fullSubcategory_ι _,
      (toEssentialImage_ι L).symm ▸ NaturallyEquivalent.refl L⟩
  tfae_have 2 → 3 := exists_invertibleWhiskerings_of_leftAdjoint
  tfae_have 3 → 2 := by
    rintro ⟨η, hη⟩
    obtain ⟨η', hη', _⟩ := η.exists_adjunctionUnit_of_hasInvertibleWhiskerings hη
    exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η', hη'⟩
  tfae_finish

end

end HigherToposTheory
