module

public import HigherToposTheory.Appendix.ProjectiveYonedaAmbientQuillenChain
public import HigherToposTheory.Chapter5.EnrichedPresheafWeightedRealization
import HigherToposTheory.Chapter1.PerfectModelRecognition
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The shared small object universe in HTT A.3.7.7

Smallness of the original model's object type forces its enriched Homs to be thin
at all simplicial degrees. The full strict projective presheaf carrier of a
nonempty site still cannot be resized to the enrichment universe.

The original cofibrant and fibrant replacements instead connect each thin
simplicial model to a trivial model on a full enriched subcategory. An
equivalence of the original bifibrant nerves identifies the homotopy
categories and hence the two trivial models. Every vertex of the resulting
simplicial Quillen chain stays in the shared object universe.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedPresheafWeightedRealization
open scoped MonoidalCategory Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

universe u v a b

/-- The ordinary category of a combinatorial simplicial model is thin if its
objects fit in the universe of its simplicial enrichment and generating data. -/
theorem isThin_of_small_combinatorialSimplicial
    {M : Type v} [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    [Small.{u} M] (hComb : IsCombinatorialModelCategory.{u} M) : Quiver.IsThin M := by
  let : LocallySmall.{u} M := ⟨fun X Y ↦ small_of_injective (eHomEquiv SSet.{u} (X := X) (Y := Y)).injective⟩
  let : IsLocallyPresentable.{u} M := hComb.isLocallyPresentable
  let : HasLimitsOfSize.{u, u} M := hasLimitsOfSize_of_isLocallyPresentable
  let e := equivSmallModel.{u} M
  let : HasProducts.{u} (SmallModel.{u} M) := fun J ↦
    Adjunction.hasLimitsOfShape_of_equivalence (J := Discrete J) e.inverse
  intro X Y
  exact ⟨fun f g ↦ e.functor.map_injective (Subsingleton.elim _ _)⟩

/-- Thinness passes to every simplex of the original enriched Hom, using the actual tensor
adjunction of the model. In particular, enlarging the object universe is not needed to
replace the original Hom action by a thin one. -/
theorem subsingleton_enrichedHom_simplex_of_thin
    {M : Type v} [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    [Quiver.IsThin M] (hM : IsSimplicialModelCategory.{u} M) (X Y : M) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((X ⟶[SSet.{u}] Y).obj d) := by
  obtain ⟨T, -⟩ := hM
  let e : (((T.tensor.obj X).obj (stdSimplex.obj d.unop)) ⟶ Y) ≃ (X ⟶[SSet.{u}] Y).obj d :=
    ((T.tensorHom.adj X).homEquiv _ _).trans SSet.yonedaEquiv
  exact e.symm.injective.subsingleton

section ThinReplacement

variable {M : Type v} [Category.{a} M] [ModelCategory M] [Quiver.IsThin M]

/-- In a thin model the chosen cofibrant resolution is a coreflector on the original
cofibrant objects. Its object and arrow assignments are the mounted replacements. -/
@[expose] def thinCofibrantCoreflector : M ⥤ CofibrantObject M where
  obj X := CofibrantObject.mk (CofibrantObject.HoCat.resolutionObj X)
  map f := CofibrantObject.homMk (CofibrantObject.HoCat.resolutionMap f)
  map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

private def liftToThinCofibrantResolution {X Y : M} [IsCofibrant X] (f : X ⟶ Y) :
    X ⟶ CofibrantObject.HoCat.resolutionObj Y := by
  let sq : CommSq (initial.to _) (initial.to X) (CofibrantObject.HoCat.pResolutionObj Y) f :=
    ⟨Subsingleton.elim _ _⟩
  exact sq.lift

/-- The comparison from the original cofibrant replacement is the counit of the
actual inclusion–coreflector adjunction. -/
def thinCofibrantCoreflectorAdjunction : CofibrantObject.ι (C := M) ⊣ thinCofibrantCoreflector :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := fun f ↦ ⟨liftToThinCofibrantResolution f⟩
          invFun := fun f ↦ f.hom ≫ CofibrantObject.HoCat.pResolutionObj Y
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _) }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _) }

/-- On the original underlying category the counit is the specified trivial fibration. -/
theorem thinCofibrantCoreflectorAdjunction_counit (Y : M) :
    thinCofibrantCoreflectorAdjunction.counit.app Y = CofibrantObject.HoCat.pResolutionObj Y :=
  Subsingleton.elim _ _

/-- The chosen fibrant replacement on a thin model is a reflector into the original
fibrant objects. -/
@[expose] def thinFibrantReflector : M ⥤ FibrantObject M where
  obj X := FibrantObject.mk (FibrantObject.HoCat.resolutionObj X)
  map f := FibrantObject.homMk (FibrantObject.HoCat.resolutionMap f)
  map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

private def liftFromThinFibrantResolution {X Y : M} [IsFibrant Y] (f : X ⟶ Y) :
    FibrantObject.HoCat.resolutionObj X ⟶ Y := by
  let sq : CommSq f (FibrantObject.HoCat.iResolutionObj X) (terminal.from Y) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  exact sq.lift

/-- The original fibrant replacement unit is the unit of the reflector–inclusion adjunction. -/
def thinFibrantReflectorAdjunction : thinFibrantReflector ⊣ FibrantObject.ι (C := M) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ ↦
        { toFun := fun f ↦ FibrantObject.HoCat.iResolutionObj X ≫ f.hom
          invFun := fun f ↦ ⟨liftFromThinFibrantResolution f⟩
          left_inv := fun _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

/-- On the original underlying category the unit is the specified trivial cofibration. -/
theorem thinFibrantReflectorAdjunction_unit (X : M) :
    thinFibrantReflectorAdjunction.unit.app X = FibrantObject.HoCat.iResolutionObj X :=
  Subsingleton.elim _ _

variable [EnrichedOrdinaryCategory SSet.{u} M]

private theorem isIso_thinHomMap (hM : IsSimplicialModelCategory.{u} M) {X Y X' Y' : M}
    (f : (X ⟶[SSet.{u}] Y) ⟶ (X' ⟶[SSet.{u}] Y')) (g : (X' ⟶ Y') → (X ⟶ Y)) : IsIso f := by
  apply (NatTrans.isIso_iff_isIso_app f).2
  intro d
  let : Subsingleton ((X ⟶[SSet.{u}] Y).obj d) := subsingleton_enrichedHom_simplex_of_thin hM X Y d
  let : Subsingleton ((X' ⟶[SSet.{u}] Y').obj d) := subsingleton_enrichedHom_simplex_of_thin hM X' Y' d
  apply (isIso_iff_bijective _).2
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun a ↦ ?_⟩
  let b := (X' ⟶[SSet.{u}] Y').map (SimplexCategory.const ⦋0⦌ d.unop 0).op a
  let k : X' ⟶ Y' := (eHomEquiv SSet.{u}).symm (SSet.const b)
  exact ⟨(eHomEquiv SSet.{u} (g k)).app d PUnit.unit, Subsingleton.elim _ _⟩

/-- For a cofibrant test object, postcomposition with the original replacement counit
is an isomorphism on the given simplicial Hom. This verifies the enriched mate for
coreflection without changing or discretizing the enrichment. -/
theorem isIso_enrichedHom_cofibrantResolution (hM : IsSimplicialModelCategory.{u} M)
    (X Y : M) [IsCofibrant X] :
    IsIso (eHomWhiskerLeft SSet.{u} X (CofibrantObject.HoCat.pResolutionObj Y)) :=
  isIso_thinHomMap hM _ liftToThinCofibrantResolution

/-- For a fibrant test object, precomposition with the original fibrant replacement
unit is an isomorphism on the given simplicial Hom. -/
theorem isIso_enrichedHom_fibrantResolution (hM : IsSimplicialModelCategory.{u} M)
    (X Y : M) [IsFibrant Y] :
    IsIso (eHomWhiskerRight SSet.{u} (FibrantObject.HoCat.iResolutionObj X) Y) :=
  isIso_thinHomMap hM _ liftFromThinFibrantResolution


section CofibrantModel

omit [EnrichedOrdinaryCategory SSet.{u} M]

open MorphismProperty

local notation "iC" => CofibrantObject.ι (C := M)

omit [Quiver.IsThin M] in
private theorem thinCofibrantFactorization (P Q : MorphismProperty M)
    [P.HasFactorization Q] (hP : P ≤ cofibrations M) :
    (P.inverseImage iC).HasFactorization (Q.inverseImage iC) := by
  refine ⟨fun {X Y} f ↦ ?_⟩
  let F := factorizationData P Q f.hom
  let : Cofibration F.i := (cofibration_iff F.i).2 (hP _ F.hi)
  let : IsCofibrant F.Z := isCofibrant_of_cofibration F.i
  exact ⟨CofibrantObject.mk F.Z, ⟨F.i⟩, ⟨F.p⟩, ObjectProperty.hom_ext _ F.fac, F.hi, F.hp⟩

private theorem thinCofibrant_hasLiftingProperty
    {A B X Y : CofibrantObject M} (f : A ⟶ B) (g : X ⟶ Y) [HasLiftingProperty f.hom g.hom] :
    HasLiftingProperty f g := by
  refine ⟨fun {p q} sq ↦ ?_⟩
  let sq' : CommSq p.hom f.hom g.hom q.hom := ⟨Subsingleton.elim _ _⟩
  exact CommSq.HasLift.mk' ⟨⟨sq'.lift⟩, ObjectProperty.hom_ext _ sq'.fac_left,
    ObjectProperty.hom_ext _ sq'.fac_right⟩

/-- The cofibrant objects of a thin model category carry the restricted three classes.
Both model factorizations stay in the full subcategory since they start with a cofibration.
The coreflector and inclusion give its finite limits and colimits. -/
@[expose, instance_reducible] def thinCofibrantModel : ModelCategory (CofibrantObject M) := by
  let : Coreflective iC := ⟨thinCofibrantCoreflector, thinCofibrantCoreflectorAdjunction⟩
  let : CategoryWithCofibrations (CofibrantObject M) := ⟨(cofibrations M).inverseImage iC⟩
  let : CategoryWithFibrations (CofibrantObject M) := ⟨(fibrations M).inverseImage iC⟩
  let : CategoryWithWeakEquivalences (CofibrantObject M) := ⟨(weakEquivalences M).inverseImage iC⟩
  exact
    { cm1a := ⟨fun J _ _ ↦ hasLimitsOfShape_of_coreflective iC⟩
      cm1b := ⟨fun J _ _ ↦ hasColimitsOfShape_of_coreflective iC⟩
      cm3a := by
        change ((weakEquivalences M).inverseImage iC).IsStableUnderRetracts
        infer_instance
      cm3b := by
        change ((fibrations M).inverseImage iC).IsStableUnderRetracts
        infer_instance
      cm3c := by
        change ((cofibrations M).inverseImage iC).IsStableUnderRetracts
        infer_instance
      cm4a := by
        intro A B X Y f g _ _ _
        let : Cofibration f.hom := ⟨Cofibration.mem (f := f)⟩
        let : WeakEquivalence f.hom := ⟨WeakEquivalence.mem (f := f)⟩
        let : Fibration g.hom := ⟨Fibration.mem (f := g)⟩
        exact thinCofibrant_hasLiftingProperty f g
      cm4b := by
        intro A B X Y f g _ _ _
        let : Cofibration f.hom := ⟨Cofibration.mem (f := f)⟩
        let : Fibration g.hom := ⟨Fibration.mem (f := g)⟩
        let : WeakEquivalence g.hom := ⟨WeakEquivalence.mem (f := g)⟩
        exact thinCofibrant_hasLiftingProperty f g
      cm5a := by
        exact thinCofibrantFactorization (trivialCofibrations M) (fibrations M) inf_le_left
      cm5b := by
        exact thinCofibrantFactorization (cofibrations M) (trivialFibrations M) le_rfl }

/-- The original inclusion is a left Quillen functor for the restricted model. -/
theorem thinCofibrantCoreflector_isQuillen :
    letI := thinCofibrantModel (M := M)
    IsQuillenAdjunction (thinCofibrantCoreflectorAdjunction (M := M)) := by
  let : ModelCategory (CofibrantObject M) := thinCofibrantModel
  refine ⟨?_, ?_⟩
  · intro X Y f h
    change ((cofibrations M).inverseImage iC) f at h
    exact h
  · intro X Y f h
    change ((trivialCofibrations M).inverseImage iC) f at h
    exact h

/-- The coreflection gives the first ordinary Quillen-equivalence step inside the
original object universe. Its counit is the original trivial fibration. -/
theorem thinCofibrantCoreflector_leftDerived_isEquivalence :
    letI := thinCofibrantModel (M := M)
    (thinCofibrantCoreflector_isQuillen (M := M)).leftDerived.IsEquivalence := by
  let : ModelCategory (CofibrantObject M) := thinCofibrantModel
  apply (thinCofibrantCoreflector_isQuillen (M := M)).left_isEquivalence_iff_criterion.2
  intro X Y _ _ f
  have hm : (thinCofibrantCoreflectorAdjunction.homEquiv X Y).symm f =
      f.hom ≫ CofibrantObject.HoCat.pResolutionObj Y := Subsingleton.elim _ _
  rw [hm]
  have hf : WeakEquivalence f ↔ WeakEquivalence f.hom :=
    (weakEquivalence_iff f).trans (weakEquivalence_iff f.hom).symm
  have hpost : WeakEquivalence (f.hom ≫ CofibrantObject.HoCat.pResolutionObj Y) ↔
      WeakEquivalence f.hom := by
    let g : X.obj ⟶ CofibrantObject.HoCat.resolutionObj Y := f.hom
    let p : CofibrantObject.HoCat.resolutionObj Y ⟶ Y := CofibrantObject.HoCat.pResolutionObj Y
    let : WeakEquivalence p := by
      change WeakEquivalence (CofibrantObject.HoCat.pResolutionObj Y)
      infer_instance
    exact weakEquivalence_postcomp_iff (C := M) g p
  exact hf.trans hpost.symm

end CofibrantModel

section CofibrantSimplicial

private theorem subsingleton_map_to_thinHom (hM : IsSimplicialModelCategory.{u} M)
    (X Y : M) (K : SSet.{u}) :
    Subsingleton (K ⟶ (X ⟶[SSet.{u}] Y)) := by
  constructor
  intro f g
  ext d a
  exact (subsingleton_enrichedHom_simplex_of_thin hM X Y d).elim _ _

private theorem isCofibrant_thinTensor (T : SimplicialTensorCotensor (C := M))
    (hT : T.PushoutProductCofibration) (X : CofibrantObject M) (K : SSet.{u}) :
    IsCofibrant ((T.tensor.obj X.obj).obj K) := by
  let F := T.tensor.obj X.obj
  let Z : SSet.{u} := ⊥_ _
  have hi : IsInitial (F.obj Z) := IsInitial.ofUniqueHom
    (fun Y ↦ ((T.tensorHom.adj X.obj).homEquiv Z Y).symm (initial.to _))
    (fun _ _ ↦ Subsingleton.elim _ _)
  let : Mono (initial.to K) := (initialIsInitial (C := SSet.{u})).mono_from (initial.to K)
  exact (isCofibrant_iff_of_isInitial _ hi).2
    (T.cofibration_tensorParameter hT X.obj (initial.to K))

private def thinCofibrantTensors (T : SimplicialTensorCotensor (C := M))
    (hT : T.PushoutProductCofibration) : EnrichedTensors SSet.{u} (CofibrantObject M) where
  tensor X K :=
    letI := isCofibrant_thinTensor T hT X K
    CofibrantObject.mk ((T.tensor.obj X.obj).obj K)
  unit X K := T.enrichedTensors.unit X.obj K
  represents X Y K L := T.enrichedTensors.represents X.obj Y.obj K L

set_option backward.isDefEq.respectTransparency false in
private def thinCofibrantCotensors (hM : IsSimplicialModelCategory.{u} M) (T : SimplicialTensorCotensor (C := M)) :
    EnrichedCotensors SSet.{u} (CofibrantObject M) where
  cotensor Y K := thinCofibrantCoreflector.obj (T.enrichedCotensors.cotensor Y.obj K)
  counit Y K := T.enrichedCotensors.counit Y.obj K ≫
    eHomWhiskerRight SSet.{u}
      (CofibrantObject.HoCat.pResolutionObj (T.enrichedCotensors.cotensor Y.obj K)) Y.obj
  represents Y X K L := by
    let Z := T.enrichedCotensors.cotensor Y.obj K
    let p : CofibrantObject.HoCat.resolutionObj Z ⟶ Z := CofibrantObject.HoCat.pResolutionObj Z
    let : IsIso (eHomWhiskerLeft SSet.{u} X.obj p) :=
      isIso_enrichedHom_cofibrantResolution hM X.obj Z
    let e' := (Iso.refl L).homCongr (asIso (eHomWhiskerLeft SSet.{u} X.obj p))
    have hb := (T.enrichedCotensors.represents Y.obj X.obj K L).comp e'.bijective
    convert hb using 1 <;> try rfl
    funext f
    let : Subsingleton ((L ⊗ K) ⟶ (X.obj ⟶[SSet.{u}] Y.obj)) :=
      subsingleton_map_to_thinHom hM X.obj Y.obj (L ⊗ K)
    exact Subsingleton.elim _ _

/-- The restricted model uses the full original simplicial enrichment. Its tensors are
the original tensors and its cotensors are the original cotensors followed by cofibrant
coreflection. The enriched pullback comparison uses the original two-variable action. -/
theorem thinCofibrantModel_isSimplicial (hM : IsSimplicialModelCategory.{u} M) :
    letI := thinCofibrantModel (M := M)
    IsSimplicialModelCategory.{u} (CofibrantObject M) := by
  let : ModelCategory (CofibrantObject M) := thinCofibrantModel
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  have : IsMonoidalModelCategory SSet.{u} := kanQuillen_isMonoidalModelCategory
  have hm := isEnrichedModelCategory_iff_pullbackComparison.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hM)
  obtain ⟨T, hT⟩ := hM
  apply isEnrichedModelCategory_iff_isSimplicialModelCategory.1
  refine isEnrichedModelCategory_iff_pullbackComparison.2
    ⟨⟨thinCofibrantTensors T hT.1⟩,
      ⟨thinCofibrantCotensors ⟨T, hT⟩ T⟩, ?_⟩
  intro X Y U V i p P hi hp
  let P' : (eHomFunctor SSet.{u} M).PullbackObjObj i.hom p.hom :=
    ⟨P.pt, P.fst, P.snd, P.isPullback, P.π, P.π_fst, P.π_snd⟩
  obtain ⟨hf, ht⟩ := hm.2.2 i.hom p.hom P' ⟨hi.mem⟩ ⟨hp.mem⟩
  exact ⟨hf, fun h ↦ ht (h.imp (fun hw ↦ ⟨hw.mem⟩) (fun hw ↦ ⟨hw.mem⟩))⟩

end CofibrantSimplicial

section CofibrantEnrichedLink

open CombinatorialModelPresentability SplitUniverseQuillen
set_option hygiene false in
local notation "V" => SSet.{u}
local notation "U" => ForgetEnrichment V

private def thinHomMap {C : Type v} {D : Type v} [Category.{a} C] [Category.{b} D]
    [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D]
    [Quiver.IsThin D] [ModelCategory D] (hD : IsSimplicialModelCategory.{u} D)
    {X Y : C} {X' Y' : D} (f : (X ⟶ Y) → (X' ⟶ Y')) : (X ⟶[V] Y) ⟶ (X' ⟶[V] Y') where
  app d := ↾fun x ↦
    let x₀ := (X ⟶[V] Y).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x
    let p := (eHomEquiv V).symm (SSet.const x₀)
    (eHomEquiv V (f p)).app d PUnit.unit
  naturality d e i := by
    ext x
    exact (subsingleton_enrichedHom_simplex_of_thin hD X' Y' e).elim _ _

private def thinEnrichFunctor {C D : Type v} [Category.{a} C] [Category.{b} D]
    [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D]
    [Quiver.IsThin D] [ModelCategory D] (hD : IsSimplicialModelCategory.{u} D) (F : C ⥤ D) :
    EnrichedFunctor V C D where
  obj := F.obj
  map X Y := thinHomMap hD (F.map (X := X) (Y := Y))
  map_id X := (subsingleton_map_to_thinHom hD (F.obj X) (F.obj X) (𝟙_ V)).elim _ _
  map_comp X Y Z :=
    (subsingleton_map_to_thinHom hD (F.obj X) (F.obj Z) ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z))).elim _ _

local notation "eU" => ForgetEnrichmentModelTransport.forgetEnrichmentEquiv

private instance thinRestrictedCofModel : ModelCategory (CofibrantObject M) := thinCofibrantModel
private instance thinRestrictedCof : Quiver.IsThin (CofibrantObject M) :=
  fun _ _ ↦ ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

private def thinCofInclusion : EnrichedFunctor V (CofibrantObject M) M where
  obj X := X.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp V X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V X.obj Y.obj Z.obj
    simp

private def thinCofCoreflection (hM : IsSimplicialModelCategory.{u} M) :
    EnrichedFunctor V M (CofibrantObject M) :=
  thinEnrichFunctor (thinCofibrantModel_isSimplicial hM) thinCofibrantCoreflector

set_option backward.isDefEq.respectTransparency false in
private def thinCofEnrichedAdjunction (hM : IsSimplicialModelCategory.{u} M) :
    ObjectPresentation.Adjunction (thinCofInclusion (M := M)) (thinCofCoreflection hM) := by
  let iso (X : CofibrantObject M) (Y : M) :
      (X ⟶[V] (thinCofCoreflection hM).obj Y) ≅ ((thinCofInclusion (M := M)).obj X ⟶[V] Y) :=
    letI := isIso_enrichedHom_cofibrantResolution hM X.obj Y
    asIso (eHomWhiskerLeft V X.obj (CofibrantObject.HoCat.pResolutionObj Y))
  let A := SplitUniverseQuillen.EnrichedAdjunction.ofHomIso (F := thinCofInclusion)
    (G := thinCofCoreflection hM) iso
    (fun X Y Z ↦ (subsingleton_map_to_thinHom hM X.obj Z ((X ⟶[V] Y) ⊗ (Y ⟶[V] (thinCofCoreflection hM).obj Z))).elim _ _)
    (fun X Y Z ↦ (subsingleton_map_to_thinHom hM X.obj Z ((X ⟶[V] (thinCofCoreflection hM).obj Y) ⊗ (Y ⟶[V] Z))).elim _ _)
  exact ⟨A.counit, A.isIso_mate⟩

set_option backward.isDefEq.respectTransparency false in
/-- The first link of the small-carrier chain is the original cofibrant inclusion.
Its enriched left adjoint acts by identity on each original Hom object. -/
theorem thinCofibrantModel_isQuillenEquivalentTo (hM : IsSimplicialModelCategory.{u} M) :
    letI := thinCofibrantModel (M := M)
    (SimplicialModelCat.ofEnrichedOrdinaryModel (CofibrantObject M)
      (thinCofibrantModel_isSimplicial hM)).IsQuillenEquivalentTo
        (SimplicialModelCat.ofEnrichedOrdinaryModel M hM) := by
  let : ModelCategory (CofibrantObject M) := thinCofibrantModel
  let : ModelCategory (U (CofibrantObject M)) :=
    ForgetEnrichmentModelTransport.transportModelToForgetEnrichment _
  let : ModelCategory (U M) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment _
  change ∃ (F : EnrichedFunctor V (CofibrantObject M) M)
    (G : EnrichedFunctor V M (CofibrantObject M)) (adj : F.forget ⊣ G.forget)
    (q : IsQuillenAdjunction adj), Nonempty (ObjectPresentation.Adjunction F G) ∧
      q.leftDerived.IsEquivalence
  let F : EnrichedFunctor V (CofibrantObject M) M := thinCofInclusion
  let G : EnrichedFunctor V M (CofibrantObject M) := thinCofCoreflection hM
  let : Quiver.IsThin (U M) := fun X Y ↦
    ((eU M).functor.map_injective (X := X) (Y := Y)).subsingleton
  let : Quiver.IsThin (U (CofibrantObject M)) := fun X Y ↦
    ((eU (CofibrantObject M)).functor.map_injective (X := X) (Y := Y)).subsingleton
  let adj : F.forget ⊣ G.forget := CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ by
        change (𝟙_ V ⟶ (ForgetEnrichment.to V X).obj ⟶[V] ForgetEnrichment.to V Y) ≃
          (𝟙_ V ⟶ (ForgetEnrichment.to V X) ⟶[V]
            thinCofibrantCoreflector.obj (ForgetEnrichment.to V Y))
        exact (eHomEquiv V).symm.trans ((thinCofibrantCoreflectorAdjunction.homEquiv
          (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).trans (eHomEquiv V))
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }
  have hmap {X Y : U (CofibrantObject M)} (f : X ⟶ Y) :
      (eU M).functor.map (F.forget.map f) = ((eU (CofibrantObject M)).functor.map f).hom :=
    Subsingleton.elim _ _
  have q : IsQuillenAdjunction adj := by
    constructor
    · intro X Y f hf
      change cofibrations M ((eU M).functor.map (F.forget.map f))
      rw [hmap]
      exact hf
    · intro X Y f hf
      change trivialCofibrations M ((eU M).functor.map (F.forget.map f))
      rw [hmap]
      exact hf
  refine ⟨F, G, adj, q, ⟨thinCofEnrichedAdjunction hM⟩, q.left_isEquivalence_iff_criterion.2 ?_⟩
  intro X Y _ _ f
  let Y' := ForgetEnrichment.to V Y
  let f' : (ForgetEnrichment.to V X).obj ⟶ CofibrantObject.HoCat.resolutionObj Y' :=
    ((eU (CofibrantObject M)).functor.map f).hom
  let p : CofibrantObject.HoCat.resolutionObj Y' ⟶ Y' := CofibrantObject.HoCat.pResolutionObj Y'
  let : WeakEquivalence p := by
    change WeakEquivalence (CofibrantObject.HoCat.pResolutionObj Y')
    infer_instance
  have hm : (eU M).functor.map ((adj.homEquiv X Y).symm f) = f' ≫ p :=
    Subsingleton.elim _ _
  rw [weakEquivalence_iff, weakEquivalence_iff]
  change weakEquivalences M f' ↔ weakEquivalences M ((eU M).functor.map ((adj.homEquiv X Y).symm f))
  rw [hm, ← weakEquivalence_iff, ← weakEquivalence_iff]
  exact (weakEquivalence_postcomp_iff (C := M) f' p).symm

end CofibrantEnrichedLink

section FibrantTrivialModel

open MorphismProperty

omit [EnrichedOrdinaryCategory SSet.{u} M] in
/-- In the inherited cofibrant model every object is cofibrant. -/
theorem thinCofibrantModel_isCofibrant (X : CofibrantObject M) :
    letI := thinCofibrantModel (M := M)
    IsCofibrant X := by
  let : ModelCategory (CofibrantObject M) := thinCofibrantModel
  let Z := CofibrantObject.mk (⊥_ M)
  let hZ : IsInitial Z := IsInitial.ofUniqueHom
    (fun Y ↦ CofibrantObject.homMk (initial.to Y.obj)) (fun _ _ ↦ Subsingleton.elim _ _)
  let f : Z ⟶ X := CofibrantObject.homMk (initial.to X.obj)
  exact (isCofibrant_iff_of_isInitial f hZ).2 ⟨(mem_cofibrations (initial.to X.obj))⟩

omit [EnrichedOrdinaryCategory SSet.{u} M] in
private theorem thinCofibration_of_isCofibrant {X Y : M} (f : X ⟶ Y) [IsCofibrant Y] :
    Cofibration f := by
  rw [cofibration_iff, ← llp_eq_of_wfs (cofibrations M) (trivialFibrations M)]
  intro A B p hp
  let : Fibration p := ⟨hp.1⟩
  let : WeakEquivalence p := ⟨hp.2⟩
  refine ⟨fun {a b} _ ↦ ?_⟩
  let sq : CommSq (initial.to A) (initial.to Y) p b := ⟨Subsingleton.elim _ _⟩
  exact CommSq.HasLift.mk' ⟨sq.lift, Subsingleton.elim _ _, sq.fac_right⟩

omit [EnrichedOrdinaryCategory SSet.{u} M] in
private theorem thinFibration_of_isFibrant {X Y : M} (f : X ⟶ Y) [IsFibrant X] :
    Fibration f := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro A B i hi
  let : Cofibration i := ⟨hi.1⟩
  let : WeakEquivalence i := ⟨hi.2⟩
  refine ⟨fun {a b} _ ↦ ?_⟩
  let sq : CommSq a i (terminal.from X) (terminal.from B) := ⟨Subsingleton.elim _ _⟩
  exact CommSq.HasLift.mk' ⟨sq.lift, sq.fac_left, Subsingleton.elim _ _⟩

omit [EnrichedOrdinaryCategory SSet.{u} M] in
private theorem thin_isIso_of_weakEquivalence {X Y : M} (f : X ⟶ Y)
    [IsFibrant X] [IsCofibrant Y] [WeakEquivalence f] : IsIso f := by
  let : Fibration f := thinFibration_of_isFibrant f
  let sq : CommSq (initial.to X) (initial.to Y) f (𝟙 Y) := ⟨Subsingleton.elim _ _⟩
  exact ⟨⟨sq.lift, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The original fibrant full subcategory of a thin model carries the trivial model
structure. When all objects of the original model are cofibrant, its weak equivalences
agree with the restricted original weak equivalences. -/
@[expose, instance_reducible] def thinFibrantTrivialModel
    (M : Type v) [Category.{a} M] [ModelCategory M] [Quiver.IsThin M] :
    ModelCategory (FibrantObject M) := by
  let i := FibrantObject.ι (C := M)
  let : Reflective i := ⟨thinFibrantReflector, thinFibrantReflectorAdjunction⟩
  let : HasFiniteLimits (FibrantObject M) := ⟨fun _ _ _ ↦ hasLimitsOfShape_of_reflective i⟩
  let : HasFiniteColimits (FibrantObject M) := ⟨fun _ _ _ ↦ hasColimitsOfShape_of_reflective i⟩
  exact trivialModelStructure _

omit [EnrichedOrdinaryCategory SSet.{u} M] in
/-- Between the original fibrant objects, the trivial model and the all-cofibrant
thin model have the same weak equivalences. -/
theorem weakEquivalence_thinFibrantTrivialModel_iff (hC : ∀ X : M, IsCofibrant X)
    {X Y : FibrantObject M} (f : X ⟶ Y) :
    letI : CategoryWithWeakEquivalences (FibrantObject M) :=
      (thinFibrantTrivialModel M).categoryWithWeakEquivalences
    WeakEquivalence f ↔ WeakEquivalence f.hom := by
  let : CategoryWithWeakEquivalences (FibrantObject M) :=
    (thinFibrantTrivialModel M).categoryWithWeakEquivalences
  have hh : WeakEquivalence f ↔ IsIso f := weakEquivalence_iff f
  refine hh.trans ?_
  let : IsCofibrant Y.obj := hC Y.obj
  constructor
  · intro hf
    let : IsIso ((FibrantObject.ι (C := M)).map f) := Functor.map_isIso _ _
    exact (inferInstance : WeakEquivalence ((FibrantObject.ι (C := M)).map f))
  · intro hf
    let : IsIso ((FibrantObject.ι (C := M)).map f) := thin_isIso_of_weakEquivalence f.hom
    exact isIso_of_reflects_iso f (FibrantObject.ι (C := M))

omit [Quiver.IsThin M] in
private theorem isFibrant_thinCotensor (T : SimplicialTensorCotensor (C := M))
    (hT : T.IsModelCompatible) (Y : FibrantObject M) (K : SSet.{u}) :
    IsFibrant ((T.cotensor.obj (op K)).obj Y.obj) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let G := T.cotensor.obj (op K)
  let : G.IsRightAdjoint := (T.tensorCotensor.adj K).isRightAdjoint
  have hZ : IsTerminal (G.obj (⊤_ M)) := IsTerminal.isTerminalObj G _ terminalIsTerminal
  let p := terminal.from Y.obj
  apply (isFibrant_iff_of_isTerminal (G.map p) hZ).2
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro U V i hi
  let P := Functor.PushoutObjObj.ofIsInitialRight T.tensor i (initial.to K) initialIsInitial
  have hK : Cofibration (initial.to K) := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have h := T.isModelCompatible_iff_pushoutProductModelAxiom.1 hT
    i (initial.to K) P ⟨hi.1⟩ hK
  have hp : (trivialCofibrations M).rlp p :=
    (trivialCofibrations_rlp M).symm ▸ mem_fibrations p
  exact ((T.tensorCotensor.adj K).hasLiftingProperty_iff i p).1 (hp _ (h.2 (.inl ⟨hi.2⟩)))

private def thinFibrantCotensors (T : SimplicialTensorCotensor (C := M))
    (hT : T.IsModelCompatible) : EnrichedCotensors SSet.{u} (FibrantObject M) where
  cotensor Y K :=
    letI := isFibrant_thinCotensor T hT Y K
    FibrantObject.mk ((T.cotensor.obj (op K)).obj Y.obj)
  counit Y K := T.enrichedCotensors.counit Y.obj K
  represents Y X K L := T.enrichedCotensors.represents Y.obj X.obj K L

set_option backward.isDefEq.respectTransparency false in
private def thinFibrantTensors (hM : IsSimplicialModelCategory.{u} M)
    (T : SimplicialTensorCotensor (C := M)) : EnrichedTensors SSet.{u} (FibrantObject M) where
  tensor X K := thinFibrantReflector.obj (T.enrichedTensors.tensor X.obj K)
  unit X K := T.enrichedTensors.unit X.obj K ≫
    eHomWhiskerLeft SSet.{u} X.obj (FibrantObject.HoCat.iResolutionObj (T.enrichedTensors.tensor X.obj K))
  represents X Y K L := by
    let Z := T.enrichedTensors.tensor X.obj K
    let i : Z ⟶ FibrantObject.HoCat.resolutionObj Z := FibrantObject.HoCat.iResolutionObj Z
    let : IsIso (eHomWhiskerRight SSet.{u} i Y.obj) :=
      isIso_enrichedHom_fibrantResolution hM Z Y.obj
    let e := (Iso.refl L).homCongr (asIso (eHomWhiskerRight SSet.{u} i Y.obj))
    have hb := (T.enrichedTensors.represents X.obj Y.obj K L).comp e.bijective
    convert hb using 1 <;> try rfl
    funext f
    let : Subsingleton ((K ⊗ L) ⟶ (X.obj ⟶[SSet.{u}] Y.obj)) :=
      subsingleton_map_to_thinHom hM X.obj Y.obj (K ⊗ L)
    exact Subsingleton.elim _ _

/-- Fibrant objects in an all-cofibrant thin simplicial model carry the trivial
model with the full original enriched Homs. The simplicial model test comes
from the original pullback comparisons. -/
theorem thinFibrantTrivialModel_isSimplicial (hM : IsSimplicialModelCategory.{u} M)
    (hC : ∀ X : M, IsCofibrant X) :
    letI := thinFibrantTrivialModel M
    IsSimplicialModelCategory.{u} (FibrantObject M) := by
  let : ModelCategory (FibrantObject M) := thinFibrantTrivialModel M
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  have : IsMonoidalModelCategory SSet.{u} := kanQuillen_isMonoidalModelCategory
  have hm := isEnrichedModelCategory_iff_pullbackComparison.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hM)
  obtain ⟨T, hT⟩ := hM
  apply isEnrichedModelCategory_iff_isSimplicialModelCategory.1
  refine isEnrichedModelCategory_iff_pullbackComparison.2
    ⟨⟨thinFibrantTensors ⟨T, hT⟩ T⟩, ⟨thinFibrantCotensors T hT⟩, ?_⟩
  intro X Y U V i p P _ _
  let P' : (eHomFunctor SSet.{u} M).PullbackObjObj i.hom p.hom :=
    ⟨P.pt, P.fst, P.snd, P.isPullback, P.π, P.π_fst, P.π_snd⟩
  let : IsCofibrant Y.obj := hC Y.obj
  obtain ⟨hf, ht⟩ := hm.2.2 i.hom p.hom P'
    (thinCofibration_of_isCofibrant i.hom) (thinFibration_of_isFibrant p.hom)
  exact ⟨hf, fun h ↦ ht (h.imp
    (weakEquivalence_thinFibrantTrivialModel_iff hC i).1
    (weakEquivalence_thinFibrantTrivialModel_iff hC p).1)⟩

section FibrantEnrichedLink

open CombinatorialModelPresentability SplitUniverseQuillen
set_option hygiene false in
local notation "V" => SSet.{u}
local notation "U" => ForgetEnrichment V
local notation "eU" => ForgetEnrichmentModelTransport.forgetEnrichmentEquiv

private instance thinRestrictedFib : Quiver.IsThin (FibrantObject M) :=
  fun _ _ ↦ ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

private def thinFibInclusion : EnrichedFunctor V (FibrantObject M) M where
  obj X := X.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp V X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V X.obj Y.obj Z.obj
    simp

private def thinFibReflection (hM : IsSimplicialModelCategory.{u} M) (hC : ∀ X : M, IsCofibrant X) :
    EnrichedFunctor V M (FibrantObject M) :=
  letI := thinFibrantTrivialModel M
  thinEnrichFunctor (thinFibrantTrivialModel_isSimplicial hM hC) thinFibrantReflector

set_option backward.isDefEq.respectTransparency false in
private def thinFibEnrichedAdjunction (hM : IsSimplicialModelCategory.{u} M)
    (hC : ∀ X : M, IsCofibrant X) :
    ObjectPresentation.Adjunction (thinFibReflection hM hC) (thinFibInclusion (M := M)) := by
  let F := thinFibReflection hM hC
  let G : EnrichedFunctor V (FibrantObject M) M := thinFibInclusion
  let iso (X : M) (Y : FibrantObject M) :
      (X ⟶[V] G.obj Y) ≅ (F.obj X ⟶[V] Y) :=
    letI := isIso_enrichedHom_fibrantResolution hM X Y.obj
    (asIso (eHomWhiskerRight V (FibrantObject.HoCat.iResolutionObj X) Y.obj)).symm
  let : ModelCategory (FibrantObject M) := thinFibrantTrivialModel M
  let hF := thinFibrantTrivialModel_isSimplicial hM hC
  let A := SplitUniverseQuillen.EnrichedAdjunction.ofHomIso (F := F) (G := G) iso
    (fun X Y Z ↦ (subsingleton_map_to_thinHom hF (F.obj X) Z
      ((X ⟶[V] Y) ⊗ (Y ⟶[V] G.obj Z))).elim _ _)
    (fun X Y Z ↦ (subsingleton_map_to_thinHom hF (F.obj X) Z
      ((X ⟶[V] G.obj Y) ⊗ (Y ⟶[V] Z))).elim _ _)
  exact ⟨A.counit, A.isIso_mate⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a thin simplicial model with all objects cofibrant, the actual fibrant
reflector is a simplicial Quillen equivalence to the trivial model on its fibrant
objects, with the original enriched inclusion as right adjoint. -/
theorem thinFibrantTrivialModel_isQuillenEquivalentTo (hM : IsSimplicialModelCategory.{u} M)
    (hC : ∀ X : M, IsCofibrant X) :
    letI := thinFibrantTrivialModel M
    (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).IsQuillenEquivalentTo
      (SimplicialModelCat.ofEnrichedOrdinaryModel (FibrantObject M)
        (thinFibrantTrivialModel_isSimplicial hM hC)) := by
  let : ModelCategory (FibrantObject M) := thinFibrantTrivialModel M
  let : ModelCategory (U (FibrantObject M)) :=
    ForgetEnrichmentModelTransport.transportModelToForgetEnrichment _
  let : ModelCategory (U M) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment _
  change ∃ (F : EnrichedFunctor V M (FibrantObject M))
    (G : EnrichedFunctor V (FibrantObject M) M) (adj : F.forget ⊣ G.forget)
    (q : IsQuillenAdjunction adj), Nonempty (ObjectPresentation.Adjunction F G) ∧
      q.leftDerived.IsEquivalence
  let F : EnrichedFunctor V M (FibrantObject M) := thinFibReflection hM hC
  let G : EnrichedFunctor V (FibrantObject M) M := thinFibInclusion
  let : Quiver.IsThin (U M) := fun X Y ↦
    ((eU M).functor.map_injective (X := X) (Y := Y)).subsingleton
  let : Quiver.IsThin (U (FibrantObject M)) := fun X Y ↦
    ((eU (FibrantObject M)).functor.map_injective (X := X) (Y := Y)).subsingleton
  let adj : F.forget ⊣ G.forget := CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ by
        change (𝟙_ V ⟶ thinFibrantReflector.obj (ForgetEnrichment.to V X) ⟶[V]
          ForgetEnrichment.to V Y) ≃ (𝟙_ V ⟶ ForgetEnrichment.to V X ⟶[V]
            (ForgetEnrichment.to V Y).obj)
        exact (eHomEquiv V).symm.trans ((thinFibrantReflectorAdjunction.homEquiv
          (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).trans (eHomEquiv V))
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }
  have hw {X Y : U (FibrantObject M)} (f : X ⟶ Y) :
      weakEquivalences (U (FibrantObject M)) f ↔
        WeakEquivalence ((eU (FibrantObject M)).functor.map f).hom := by
    let : CategoryWithWeakEquivalences (FibrantObject M) :=
      (thinFibrantTrivialModel M).categoryWithWeakEquivalences
    let g := (eU (FibrantObject M)).functor.map f
    change weakEquivalences (FibrantObject M) g ↔ WeakEquivalence g.hom
    exact (weakEquivalence_iff g).symm.trans (weakEquivalence_thinFibrantTrivialModel_iff hC g)
  have q : IsQuillenAdjunction adj := by
    constructor
    · intro X Y f _
      change cofibrations (FibrantObject M) ((eU (FibrantObject M)).functor.map (F.forget.map f))
      trivial
    · intro X Y f hf
      refine ⟨?_, (hw _).2 ?_⟩
      · change cofibrations (FibrantObject M) ((eU (FibrantObject M)).functor.map (F.forget.map f))
        trivial
      · have hmap : ((eU (FibrantObject M)).functor.map (F.forget.map f)).hom =
            FibrantObject.HoCat.resolutionMap ((eU M).functor.map f) := Subsingleton.elim _ _
        rw [hmap, FibrantObject.HoCat.weakEquivalence_resolutionMap_iff]
        exact (weakEquivalence_iff _).2 hf.2
  refine ⟨F, G, adj, q, ⟨thinFibEnrichedAdjunction hM hC⟩, q.left_isEquivalence_iff_criterion.2 ?_⟩
  intro X Y _ _ f
  let X' := ForgetEnrichment.to V X
  let Y' := (ForgetEnrichment.to V Y).obj
  let i : X' ⟶ FibrantObject.HoCat.resolutionObj X' := FibrantObject.HoCat.iResolutionObj X'
  let : WeakEquivalence i := by
    change WeakEquivalence (FibrantObject.HoCat.iResolutionObj X')
    infer_instance
  let p : FibrantObject.HoCat.resolutionObj X' ⟶ Y' :=
    ((eU (FibrantObject M)).functor.map ((adj.homEquiv X Y).symm f)).hom
  have hf : (eU M).functor.map f = i ≫ p := Subsingleton.elim _ _
  rw [weakEquivalence_iff f, weakEquivalence_iff ((adj.homEquiv X Y).symm f), hw]
  change weakEquivalences M ((eU M).functor.map f) ↔ WeakEquivalence p
  rw [hf, ← weakEquivalence_iff]
  exact weakEquivalence_precomp_iff i p

end FibrantEnrichedLink

end FibrantTrivialModel

end ThinReplacement

section ThinTrivialComparison

open CombinatorialModelPresentability SplitUniverseQuillen MorphismProperty
set_option hygiene false in
local notation "V" => SSet.{u}
local notation "U" => ForgetEnrichment V
local notation "eU" => ForgetEnrichmentModelTransport.forgetEnrichmentEquiv

variable {C D : Type v} [Category.{a} C] [Category.{b} D]
  [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D]
  [ModelCategory C] [ModelCategory D] [Quiver.IsThin C] [Quiver.IsThin D]

set_option backward.isDefEq.respectTransparency false in
private theorem thinTrivialModel_isQuillenEquivalentTo
    (hC : IsSimplicialModelCategory.{u} C) (hD : IsSimplicialModelCategory.{u} D)
    (hcofD : cofibrations D = ⊤)
    (hwC : weakEquivalences C = isomorphisms C) (hwD : weakEquivalences D = isomorphisms D)
    (e : C ≌ D) :
    (SimplicialModelCat.ofEnrichedOrdinaryModel C hC).IsQuillenEquivalentTo
      (SimplicialModelCat.ofEnrichedOrdinaryModel D hD) := by
  let : ModelCategory (U C) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
  let : ModelCategory (U D) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment D
  change ∃ (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) (adj : F.forget ⊣ G.forget)
    (q : IsQuillenAdjunction adj), Nonempty (ObjectPresentation.Adjunction F G) ∧
      q.leftDerived.IsEquivalence
  let F : EnrichedFunctor V C D := thinEnrichFunctor hD e.functor
  let G : EnrichedFunctor V D C := thinEnrichFunctor hC e.inverse
  let : Quiver.IsThin (U C) := fun X Y ↦
    ((eU C).functor.map_injective (X := X) (Y := Y)).subsingleton
  let : Quiver.IsThin (U D) := fun X Y ↦
    ((eU D).functor.map_injective (X := X) (Y := Y)).subsingleton
  let adj : F.forget ⊣ G.forget := CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ by
        change (𝟙_ V ⟶ e.functor.obj (ForgetEnrichment.to V X) ⟶[V] ForgetEnrichment.to V Y) ≃
          (𝟙_ V ⟶ ForgetEnrichment.to V X ⟶[V] e.inverse.obj (ForgetEnrichment.to V Y))
        exact (eHomEquiv V).symm.trans ((e.toAdjunction.homEquiv
          (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).trans (eHomEquiv V))
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }
  let homIso (X : C) (Y : D) : (X ⟶[V] G.obj Y) ≅ (F.obj X ⟶[V] Y) :=
    { hom := thinHomMap hD (e.toAdjunction.homEquiv X Y).symm
      inv := thinHomMap hC (e.toAdjunction.homEquiv X Y)
      hom_inv_id := (subsingleton_map_to_thinHom hC X (G.obj Y) (X ⟶[V] G.obj Y)).elim _ _
      inv_hom_id := (subsingleton_map_to_thinHom hD (F.obj X) Y (F.obj X ⟶[V] Y)).elim _ _ }
  let A := SplitUniverseQuillen.EnrichedAdjunction.ofHomIso (F := F) (G := G) homIso
    (fun X Y Z ↦ (subsingleton_map_to_thinHom hD (F.obj X) Z
      ((X ⟶[V] Y) ⊗ (Y ⟶[V] G.obj Z))).elim _ _)
    (fun X Y Z ↦ (subsingleton_map_to_thinHom hD (F.obj X) Z
      ((X ⟶[V] G.obj Y) ⊗ (Y ⟶[V] Z))).elim _ _)
  have q : IsQuillenAdjunction adj := by
    have hc {X Y : U D} (f : X ⟶ Y) : cofibrations (U D) f := by
      change cofibrations D ((eU D).functor.map f)
      rw [hcofD]
      trivial
    refine ⟨fun _ _ f _ ↦ hc _, fun _ _ f hf ↦ ⟨hc _, ?_⟩⟩
    change weakEquivalences D ((eU D).functor.map (F.forget.map f))
    have hmap : (eU D).functor.map (F.forget.map f) = e.functor.map ((eU C).functor.map f) :=
      Subsingleton.elim _ _
    rw [hmap, hwD]
    have hf' : weakEquivalences C ((eU C).functor.map f) := hf.2
    rw [hwC] at hf'
    exact e.functor.map_isIso _
  refine ⟨F, G, adj, q, ⟨⟨A.counit, A.isIso_mate⟩⟩, q.left_isEquivalence_iff_criterion.2 ?_⟩
  intro X Y _ _ f
  rw [weakEquivalence_iff f, weakEquivalence_iff ((adj.homEquiv X Y).symm f)]
  change weakEquivalences C ((eU C).functor.map f) ↔
    weakEquivalences D ((eU D).functor.map ((adj.homEquiv X Y).symm f))
  have hh : (eU D).functor.map ((adj.homEquiv X Y).symm f) =
      e.functor.map ((eU C).functor.map f) ≫ e.counitIso.hom.app (ForgetEnrichment.to V Y) :=
    Subsingleton.elim _ _
  rw [hh, hwC, hwD]
  change IsIso ((eU C).functor.map f) ↔
    IsIso (e.functor.map ((eU C).functor.map f) ≫ e.counitIso.hom.app (ForgetEnrichment.to V Y))
  rw [isIso_comp_right_iff]
  exact ⟨fun _ ↦ e.functor.map_isIso _, fun _ ↦ isIso_of_reflects_iso _ e.functor⟩

private def thinTrivialModel_localizationEquiv
    (hW : weakEquivalences C = isomorphisms C) :
    letI := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
    (weakEquivalences (U C)).Localization ≌ C := by
  let : ModelCategory (U C) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
  let W := weakEquivalences (U C)
  let e := eU C
  have hle : W ≤ isomorphisms (U C) := by
    intro X Y f hf
    change weakEquivalences C (e.functor.map f) at hf
    rw [hW] at hf
    exact isIso_of_reflects_iso f e.functor
  let : (𝟭 (U C)).IsLocalization W := Functor.IsLocalization.for_id W hle
  exact (Localization.equivalenceFromModel (𝟭 (U C)) W).trans e

open ObjectPresentation (bifibrantNerveToLocalization)
open LeanFormalizations.Quasicategories

private def smallChainTargetLocalizationEquiv (A B : SimplicialModelCat.{u, v})
    {e : A.bifibrantNerve ⟶ B.bifibrantNerve} (he : categoricalEquivalences e) :
    (weakEquivalences (U A.carrier)).Localization ≌ (weakEquivalences (U B.carrier)).Localization := by
  let kA := bifibrantNerveToLocalization A.isSimplicial
  let kB := bifibrantNerveToLocalization B.isSimplicial
  let : (mapHomotopyCategory e).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  exact kA.asEquivalence.symm.trans ((mapHomotopyCategory e).asEquivalence.trans kB.asEquivalence)

private theorem nonempty_localizationEquiv_of_quillenLink (A B : SimplicialModelCat.{u, v})
    (h : A.IsQuillenEquivalentTo B) :
    Nonempty ((weakEquivalences (U A.carrier)).Localization ≌
      (weakEquivalences (U B.carrier)).Localization) := by
  obtain ⟨F, G, adj, q, _, hq⟩ := h
  exact ⟨q.leftDerived.asEquivalence⟩


set_option backward.isDefEq.respectTransparency false in
/-- In thin simplicial models the original cofibrant and fibrant replacements
lead to trivial simplicial models inside the same object universe. The
comparison between the trivial models is induced by the given equivalence
of the original bifibrant nerves. -/
theorem exists_categoricalEquivalence_iff_isJoinedTo_of_thin
    (hC : IsSimplicialModelCategory.{u} C) (hD : IsSimplicialModelCategory.{u} D) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel C hC
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel D hD
    (∃ e : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences e) ↔ A.IsJoinedTo B := by
  dsimp only
  refine ⟨?_, SimplicialModelCat.IsJoinedTo.exists_categoricalEquivalence⟩
  rintro ⟨e, he⟩
  let : ModelCategory (CofibrantObject C) := thinCofibrantModel
  let : ModelCategory (CofibrantObject D) := thinCofibrantModel
  let RC := FibrantObject (CofibrantObject C)
  let RD := FibrantObject (CofibrantObject D)
  let : ModelCategory RC := thinFibrantTrivialModel _
  let : ModelCategory RD := thinFibrantTrivialModel _
  let RCcof := thinCofibrantModel_isCofibrant (M := C)
  let RDcof := thinCofibrantModel_isCofibrant (M := D)
  let hRC := thinFibrantTrivialModel_isSimplicial (thinCofibrantModel_isSimplicial hC) RCcof
  let hRD := thinFibrantTrivialModel_isSimplicial (thinCofibrantModel_isSimplicial hD) RDcof
  let A := SimplicialModelCat.ofEnrichedOrdinaryModel C hC
  let B := SimplicialModelCat.ofEnrichedOrdinaryModel D hD
  let A₁ := SimplicialModelCat.ofEnrichedOrdinaryModel (CofibrantObject C)
    (thinCofibrantModel_isSimplicial hC)
  let B₁ := SimplicialModelCat.ofEnrichedOrdinaryModel (CofibrantObject D)
    (thinCofibrantModel_isSimplicial hD)
  let A₂ := SimplicialModelCat.ofEnrichedOrdinaryModel RC hRC
  let B₂ := SimplicialModelCat.ofEnrichedOrdinaryModel RD hRD
  have hA₁ : A₁.IsQuillenEquivalentTo A := thinCofibrantModel_isQuillenEquivalentTo hC
  have hB₁ : B₁.IsQuillenEquivalentTo B := thinCofibrantModel_isQuillenEquivalentTo hD
  have hA₂ : A₁.IsQuillenEquivalentTo A₂ :=
    thinFibrantTrivialModel_isQuillenEquivalentTo (thinCofibrantModel_isSimplicial hC) RCcof
  have hB₂ : B₁.IsQuillenEquivalentTo B₂ :=
    thinFibrantTrivialModel_isQuillenEquivalentTo (thinCofibrantModel_isSimplicial hD) RDcof
  obtain ⟨eA₁⟩ := nonempty_localizationEquiv_of_quillenLink A₁ A hA₁
  obtain ⟨eB₁⟩ := nonempty_localizationEquiv_of_quillenLink B₁ B hB₁
  obtain ⟨eA₂⟩ := nonempty_localizationEquiv_of_quillenLink A₁ A₂ hA₂
  obtain ⟨eB₂⟩ := nonempty_localizationEquiv_of_quillenLink B₁ B₂ hB₂
  let eAB := smallChainTargetLocalizationEquiv A B he
  have hWC : (thinFibrantTrivialModel (CofibrantObject C)).categoryWithWeakEquivalences.weakEquivalences =
      isomorphisms RC := rfl
  have hWD : (thinFibrantTrivialModel (CofibrantObject D)).categoryWithWeakEquivalences.weakEquivalences =
      isomorphisms RD := rfl
  let eRC := thinTrivialModel_localizationEquiv hWC
  let eRD := thinTrivialModel_localizationEquiv hWD
  let eMiddle : RC ≌ RD :=
    (eRC.symm.trans eA₂.symm).trans (eA₁.trans (eAB.trans
      (eB₁.symm.trans (eB₂.trans eRD))))
  have hMiddle : A₂.IsQuillenEquivalentTo B₂ :=
    thinTrivialModel_isQuillenEquivalentTo hRC hRD rfl hWC hWD eMiddle
  exact .trans A A₂ B
    (.trans A A₁ A₂ (.symm A₁ A hA₁.isJoinedTo) hA₂.isJoinedTo)
    (.trans A₂ B₂ B hMiddle.isJoinedTo
      (.trans B₂ B₁ B (.symm B₁ B₂ hB₂.isJoinedTo) hB₁.isJoinedTo))

omit [Quiver.IsThin C] [Quiver.IsThin D] in
/-- **HTT Remark A.3.7.7 at shared small object size.** For two combinatorial
simplicial models with objects small in the enrichment universe, the
simplicial Quillen chain uses their original object universe. -/
theorem exists_categoricalEquivalence_iff_isJoinedTo_of_combinatorial_small
    [Small.{u} C] [Small.{u} D]
    (hC : IsSimplicialModelCategory.{u} C) (hD : IsSimplicialModelCategory.{u} D)
    (hCombC : IsCombinatorialModelCategory.{u} C) (hCombD : IsCombinatorialModelCategory.{u} D) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel C hC
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel D hD
    (∃ e : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences e) ↔ A.IsJoinedTo B := by
  let : Quiver.IsThin C := isThin_of_small_combinatorialSimplicial hCombC
  let : Quiver.IsThin D := isThin_of_small_combinatorialSimplicial hCombD
  exact exists_categoricalEquivalence_iff_isJoinedTo_of_thin hC hD

end ThinTrivialComparison


/-- Constant enriched presheaves on a nonempty site already distinguish all `u`-small
cardinalities. Consequently the full presheaf category has no `u`-small skeleton. This
applies to the underlying carrier of any left Bousfield localization of the projective model. -/
theorem not_small_skeleton_enrichedPresheaf
    (C : Type v) [EnrichedCategory SSet.{u} C] (c : C) :
    ¬ Small.{u} (Skeleton (EnrichedPresheaf SSet.{u} C)) := by
  classical
  let P (κ : Cardinal.{u}) : EnrichedPresheaf SSet.{u} C :=
    EnrichedFunctorCategory.of (LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u} Cᵒᵖ
      ((Functor.const SimplexCategoryᵒᵖ).obj κ.out))
  let f (κ : Cardinal.{u}) : Skeleton (EnrichedPresheaf SSet.{u} C) := toSkeleton (P κ)
  have hf : Function.Injective f := by
    intro κ μ h
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 h
    let E := (evaluation (V := SSet.{u}) (A := SSet.{u}) (op c)) ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
    let i : κ.out ≅ μ.out := E.mapIso e
    exact (Cardinal.mk_out κ).symm.trans ((Cardinal.mk_congr i.toEquiv).trans (Cardinal.mk_out μ))
  exact fun h ↦ not_small_cardinal.{u, u} (small_of_injective hf)

end
end HigherToposTheory.ProjectiveYoneda
