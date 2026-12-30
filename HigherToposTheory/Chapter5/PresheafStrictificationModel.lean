module

public import HigherToposTheory.Chapter5.PresheafRightFibrationModel
public import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import all Mathlib.CategoryTheory.Functor.FunctorHom
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The map `f` of HTT Proposition 5.1.1.1

[HTT Proposition 5.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=334)
(April 9, 2017, printed p. 316) obtains `f : P''(φ) ⟶ P(S)` from HTT Proposition
4.2.4.4. The printed form of 4.2.4.4 fails for arbitrary chunks
([Hub erratum #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400)).
Its corrected form,
`StrictSimplicialDiagrams.projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient`,
covers the whole Kan–Quillen ambient, whose fibrant-cofibrant objects are the
Kan complexes used in §5.1.1.

* The index is the enriched opposite `Bᵒᵖ`. Enriched functors `Bᵒᵖ ⟶ SSet` are the
  simplicial presheaves on `B` (`simplicialPresheafDiagramEquiv`).
* The coherent realization of `Sᵒᵖ` is the enriched opposite of `C[S]`
  (`NativeCoherentOpposite.coherentRealizationOpIso`), so `φ : C[S] ⟶ B` gives
  `opRealizationMap φ : C[Sᵒᵖ] ⟶ Bᵒᵖ`. It is a Bergner weak equivalence when `φ`
  is an equivalence of simplicial categories (`opRealizationMap_bergner`).
* `presheafRestrictionNerveMap φ` is the literal restriction along
  `opRealizationMap φ` from the coherent nerve of projectively fibrant-cofibrant
  strict diagrams to `P(S) = Fun(Sᵒᵖ, 𝒮)`. It is a categorical equivalence
  (`presheafRestrictionNerveMap_isCategoricalEquivalence`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.JoyalBergner
open LeanFormalizations.Quasicategories (SimplicialComponents.ComponentCategory
  SimplicialComponents.componentFunctor SimplicialComponents.of SimplicialComponents.homMk
  SimplicialComponents.homMk_surjective SimplicialComponents.homMk_comp
  SimplicialComponents.homMk_id)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.PresheafModels

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

/-! ### Components of the enriched opposite -/

section Components

variable {D : SmallSimplicialCategory.{u}}

/-- An isomorphism of components in `D` gives one in the enriched opposite `Dᵒᵖ`. -/
theorem componentOpIso {x y : D} (e : SimplicialComponents.of.{u} x ≅ SimplicialComponents.of.{u} y) :
    Nonempty (SimplicialComponents.of.{u} (C := O D) (op x) ≅
      SimplicialComponents.of.{u} (C := O D) (op y)) := by
  obtain ⟨f, hf⟩ := SimplicialComponents.homMk_surjective x y e.hom
  obtain ⟨g, hg⟩ := SimplicialComponents.homMk_surjective y x e.inv
  refine ⟨⟨SimplicialComponents.homMk (C := O D) (x := op x) (y := op y) g,
    SimplicialComponents.homMk (C := O D) (x := op y) (y := op x) f, ?_, ?_⟩⟩
  · rw [SimplicialComponents.homMk_comp, ← SimplicialComponents.homMk_id]
    have h := e.hom_inv_id
    rw [← hf, ← hg, SimplicialComponents.homMk_comp, ← SimplicialComponents.homMk_id] at h
    rw [eComp_op_eq]
    exact h
  · rw [SimplicialComponents.homMk_comp, ← SimplicialComponents.homMk_id]
    have h := e.inv_hom_id
    rw [← hf, ← hg, SimplicialComponents.homMk_comp, ← SimplicialComponents.homMk_id] at h
    rw [eComp_op_eq]
    exact h

/-- The enriched opposite of a Bergner weak equivalence is a Bergner weak equivalence. -/
theorem bergnerWeakEquivalences_opHom {C : SmallSimplicialCategory.{u}} {F : C ⟶ D}
    (hF : bergnerWeakEquivalences F) : bergnerWeakEquivalences (opHom F) := by
  refine ⟨fun x y ↦ hF.1 y.unop x.unop, ⟨fun d ↦ ?_⟩⟩
  obtain ⟨c, ⟨e⟩⟩ := hF.2.mem_essImage (SimplicialComponents.of d.unop)
  exact ⟨SimplicialComponents.of (op c), componentOpIso e⟩

end Components

/-! ### Kan–Quillen fibrant-cofibrant objects and `𝒮` -/

section Spaces

/-- The standard simplicial enrichment of `SSet` and its Cartesian closed
self-enrichment have the same composition. -/
theorem sSetEnrichment_comp (x y z : SSet.{u}) :
    @eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory x y z =
      MonoidalClosed.comp x y z := by
  apply uncurry_injective
  rw [MonoidalClosed.comp_eq, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, a, b⟩
  change (FunctorToTypes.functorHomEquiv x _ z
    (@eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory
      x y z)).app d (t, (a,b)) = (MonoidalClosed.compTranspose x y z).app d (t, (a,b))
  rw [FunctorToTypes.functorHomEquiv_apply_app, MonoidalClosed.compTranspose_eq]
  rfl

/-- The full simplicial subcategory of fibrant-cofibrant objects of the Kan–Quillen
model, for the Cartesian self-enrichment of `SSet`. -/
def KanQuillenBifibrant : Type (u + 1) :=
  (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory

/-- The simplicial enrichment of `KanQuillenBifibrant` used by the corrected HTT 4.2.4.4. -/
@[instance_reducible]
instance kanQuillenBifibrantEnrichment : EnrichedCategory SSet.{u} KanQuillenBifibrant.{u} :=
  open scoped SimplicialSelfEnrichment in
  inferInstanceAs (EnrichedCategory SSet.{u} (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory)

/-- The underlying simplicial set of an object of `KanQuillenBifibrant`. -/
abbrev KanQuillenBifibrant.obj (X : KanQuillenBifibrant.{u}) : SSet.{u} :=
  ObjectProperty.FullSubcategory.obj (P := bifibrantObjects (⊤ : ObjectProperty SSet.{u})) X

theorem KanQuillenBifibrant.isFibrant (X : KanQuillenBifibrant.{u}) : IsFibrant X.obj :=
  (ObjectProperty.FullSubcategory.property (P := bifibrantObjects (⊤ : ObjectProperty SSet.{u})) X).2.2

/-- A Kan complex as an object of `KanQuillenBifibrant`. -/
def KanQuillenBifibrant.mk (X : SSet.{u}) (hX : X.KanComplex) : KanQuillenBifibrant.{u} :=
  (⟨X, trivial, (isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
    (isFibrant_iff _).2 hX⟩ : (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory)

variable {J : Type*} [EnrichedCategory SSet.{u} J]

/-- A family of fibrant-cofibrant Kan–Quillen objects is a family of Kan complexes,
with the same simplicial maps on mapping spaces. -/
def bifibrantFamilyToKan
    (σ : EnrichedFunctor SSet.{u} J KanQuillenBifibrant.{u}) :
    EnrichedFunctor SSet.{u} J KanCat.{u} where
  obj x := ⟨(σ.obj x).obj, (isFibrant_iff _).1 (σ.obj x).isFibrant⟩
  map x y := σ.map x y
  map_id x := σ.map_id x
  map_comp x y z := by
    refine (σ.map_comp x y z).trans ?_
    congr 1
    exact (sSetEnrichment_comp _ _ _).symm

/-- A family of Kan complexes is a family of fibrant-cofibrant Kan–Quillen objects. -/
def kanFamilyToBifibrant (σ : EnrichedFunctor SSet.{u} J KanCat.{u}) :
    EnrichedFunctor SSet.{u} J KanQuillenBifibrant.{u} where
  obj x := KanQuillenBifibrant.mk (σ.obj x).obj (σ.obj x).property
  map x y := σ.map x y
  map_id x := σ.map_id x
  map_comp x y z := by
    refine (σ.map_comp x y z).trans ?_
    congr 1
    exact sSetEnrichment_comp _ _ _

/-- The coherent nerve of the Kan–Quillen fibrant-cofibrant objects is the
∞-category `𝒮` of spaces. -/
def bifibrantNerveSpacesIso :
    enrichedNerve KanQuillenBifibrant.{u} ≅ spaces.{u} where
  hom :=
    { app _ := ↾fun σ ↦ bifibrantFamilyToKan σ
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun σ ↦ kanFamilyToBifibrant σ
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n σ
    exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ by simp; rfl
  inv_hom_id := by
    ext n σ
    exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ by simp; rfl

end Spaces

/-! ### The restriction map `f` -/

section Restriction

open scoped SimplicialSelfEnrichment

local instance : IsLocallyPresentable.{u} SSet.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

local instance : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _

local instance : IsSmall.{u} SSet.modelCategoryQuillen.J.{u} := by
  let : Small.{u} ℕ := small_lift.{0,0,u} _
  let (n : ℕ) : Small.{u} (Fin (n + 2)) := small_lift.{0,0,u} _
  unfold SSet.modelCategoryQuillen.J
  infer_instance

theorem kanQuillen_I_rlp : SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]

theorem kanQuillen_J_rlp : SSet.modelCategoryQuillen.J.{u}.rlp = fibrations SSet.{u} :=
  SSet.modelCategoryQuillen.fibrations_eq.symm

variable (B : SmallSimplicialCategory.{u})

/-- The projective Kan–Quillen model on strict enriched diagrams `Bᵒᵖ ⟶ SSet`,
that is on simplicial presheaves on `B`, with the pointwise simplicial tensor. -/
def strictPresheafModel : ProjectiveModel (O B) simplicialEnrichedTensors.{u} :=
  projectiveModel (O B) simplicialEnrichedTensors simplicialEnrichedCotensors
    simplicialEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
    kanQuillen_I_rlp kanQuillen_J_rlp

variable {S : SSet.{u}} {B} (φ : coherentRealization.obj S ⟶ B)

/-- The map `C[Sᵒᵖ] ≅ C[S]ᵒᵖ ⟶ Bᵒᵖ` induced by `φ : C[S] ⟶ B`. -/
def opRealizationMap : coherentRealization.obj S.op ⟶ O B :=
  (coherentRealizationOpIso.app S).hom ≫ opHom φ

/-- If `φ` is an equivalence of simplicial categories, the opposite realization map
is a Bergner weak equivalence. -/
theorem opRealizationMap_bergner (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    bergnerWeakEquivalences (opRealizationMap φ) := by
  obtain ⟨M, -, -, hW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := M
  rw [← hW]
  refine (weakEquivalences _).comp_mem _ _ ((weakEquivalences _).of_isIso _) ?_
  rw [hW]
  exact bergnerWeakEquivalences_opHom ((bergnerWeakEquivalences_iff φ).2 hφ)

/-- **The map `f : P''(φ) ⟶ P(S)` of HTT Proposition 5.1.1.1.** It is the literal
restriction along `C[Sᵒᵖ] ≅ C[S]ᵒᵖ ⟶ Bᵒᵖ` from the coherent nerve of the projectively
fibrant-cofibrant simplicial presheaves on `B` to the functor simplicial set from
`Sᵒᵖ` to the coherent nerve of the Kan complexes (HTT Proposition 4.2.4.4). -/
def presheafRestrictionNerveMap :
    letI := (strictPresheafModel B).model
    enrichedNerve (bifibrantDiagrams (O B) (⊤ : ObjectProperty SSet.{u})).FullSubcategory ⟶
      functorSimplicialSet (SSet.uliftFunctor.{u + 1, u}.obj S.op)
        (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) :=
  projectiveBifibrantRestriction (O B) simplicialEnrichedTensors simplicialEnrichedCotensors
    (strictPresheafModel B) ⊤ (opRealizationMap φ)

/-- **HTT Proposition 5.1.1.1, the map `f`.** If `φ : C[S] ⟶ B` is an equivalence of
simplicial categories, then the restriction `f : P''(φ) ⟶ P(S)` is a categorical
equivalence. This is the corrected HTT Proposition 4.2.4.4 for the whole Kan–Quillen
ambient, at the Bergner model structure. -/
theorem presheafRestrictionNerveMap_isCategoricalEquivalence
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    SimplicialMap.IsCategoricalEquivalence (presheafRestrictionNerveMap φ) := by
  obtain ⟨M, -, hC, hW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := M
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient (O B)
    simplicialEnrichedTensors simplicialEnrichedCotensors simplicialEnrichedTensors_isModelCompatible
    (strictPresheafModel B) SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
    kanQuillen_I_rlp kanQuillen_J_rlp hC hW (opRealizationMap φ) (opRealizationMap_bergner φ hφ)

/-- **The map `f : P''(φ) ⟶ P(S)` of HTT Proposition 5.1.1.1, with target `presheaves S`.**
It is `presheafRestrictionNerveMap φ` followed by the identification of the
fibrant-cofibrant Kan–Quillen objects with `𝒮`. -/
def presheafStrictificationMap :
    letI := (strictPresheafModel B).model
    enrichedNerve (bifibrantDiagrams (O B) (⊤ : ObjectProperty SSet.{u})).FullSubcategory ⟶
      presheaves S :=
  presheafRestrictionNerveMap φ ≫ (ihom _).map bifibrantNerveSpacesIso.hom

/-- **HTT Proposition 5.1.1.1, the map `f`.** If `φ : C[S] ⟶ B` is an equivalence of
simplicial categories, then `f : P''(φ) ⟶ P(S)` is a categorical equivalence. -/
theorem presheafStrictificationMap_isCategoricalEquivalence
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    SimplicialMap.IsCategoricalEquivalence (presheafStrictificationMap φ) :=
  (presheafRestrictionNerveMap_isCategoricalEquivalence φ hφ).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- **HTT Proposition 5.1.1.1, both maps.** If `φ : C[S] ⟶ B` is an equivalence of
simplicial categories, then `f : P''(φ) ⟶ P(S)` (restriction along `φ`, on strict
diagrams `Bᵒᵖ ⟶ SSet`) and `g : P''(φ) ⟶ P'(S)` (unstraightening, on
`SimplicialPresheafDiagram B`) are categorical equivalences. The two sources are
the coherent nerves of the projectively fibrant-cofibrant simplicial presheaves on
`B` in the strict-diagram and the presheaf-diagram models. -/
theorem presheafModels_equivalences (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    SimplicialMap.IsCategoricalEquivalence (presheafStrictificationMap φ) ∧
      SimplicialMap.IsCategoricalEquivalence (presheafToRightFibrationNerveMap φ) :=
  ⟨presheafStrictificationMap_isCategoricalEquivalence φ hφ,
    presheafToRightFibrationNerveMap_isCategoricalEquivalence φ hφ⟩

end Restriction

end

end HigherToposTheory.PresheafModels
