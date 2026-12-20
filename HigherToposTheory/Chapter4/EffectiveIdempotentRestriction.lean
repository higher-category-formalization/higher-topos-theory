module

public import HigherToposTheory.Chapter4.RetractInnerAnodyne
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import all HigherToposTheory.Chapter4.StrongRetractionColimit
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Restriction to effective idempotents

[HTT Corollary 4.4.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=326)
(April 9, 2017, printed p. 308). Apply the pointwise Kan extension restriction
theorem over the terminal simplicial set. The comma cones for the full
subcategory on `X` identify with the cones of Proposition 4.4.5.12. The
projection of a strict section over the terminal base identifies its entire
simplicial family with an ordinary family of functors. Under this comparison
the comma-colimit locus is the full subcategory of strictly extendible
idempotents, and the restriction is the ordinary precomposition map.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (Idem sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- An idempotent is effective when it extends strictly to the walking retract. -/
@[expose]
def Idempotent.IsEffective {C : SSet.{u}} (F : Idempotent C) : Prop :=
  ∃ G : StrongRetractionDiagram C, idemToIdemPlus ≫ G = F

/-- A quasicategory is idempotent complete when every coherent idempotent extends. -/
@[expose]
def IsIdempotentComplete (C : SSet.{u}) : Prop :=
  ∀ F : Idempotent C, F.IsEffective

/-- The vertex predicate of the full subcategory of effective idempotents. -/
@[expose]
def effectiveIdempotentObjects (C : SSet.{u}) : ObjectProperty (idempotentCategory C).HomotopyCategory :=
  fun x ↦ Idempotent.IsEffective
    ((functionSpaceVertexEquiv (Idem : SSet.{u}) C).symm (HomotopyCategory.objEquiv x))

/-- The full subcategory of `Fun(Idem, C)` on the idempotents admitting a strict extension. -/
abbrev effectiveIdempotentCategory (C : SSet.{u}) : (idempotentCategory C).Subcomplex :=
  fullSubcategory _ (effectiveIdempotentObjects C)

@[simp]
theorem mem_effectiveIdempotentCategory_vertex {C : SSet.{u}} (F : Idempotent C) :
    let x : (idempotentCategory C) _⦋0⦌ := functionSpaceVertexEquiv (Idem : SSet.{u}) C F
    x ∈ (effectiveIdempotentCategory C).obj (op ⦋0⦌) ↔ F.IsEffective := by
  intro x
  refine (mem_fullSubcategory_obj_zero (effectiveIdempotentObjects C) x).trans ?_
  change Idempotent.IsEffective ((functionSpaceVertexEquiv (Idem : SSet.{u}) C).symm
    (functionSpaceVertexEquiv (Idem : SSet.{u}) C F)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- The actual restriction from strong retraction diagrams, with codomain
corestricted to the full subcategory of effective idempotents. -/
def strongRetractionToEffectiveIdempotent (C : SSet.{u}) :
    strongRetractionCategory C ⟶ (effectiveIdempotentCategory C : SSet.{u}) := by
  apply SSet.Subcomplex.lift (strongRetractionToIdempotent C)
  apply range_le_fullSubcategory_of_vertices
  intro x
  let F := (functionSpaceVertexEquiv IdemPlus.{u} C).symm x
  have hx : functionSpaceVertexEquiv IdemPlus.{u} C F = x := Equiv.apply_symm_apply _ _
  unfold effectiveIdempotentObjects strongRetractionToIdempotent
  change Idempotent.IsEffective ((functionSpaceVertexEquiv (Idem : SSet.{u}) C).symm
    (((pre idemToIdemPlus).app C).app (op ⦋0⦌) x))
  rw [← hx, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact ⟨F, rfl⟩

@[reassoc (attr := simp)]
theorem strongRetractionToEffectiveIdempotent_ι (C : SSet.{u}) :
    strongRetractionToEffectiveIdempotent C ≫ (effectiveIdempotentCategory C).ι =
      strongRetractionToIdempotent C :=
  SSet.Subcomplex.lift_ι _ _

open PointwiseKanExtension

private abbrev idemObjects : ObjectProperty IdemPlus.{u}.HomotopyCategory :=
  fun x ↦ x = HomotopyCategory.mk (nerveVertex WalkingRetract.X)

private abbrev idemFull : SSet.{u} := fullSubcategory IdemPlus.{u} idemObjects

private abbrev idemFullInclusion : idemFull.{u} ⟶ IdemPlus.{u} :=
  (fullSubcategory IdemPlus.{u} idemObjects).ι

private def idemFullIso : (Idem : SSet.{u}) ≅ idemFull.{u} :=
  asIso (SSet.Subcomplex.toRange idemToIdemPlus.{u}) ≪≫
    SSet.Subcomplex.eqToIso range_idemToIdemPlus_eq_fullSubcategory

private theorem idemFullIso_hom_inclusion :
    idemFullIso.{u}.hom ≫ idemFullInclusion = idemToIdemPlus := by
  rw [idemFullIso, Iso.trans_hom, Category.assoc]
  exact SSet.Subcomplex.toRange_ι _

private theorem strongRetractionCommaPullback (v : WalkingRetract) :
    IsPullback (pullback.snd idemToIdemPlus.{u} (simplicialOvercategoryProjection (nervePoint v)))
      (pullback.fst _ _ ≫ idemFullIso.{u}.hom)
      (simplicialOvercategoryProjection (nervePoint v)) idemFullInclusion := by
  refine ((IsPullback.of_hasPullback idemToIdemPlus.{u}
    (simplicialOvercategoryProjection (nervePoint v))).flip).of_iso
    (Iso.refl _) (Iso.refl _) idemFullIso (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simpa using idemFullIso_hom_inclusion.{u}.symm

private def strongRetractionCommaIso (v : WalkingRetract) :
    strongRetractionSlice.{u} v ≅ relativeLink idemFullInclusion (nervePoint v) :=
  (strongRetractionCommaPullback.{u} v).isoPullback

private theorem strongRetractionCommaIso_evaluation (v : WalkingRetract) :
    simplicialJoinBifunctor.map ((strongRetractionCommaIso.{u} v).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      linkEvaluation idemFullInclusion (nervePoint v) = strongRetractionSliceCone v := by
  rw [linkEvaluation_on_probe, strongRetractionCommaIso, IsPullback.isoPullback_hom_fst,
    strongRetractionSliceCone]

private theorem strongRetraction_isPointwiseExtension {C : SSet.{u}} [C.Quasicategory]
    (F : StrongRetractionDiagram C) :
    IsPointwiseRelativeLeftKanExtension idemObjects (idemFullInclusion ≫ F)
      (terminal.from C) (terminal.from IdemPlus) F := by
  refine ⟨rfl, terminal.hom_ext _ _, ?_⟩
  intro x
  obtain ⟨v, rfl⟩ := nerveVertex_surjective x
  have hv : SSet.yonedaEquiv.symm (nerveVertex v : IdemPlus.{u} _⦋0⦌) = nervePoint v := rfl
  rw [isRelativeColimitDiagram_iff_rlp, ← HigherToposTheory.isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]
  change IsColimitDiagram (linkEvaluation idemFullInclusion (SSet.yonedaEquiv.symm (nerveVertex v)) ≫ F)
  rw [hv]
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso (strongRetractionCommaIso v).hom) _).2
  rw [← Category.assoc, strongRetractionCommaIso_evaluation]
  exact strongRetraction_isLeftKanExtension F v

private abbrev constantSections (C : SSet.{u}) {B : SSet.{u}} (G : B ⟶ ⊤_ SSet.{u}) :=
  sectionSpace (terminal.from C) G

/-- Over the terminal simplicial set, forgetting the base equation identifies
the strict section space with the ordinary internal hom. -/
private def constantSectionIso (C : SSet.{u}) {B : SSet.{u}} (G : B ⟶ ⊤_ SSet.{u}) :
    constantSections C G ≅ (ihom B).obj C where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((terminalIsTerminal.isTerminalObj (ihom B) _).hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

/-- In every simplicial degree the projection of the constant section iso
represents the original product family. -/
private theorem constantSectionIso_simplex (C : SSet.{u}) {B : SSet.{u}} (G : B ⟶ ⊤_ SSet.{u})
    (n : SimplexCategory) (x : (constantSections C G).obj (op n)) :
    functorSimplicialSetSimplexEquiv B C n ((constantSectionIso C G).hom.app (op n) x) =
      (sectionSpaceHomEquiv (terminal.from C) G (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm x)).val := by
  let f : constantSections C G ⟶ (ihom B).obj C := pullback.fst _ _
  change uncurry (SSet.yonedaEquiv.symm (f.app (op n) x)) =
    uncurry (SSet.yonedaEquiv.symm x ≫ f)
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem constantSectionIso_vertex (C : SSet.{u}) {B : SSet.{u}} (G : B ⟶ ⊤_ SSet.{u})
    (x : (constantSections C G) _⦋0⦌) :
    (constantSectionIso C G).hom.app (op ⦋0⦌) x =
      functionSpaceVertexEquiv B C (strictSectionVertexEquiv (terminal.from C) G x).val :=
  (strictSectionVertex_projection (terminal.from C) G x).symm

/-- Forgetting the terminal base equation commutes with restriction of the
whole simplicial family. -/
private theorem constantSectionIso_restriction (C : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B)
    (G : B ⟶ ⊤_ SSet.{u}) :
    sectionSpaceRestriction i (terminal.from C) G ≫ (constantSectionIso C (i ≫ G)).hom =
      (constantSectionIso C G).hom ≫ (pre i).app C := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro x
  let r := sectionSpaceRestriction i (terminal.from C) G
  let y := (constantSectionIso C G).hom.app (op n) x
  apply (functorSimplicialSetSimplexEquiv A C n).injective
  change functorSimplicialSetSimplexEquiv A C n
      ((constantSectionIso C (i ≫ G)).hom.app (op n) (r.app (op n) x)) =
    functorSimplicialSetSimplexEquiv A C n (((pre i).app C).app (op n) y)
  have h := constantSectionIso_simplex C G n x
  change uncurry (SSet.yonedaEquiv.symm y) = _ at h
  rw [constantSectionIso_simplex]
  change _ = uncurry (SSet.yonedaEquiv.symm (((pre i).app C).app (op n) y))
  simp only [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app, h]
  exact sectionSpaceHomEquiv_comp_restriction (terminal.from C) G i (SSet.yonedaEquiv.symm x)

private abbrev idemBase : IdemPlus.{u} ⟶ ⊤_ SSet.{u} := terminal.from _

private abbrev idemPrefixBase : idemFull.{u} ⟶ ⊤_ SSet.{u} := idemFullInclusion ≫ idemBase

private def constantIdemIso (C : SSet.{u}) :
    constantSections C idemPrefixBase ≅ idempotentCategory C :=
  constantSectionIso C idemPrefixBase ≪≫ ((internalHom (C := SSet.{u})).mapIso idemFullIso.op).app C

private theorem constantIdemIso_vertex (C : SSet.{u}) (x : (constantSections C idemPrefixBase) _⦋0⦌) :
    (constantIdemIso C).hom.app (op ⦋0⦌) x =
      functionSpaceVertexEquiv (Idem : SSet.{u}) C
        (idemFullIso.hom ≫ (strictSectionVertexEquiv (terminal.from C) idemPrefixBase x).val) := by
  change ((pre idemFullIso.hom).app C).app (op ⦋0⦌)
    ((constantSectionIso C idemPrefixBase).hom.app (op ⦋0⦌) x) = _
  rw [constantSectionIso_vertex, functionSpaceVertexEquiv_pre]

private theorem constantIdemIso_restriction (C : SSet.{u}) :
    sectionSpaceRestriction idemFullInclusion (terminal.from C) idemBase ≫ (constantIdemIso C).hom =
      (constantSectionIso C idemBase).hom ≫ strongRetractionToIdempotent C := by
  change sectionSpaceRestriction idemFullInclusion (terminal.from C) idemBase ≫
      (constantSectionIso C idemPrefixBase).hom ≫ (pre idemFullIso.hom).app C =
    (constantSectionIso C idemBase).hom ≫ (pre idemToIdemPlus).app C
  rw [← Category.assoc, constantSectionIso_restriction, Category.assoc, ← NatTrans.comp_app,
    ← pre_map, idemFullIso_hom_inclusion]

private abbrev idemExtensions (C : SSet.{u}) :=
  pointwiseExtensions idemObjects (terminal.from C) idemBase

private abbrev idemCommaColimits (C : SSet.{u}) :=
  commaColimitDiagrams idemObjects (terminal.from C) idemBase

private local instance terminalSSetQuasicategory : (⊤_ SSet.{u}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩

private theorem terminal_categoricalFibration (C : SSet.{u}) [C.Quasicategory] :
    SSet.categoricalFibrations (terminal.from C) :=
  (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance

private theorem idemExtensions_eq_top (C : SSet.{u}) [C.Quasicategory] :
    idemExtensions C = ⊤ := by
  apply top_unique
  intro d x _
  apply (mem_fullSubcategory_obj (pointwiseExtensionObjects idemObjects (terminal.from C) idemBase) x).2
  intro v
  exact strongRetraction_isPointwiseExtension
    (strictSectionVertexEquiv (terminal.from C) idemBase ((constantSections C idemBase).map v.op x)).val

private def strongRetractionSectionIso (C : SSet.{u}) [C.Quasicategory] :
    (idemExtensions C : SSet.{u}) ≅ strongRetractionCategory C :=
  SSet.Subcomplex.eqToIso (idemExtensions_eq_top C) ≪≫
    SSet.Subcomplex.topIso _ ≪≫ constantSectionIso C idemBase

private theorem mem_idemCommaColimits_iff (C : SSet.{u}) [C.Quasicategory]
    (x : (constantSections C idemPrefixBase) _⦋0⦌) :
    x ∈ (idemCommaColimits C).obj (op ⦋0⦌) ↔
      (constantIdemIso C).hom.app (op ⦋0⦌) x ∈ (effectiveIdempotentCategory C).obj (op ⦋0⦌) := by
  let F := (strictSectionVertexEquiv (terminal.from C) idemPrefixBase x).val
  rw [mem_commaColimitDiagrams_vertex, constantIdemIso_vertex]
  refine Iff.trans ?_ (mem_effectiveIdempotentCategory_vertex (idemFullIso.hom ≫ F)).symm
  change HasRelativeCommaColimits idemObjects F (terminal.from C) idemBase ↔
    Idempotent.IsEffective (idemFullIso.hom ≫ F)
  constructor
  · intro h
    obtain ⟨G, hG⟩ := (exists_pointwiseRelativeLeftKanExtension_iff idemObjects F
      (terminal.from C) idemBase (terminal_categoricalFibration C) (terminal.hom_ext _ _)).2 h
    exact ⟨G, by rw [← idemFullIso_hom_inclusion, Category.assoc, hG.prefix_eq]⟩
  · rintro ⟨G, hG⟩
    have hprefix : idemFullInclusion ≫ G = F := (cancel_epi idemFullIso.hom).1 (by
      rw [← Category.assoc, idemFullIso_hom_inclusion, hG])
    exact hprefix ▸ (strongRetraction_isPointwiseExtension G).hasRelativeCommaColimits

private theorem idemCommaColimits_eq_preimage (C : SSet.{u}) [C.Quasicategory] :
    idemCommaColimits C = (effectiveIdempotentCategory C).preimage (constantIdemIso C).hom := by
  ext d x
  let f := (constantIdemIso C).hom
  change x ∈ (idemCommaColimits C).obj d ↔ f.app d x ∈ (effectiveIdempotentCategory C).obj d
  rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply]
  exact ((mem_fullSubcategory_obj_zero _ _).symm.trans
    (mem_idemCommaColimits_iff C _)).trans (mem_fullSubcategory_obj_zero _ _)

private def effectiveIdempotentSectionIso (C : SSet.{u}) [C.Quasicategory] :
    (idemCommaColimits C : SSet.{u}) ≅ (effectiveIdempotentCategory C : SSet.{u}) :=
  let D := effectiveIdempotentCategory C
  let f := (constantIdemIso C).hom
  letI : IsIso (D.fromPreimage f) := (D.isPullback_fromPreimage f).isIso_fst_of_isIso
  SSet.Subcomplex.eqToIso (idemCommaColimits_eq_preimage C) ≪≫ asIso (D.fromPreimage f)

private theorem effectiveIdempotentSectionIso_hom_ι (C : SSet.{u}) [C.Quasicategory] :
    (effectiveIdempotentSectionIso C).hom ≫ (effectiveIdempotentCategory C).ι =
      (idemCommaColimits C).ι ≫ (constantIdemIso C).hom := by
  rw [effectiveIdempotentSectionIso, Iso.trans_hom, asIso_hom, Category.assoc,
    Subcomplex.fromPreimage_ι, ← Category.assoc]
  rfl

private theorem pointwiseRestriction_comparison (C : SSet.{u}) [C.Quasicategory] :
    pointwiseRestriction idemObjects (terminal.from C) idemBase ≫ (effectiveIdempotentSectionIso C).hom =
      (strongRetractionSectionIso C).hom ≫ strongRetractionToEffectiveIdempotent C := by
  apply (cancel_mono (effectiveIdempotentCategory C).ι).1
  rw [Category.assoc, effectiveIdempotentSectionIso_hom_ι, ← Category.assoc, pointwiseRestriction_ι,
    Category.assoc, constantIdemIso_restriction]
  calc
    _ = (strongRetractionSectionIso C).hom ≫ strongRetractionToIdempotent C :=
      (Category.assoc (idemExtensions C).ι (constantSectionIso C idemBase).hom _).symm
    _ = _ := by rw [Category.assoc, strongRetractionToEffectiveIdempotent_ι]

/-- **HTT Corollary 4.4.5.16.** Restriction from strong retraction diagrams to
the full subcategory of effective idempotents is a trivial Kan fibration. -/
theorem trivialKanFibrations_strongRetractionToEffectiveIdempotent (C : SSet.{u}) [C.Quasicategory] :
    trivialKanFibrations (strongRetractionToEffectiveIdempotent C) :=
  (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (strongRetractionSectionIso C) (effectiveIdempotentSectionIso C)
      (pointwiseRestriction_comparison C).symm)).1
    (trivialKanFibrations_pointwiseRestriction idemObjects (terminal.from C) idemBase
      (terminal_categoricalFibration C))

private theorem effectiveIdempotentCategory_eq_top (C : SSet.{u}) (hC : IsIdempotentComplete C) :
    effectiveIdempotentCategory C = ⊤ := by
  apply top_unique
  intro d x _
  apply (mem_fullSubcategory_obj (effectiveIdempotentObjects C) x).2
  intro v
  exact hC _

/-- The two literal restrictions in the diagram of HTT Corollary 4.4.5.16,
for an idempotent complete quasicategory. -/
theorem trivialKanFibrations_strongRetractionRestrictions (C : SSet.{u}) [C.Quasicategory]
    (hC : IsIdempotentComplete C) :
    trivialKanFibrations (strongRetractionToWeakRetraction C) ∧
      trivialKanFibrations (strongRetractionToIdempotent C) := by
  refine ⟨?_, ?_⟩
  · rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_monomorphisms_strongRetractionToWeakRetraction C
  · have : IsIso (effectiveIdempotentCategory C).ι := by
      rw [effectiveIdempotentCategory_eq_top C hC, ← SSet.Subcomplex.topIso_hom]
      infer_instance
    rw [← strongRetractionToEffectiveIdempotent_ι]
    exact trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_strongRetractionToEffectiveIdempotent C)
      (trivialKanFibrations.of_isIso _)

end

end HigherToposTheory
