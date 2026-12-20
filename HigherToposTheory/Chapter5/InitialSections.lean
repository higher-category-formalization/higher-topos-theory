module

public import HigherToposTheory.Chapter2.FiberInitialSections
public import HigherToposTheory.Chapter2.StrongInitiality
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

import all HigherToposTheory.Chapter2.FiberInitialSections
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence

/-!
# Detecting initial sections on strict fibers

[HTT Lemma 5.1.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=336),
April 2017, printed p. 318. The boundary lifting argument for HTT 2.4.4.9
applies to the specified vertex of the actual section space. The product
formula for the relative fat join compares the section space of the relative
undercategory with the fat and thin undercategories of that vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- Every vertex of the actual section space is represented by a strict section. -/
theorem sectionVertex_surjective {Y S : SSet.{u}} (q : Y ⟶ S) :
    ∀ a : (sectionSpace q (𝟙 S)) _⦋0⦌,
      ∃ (p : S ⟶ Y) (hp : p ≫ q = 𝟙 S), sectionVertex q p hp = a := by
  intro a
  let f := sectionSpaceHomEquiv q (𝟙 S) Δ[0] (SSet.yonedaEquiv.symm a)
  let j : S ⟶ S ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S)
  have hj : j ≫ fst S Δ[0] = 𝟙 S := CartesianMonoidalCategory.lift_fst _ _
  have hj' : fst S Δ[0] ≫ j = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hj, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨j ≫ f.val, ?_, ?_⟩
  · rw [Category.assoc, f.property, Category.comp_id, hj]
  · rw [sectionVertex, ← SSet.yonedaEquiv.apply_symm_apply a]
    apply congrArg SSet.yonedaEquiv
    apply (sectionSpaceHomEquiv q (𝟙 S) Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    change (⟨fst S Δ[0] ≫ j ≫ f.val, _⟩ : { g : S ⊗ (Δ[0] : SSet.{u}) ⟶ Y //
      g ≫ q = fst S Δ[0] ≫ 𝟙 S }) = f
    apply Subtype.ext
    change fst S Δ[0] ≫ j ≫ f.val = f.val
    rw [← Category.assoc, hj', Category.id_comp]

/-- Evaluation of a strict section is its canonical vertex in the literal strict pullback. -/
theorem strictFiberSectionEvaluation_sectionVertex {Y S : SSet.{u}} (q : Y ⟶ S)
    (p : S ⟶ Y) (hp : p ≫ q = 𝟙 S) (s : S _⦋0⦌)
    (h : q.app (op ⦋0⦌) (p.app (op ⦋0⦌) s) = s) :
    (strictFiberSectionEvaluation q s).app (op ⦋0⦌) (sectionVertex q p hp) =
      strictFiberVertex q (p.app (op ⦋0⦌) s) h := by
  let v : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let a := (sectionSpaceHomEquiv q (𝟙 S) Δ[0]).symm
    ⟨fst S Δ[0] ≫ p, by rw [Category.assoc, hp]⟩
  have he : a ≫ strictFiberSectionEvaluation q s ≫ pullback.fst q v =
      SSet.const (p.app (op ⦋0⦌) s) := by
    rw [comp_strictFiberSectionEvaluation_fst]
    dsimp only [a]
    rw [Equiv.apply_symm_apply, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  apply (mono_iff_injective ((pullback.fst q v).app (op ⦋0⦌))).1 inferInstance
  rw [strictFiberVertex_fst]
  simpa only [sectionVertex, v, a, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, NatTrans.comp_app,
    ConcreteCategory.comp_apply] using congrArg SSet.yonedaEquiv he

/-- **HTT Lemma 5.1.2.1.** A specified section of a Cartesian fibration
is initial if its evaluation at every base vertex is initial in the strict fiber. -/
theorem IsCartesianFibration.isInitial_section_of_strictFiber {Y S : SSet.{u}} {q : Y ⟶ S}
    (hq : IsCartesianFibration q) (a : (sectionSpace q (𝟙 S)) _⦋0⦌)
    (ha : ∀ s : S _⦋0⦌, IsInitial _ ((strictFiberSectionEvaluation q s).app (op ⦋0⦌) a)) :
    IsInitial (sectionSpace q (𝟙 S)) a := by
  obtain ⟨p, hp, rfl⟩ := sectionVertex_surjective q a
  apply isInitial_sectionVertex_of_fiberInitial hq p hp
  intro s
  have hs : q.app (op ⦋0⦌) (p.app (op ⦋0⦌) s) = s :=
    ConcreteCategory.congr_hom (congr_app hp (op ⦋0⦌)) s
  apply (isFiberInitial_iff q hs).2
  rw [← strictFiberSectionEvaluation_sectionVertex q p hp s hs]
  exact ha s

/-- The boundary lifts of HTT 5.1.2.1 give a trivial Kan fibration on the
ordinary undercategory projection of the specified section. -/
theorem IsCartesianFibration.trivialKanFibrations_sectionUndercategoryProjection
    {Y S : SSet.{u}} {q : Y ⟶ S}
    (hq : IsCartesianFibration q) (a : (sectionSpace q (𝟙 S)) _⦋0⦌)
    (ha : ∀ s : S _⦋0⦌, IsInitial _ ((strictFiberSectionEvaluation q s).app (op ⦋0⦌) a)) :
    trivialKanFibrations (simplicialUndercategoryProjection
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ sectionSpace q (𝟙 S))) :=
  (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection a).1
    (hq.isInitial_section_of_strictFiber a ha)

namespace ParametrizedFatUndercategory

noncomputable section

variable {S : SSet.{u}} {X : Over S}
variable {A B : SSet.{u}}

private theorem overSectionHomEquiv_symm_precomp (i : A ⟶ B)
    (b : B ⟶ sectionSpace X.hom (𝟙 S)) :
    (overSectionHomEquiv X A).symm (i ≫ b) =
      constantShapeMap S i ≫ (overSectionHomEquiv X B).symm b := by
  apply Over.OverMorphism.ext
  change (β_ A S).hom ≫ (sectionSpaceHomEquiv X.hom (𝟙 S) A (i ≫ b)).val =
    (i ▷ S) ≫ (β_ B S).hom ≫ (sectionSpaceHomEquiv X.hom (𝟙 S) B b).val
  rw [sectionSpaceHomEquiv_comp_parameter, ← swap_whisker_assoc]

private theorem overSectionHomEquiv_symm_postcomp {Z : Over S} (f : X ⟶ Z)
    (b : A ⟶ sectionSpace X.hom (𝟙 S)) :
    (overSectionHomEquiv Z A).symm
        (b ≫ sectionSpacePostcompose X.hom Z.hom f.left (Over.w f) (𝟙 S)) =
      (overSectionHomEquiv X A).symm b ≫ f := by
  apply Over.OverMorphism.ext
  change (β_ A S).hom ≫ (sectionSpaceHomEquiv Z.hom (𝟙 S) A
    (b ≫ sectionSpacePostcompose X.hom Z.hom f.left (Over.w f) (𝟙 S))).val =
    ((β_ A S).hom ≫ (sectionSpaceHomEquiv X.hom (𝟙 S) A b).val) ≫ f.left
  rw [sectionSpaceHomEquiv_comp_postcompose, Category.assoc]

/-- The section as a slice diagram on the standard point times the base.
The projection of this parameter to the base is an isomorphism. -/
def sectionDiagram (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) :
    constantShape (Δ[0] : SSet.{u}) S ⟶ X :=
  (overSectionHomEquiv X Δ[0]).symm a

/-- The standard point times the base represents the terminal parameter in the slice. -/
def sectionParameterIso (S : SSet.{u}) :
    constantShape (Δ[0] : SSet.{u}) S ≅ Over.mk (𝟙 S) :=
  Over.isoMk
    { hom := snd (Δ[0] : SSet.{u}) S
      inv := lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
          exact Category.comp_id (snd (Δ[0] : SSet.{u}) S)
      inv_hom_id := CartesianMonoidalCategory.lift_snd _ _ }
    (Category.comp_id _)

/-- The relative diagram associated to a strict section is that section
under the canonical isomorphism of slice parameters. -/
theorem sectionDiagram_sectionVertex {Y : SSet.{u}} (q : Y ⟶ S)
    (p : S ⟶ Y) (hp : p ≫ q = 𝟙 S) :
    sectionDiagram (X := Over.mk q) (SSet.const (sectionVertex q p hp)) =
      (sectionParameterIso S).hom ≫ (Over.homMk p hp : Over.mk (𝟙 S) ⟶ Over.mk q) := by
  apply Over.OverMorphism.ext
  change (β_ (Δ[0] : SSet.{u}) S).hom ≫
    (sectionSpaceHomEquiv q (𝟙 S) Δ[0] (SSet.const (sectionVertex q p hp))).val =
      snd (Δ[0] : SSet.{u}) S ≫ p
  rw [sectionVertex, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  rw [← Category.assoc, CartesianMonoidalCategory.braiding_hom_fst]

private def sectionFatJoinHomEquiv (A : SSet.{u}) :
    (fatJoin (Δ[0] : SSet.{u}) A ⟶ sectionSpace X.hom (𝟙 S)) ≃
      (RelativeFatJoin.obj (constantShape (Δ[0] : SSet.{u}) S) (constantShape A S) ⟶ X) :=
  (overSectionHomEquiv X _).symm.trans
    ((constantFatJoinIso Δ[0] A S).symm.homCongr (Iso.refl X))

private theorem sectionFatJoinHomEquiv_apply
    (d : fatJoin (Δ[0] : SSet.{u}) A ⟶ sectionSpace X.hom (𝟙 S)) :
    sectionFatJoinHomEquiv A d =
      (constantFatJoinIso Δ[0] A S).hom ≫ (overSectionHomEquiv X _).symm d := by
  change (constantFatJoinIso Δ[0] A S).hom ≫ (overSectionHomEquiv X _).symm d ≫ 𝟙 X = _
  rw [Category.comp_id]

private def relativeSectionHomEquiv
    (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) (A : SSet.{u}) :
    (A ⟶ fatUndercategory a) ≃ (A ⟶ sectionSpace (obj (sectionDiagram a)).hom (𝟙 S)) :=
  (fatUndercategoryHomEquiv a A).trans
    (((sectionFatJoinHomEquiv A).subtypeEquiv (fun d ↦ by
      rw [sectionFatJoinHomEquiv_apply, inl_constantFatJoinIso_hom_assoc,
        ← overSectionHomEquiv_symm_precomp, sectionDiagram,
        (overSectionHomEquiv X Δ[0]).symm.apply_eq_iff_eq])).trans
      ((homEquiv (sectionDiagram a) (constantShape A S)).symm.trans
        (overSectionHomEquiv (obj (sectionDiagram a)) A)))

private theorem extend_relativeSectionHomEquiv
    (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) (f : A ⟶ fatUndercategory a) :
    extend (sectionDiagram a) ((overSectionHomEquiv _ A).symm (relativeSectionHomEquiv a A f)) =
      (constantFatJoinIso Δ[0] A S).hom ≫
        (overSectionHomEquiv X _).symm (fatUndercategoryHomEquiv a A f).val := by
  simp only [relativeSectionHomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    ← homEquiv_apply_val, Equiv.apply_symm_apply]
  exact sectionFatJoinHomEquiv_apply _

private theorem relativeSectionHomEquiv_naturality
    (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S))
    (i : A ⟶ B) (f : B ⟶ fatUndercategory a) :
    relativeSectionHomEquiv a A (i ≫ f) = i ≫ relativeSectionHomEquiv a B f := by
  apply (overSectionHomEquiv _ A).symm.injective
  apply (homEquiv (sectionDiagram a) (constantShape A S)).injective
  apply Subtype.ext
  simp only [homEquiv_apply_val]
  rw [overSectionHomEquiv_symm_precomp, extend_naturality, extend_relativeSectionHomEquiv,
    extend_relativeSectionHomEquiv, fatUndercategoryHomEquiv_naturality,
    overSectionHomEquiv_symm_precomp, constantFatJoinIso_naturality_assoc]

/-- Sections of the relative fat undercategory are the actual fat undercategory
of the given point of the section space. -/
def relativeSectionIso (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) :
    fatUndercategory a ≅ sectionSpace (obj (sectionDiagram a)).hom (𝟙 S) :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun A ↦ (relativeSectionHomEquiv a A.unop).toIso) (fun i ↦ by
      ext f
      exact relativeSectionHomEquiv_naturality a i.unop f))

/-- Postcomposing a section of the relative undercategory with its free-endpoint projection. -/
@[expose]
def relativeSectionProjection (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) :
    sectionSpace (obj (sectionDiagram a)).hom (𝟙 S) ⟶ sectionSpace X.hom (𝟙 S) :=
  sectionSpacePostcompose _ _ (projection (sectionDiagram a)).left (Over.w _) (𝟙 S)

/-- The actual projections agree under the relative section identification. -/
@[reassoc]
theorem relativeSectionIso_hom_projection
    (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) :
    (relativeSectionIso a).hom ≫ relativeSectionProjection a = fatUndercategoryProjection a := by
  change relativeSectionHomEquiv a _ (𝟙 _) ≫ relativeSectionProjection a = _
  apply (overSectionHomEquiv X _).symm.injective
  rw [relativeSectionProjection, overSectionHomEquiv_symm_postcomp,
    ← inr_extend, extend_relativeSectionHomEquiv, inr_constantFatJoinIso_hom_assoc,
    ← overSectionHomEquiv_symm_precomp, ← fatUndercategoryProjection_homEquiv, Category.id_comp]

/-- The thin undercategory maps to the sections of the relative fat undercategory
by the usual fat-join comparison followed by the section isomorphism. -/
def undercategoryToRelativeSection (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) :
    simplicialUndercategory a ⟶ sectionSpace (obj (sectionDiagram a)).hom (𝟙 S) :=
  fatUndercategoryComparison a ≫ (relativeSectionIso a).hom

/-- The ordinary undercategory projection is the free-endpoint evaluation of
the corresponding relative sections. -/
@[reassoc]
theorem undercategoryToRelativeSection_projection
    (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) :
    undercategoryToRelativeSection a ≫ relativeSectionProjection a =
      simplicialUndercategoryProjection a := by
  rw [undercategoryToRelativeSection, Category.assoc, relativeSectionIso_hom_projection,
    fatUndercategoryComparison_projection]

/-- The comparison commutes with evaluation in the actual strict pullback
over each base vertex, after projecting to the free endpoint. -/
theorem undercategoryToRelativeSection_evaluation
    (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) (s : S _⦋0⦌) :
    undercategoryToRelativeSection a ≫ strictFiberSectionEvaluation (obj (sectionDiagram a)).hom s ≫
        vertexFiberMap _ _ (projection (sectionDiagram a)).left (Over.w _) (SSet.const s) =
      simplicialUndercategoryProjection a ≫ strictFiberSectionEvaluation X.hom s := by
  rw [← undercategoryToRelativeSection_projection, Category.assoc]
  congr 1
  apply pullback.hom_ext
  · let h := relativeSectionProjection a
    let P := (obj (sectionDiagram a)).hom
    let f := (projection (sectionDiagram a)).left
    change (strictFiberSectionEvaluation P s ≫ vertexFiberMap P X.hom f (Over.w _) (SSet.const s)) ≫
      pullback.fst X.hom (SSet.const s) = (h ≫ strictFiberSectionEvaluation X.hom s) ≫ _
    rw [Category.assoc, Category.assoc, comp_strictFiberSectionEvaluation_fst]
    simp only [vertexFiberMap, pullback.lift_fst]
    have he := comp_strictFiberSectionEvaluation_fst P s (𝟙 (sectionSpace P (𝟙 S)))
    rw [Category.id_comp] at he
    rw [← Category.assoc (strictFiberSectionEvaluation P s), he, Category.assoc]
    have hh := sectionSpaceHomEquiv_comp_postcompose P X.hom f (Over.w (projection (sectionDiagram a)))
      (𝟙 S) (𝟙 (sectionSpace P (𝟙 S)))
    rw [Category.id_comp] at hh
    rw [show h = sectionSpacePostcompose P X.hom f
      (Over.w (projection (sectionDiagram a))) (𝟙 S) from rfl, hh]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For a Cartesian fibration, the comparison with the thin undercategory
is a categorical equivalence over the section quasicategory. -/
theorem categoricalEquivalences_undercategoryToRelativeSection
    (hX : IsCartesianFibration X.hom) (a : (Δ[0] : SSet.{u}) ⟶ sectionSpace X.hom (𝟙 S)) :
    categoricalEquivalences (undercategoryToRelativeSection a) := by
  let : InnerFibration X.hom := hX.innerFibration
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (sectionSpace X.hom (𝟙 S)).Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd ((ihom S).map X.hom) (functionSpaceDiagramPoint (𝟙 S)))
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatUndercategoryComparison a)
    (categoricalEquivalences.of_isIso _)

/-- Fiberwise initiality makes the actual section map of the relative fat
undercategory a categorical equivalence. -/
theorem categoricalEquivalences_relativeSectionProjection
    (hX : IsCartesianFibration X.hom) (a : (sectionSpace X.hom (𝟙 S)) _⦋0⦌)
    (ha : ∀ s : S _⦋0⦌,
      IsInitial _ ((strictFiberSectionEvaluation X.hom s).app (op ⦋0⦌) a)) :
    categoricalEquivalences (relativeSectionProjection (SSet.const a)) := by
  apply categoricalEquivalences.of_precomp _ _
    (categoricalEquivalences_undercategoryToRelativeSection hX (SSet.const a))
  rw [undercategoryToRelativeSection_projection]
  have h := hX.trivialKanFibrations_sectionUndercategoryProjection a ha
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

end

end ParametrizedFatUndercategory

end HigherToposTheory
