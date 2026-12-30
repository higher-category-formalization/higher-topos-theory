module

public import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import all HigherToposTheory.Chapter4.FullInclusionKanExtension

public section

open CategoryTheory Limits MonoidalClosed MonoidalCategory Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.LeftKanExtension

open PointwiseKanExtension FullInclusionKanExtension

noncomputable section

private abbrev U := SSet.uliftFunctor.{v,u}

private theorem liftedCylinder_isPushout {A B : SSet.{u}} (δ : A ⟶ B) :
    IsPushout (SSet.ι₁ : U.{u,v}.obj A ⟶ U.{u,v}.obj A ⊗ Δ[1]) (U.{u,v}.map δ)
      ((liftCylinderIso.{u,v} A).inv ≫ U.{u,v}.map (LeftExtensionCylinder.prismIn δ))
      (U.{u,v}.map (LeftExtensionCylinder.targetIn δ)) := by
  let : PreservesColimitsOfSize.{0,0} U.{u,v} := by
    unfold U SSet.uliftFunctor
    infer_instance
  apply ((LeftExtensionCylinder.isPushout δ).map U.{u,v}).of_iso
    (Iso.refl _) (liftCylinderIso.{u,v} A) (Iso.refl _) (Iso.refl _)
  · simp [liftCylinderIso_ι₁]
  · simp
  · simp
  · simp

private def cylinderLiftIso {A B : SSet.{u}} (δ : A ⟶ B) :
    LeftExtensionCylinder (U.{u,v}.map δ) ≅ U.{u,v}.obj (LeftExtensionCylinder δ) :=
  (LeftExtensionCylinder.isPushout _).isoIsPushout _ _ (liftedCylinder_isPushout δ)

private theorem prism_cylinderLiftIso {A B : SSet.{u}} (δ : A ⟶ B) :
    LeftExtensionCylinder.prismIn (U.{u,v}.map δ) ≫ (cylinderLiftIso.{u,v} δ).hom =
      (liftCylinderIso.{u,v} A).inv ≫ U.{u,v}.map (LeftExtensionCylinder.prismIn δ) :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

private theorem target_cylinderLiftIso {A B : SSet.{u}} (δ : A ⟶ B) :
    LeftExtensionCylinder.targetIn (U.{u,v}.map δ) ≫ (cylinderLiftIso.{u,v} δ).hom =
      U.{u,v}.map (LeftExtensionCylinder.targetIn δ) :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

private theorem cylinderLiftIso_projection {A B : SSet.{u}} (δ : A ⟶ B) :
    (cylinderLiftIso.{u,v} δ).hom ≫ U.{u,v}.map (LeftExtensionCylinder.projection δ) ≫
      (uliftStdIso.{u,v} ⦋1⦌).hom = LeftExtensionCylinder.projection (U.{u,v}.map δ) := by
  apply (LeftExtensionCylinder.isPushout (U.{u,v}.map δ)).hom_ext
  · simp only [← Category.assoc, prism_cylinderLiftIso]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, LeftExtensionCylinder.prismIn_projection,
      LeftExtensionCylinder.prismIn_projection]
    rfl
  · simp only [← Category.assoc, target_cylinderLiftIso, ← Functor.map_comp,
      LeftExtensionCylinder.targetIn_projection]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagramSection_of_small
    {A B Q D : SSet.{v}} [Q.Quasicategory] [D.Quasicategory]
    {δ : A ⟶ B} {p : Q ⟶ Δ[1]} {k : LeftExtensionCylinder δ ⟶ Q}
    (hi : innerAnodyneExtensions k) (hk : k ≫ p = LeftExtensionCylinder.projection δ)
    [FunctorToTypes.Small.{u} Q]
    (hD : ∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K] (a : K ⟶ D),
      ∃ c : simplicialRightCone K ⟶ D,
        simplicialRightConeDiagram.app K ≫ c = a ∧ IsColimitDiagram c) :
    ∃ l : (ihom A).obj D ⟶ zeroFiberLeftKanDiagrams p D,
      l ≫ diagramRestriction p D k = 𝟙 _ := by
  let P := zeroVertices p
  let T := (⊤_ SSet.{v})
  let f : D ⟶ T := terminal.from _
  let G : Q ⟶ T := terminal.from _
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let e := terminalSectionSpaceIso (D := D) G
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.id_mem _⟩
  have hf : categoricalFibrations f :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have h : HasPointwiseExtensions P f G := by
    intro a ha
    apply (exists_pointwiseRelativeLeftKanExtension_iff P a f G hf ha).2
    intro x
    let K := commaLink P x
    let : FunctorToTypes.Small.{u} K := small_commaLink P x
    obtain ⟨c, hbase, hc⟩ := hD K (linkProjection j (SSet.yonedaEquiv.symm x) ≫ a)
    exact ⟨c, hbase, terminalIsTerminal.hom_ext _ _,
      (FullInclusionKanExtension.absolute_iff_relative c).2 hc⟩
  let X := pointwiseExtensions P f G
  let m := pointwiseRestriction P f G ≫ (commaColimitDiagramsIso P f G h).hom ≫ e₀.hom ≫
     (pre (sourceComparison k hk)).app D
  have hm : trivialKanFibrations m := by
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hf)
      (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
        (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
          (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hk hi))))
  have hrlp : (monomorphisms SSet.{v}).rlp m := by
    change SSet.modelCategoryQuillen.I.rlp m at hm
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let t := s ≫ X.ι ≫ e.hom
  have ht (x : ((ihom A).obj D) _⦋0⦌) :
      IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q D).symm (t.app (op ⦋0⦌) x)) := by
    let z := s.app (op ⦋0⦌) x
    have hz := (mem_pointwiseExtensions_vertex P f G z.val).1 z.property
    have he : functionSpaceVertexEquiv Q D (strictSectionVertexEquiv f G z.val).val =
        t.app (op ⦋0⦌) x := strictSectionVertex_projection f G z.val
    rw [← he, Equiv.symm_apply_apply]
    exact (isLeftKanFromZeroFiber_iff_pointwise p _).2 hz
  let l := Subcomplex.lift t (range_le_fullSubcategory_of_vertices (zeroFiberLeftKanObjects p D) t ht)
  refine ⟨l, ?_⟩
  have he : r ≫ e₀.hom = e.hom ≫ (pre j).app D := terminalSectionSpaceIso_restriction j G
  have hr : m = X.ι ≫ e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D := by
    unfold m
    change pointwiseRestriction P f G ≫ (commaColimitDiagrams P f G).ι ≫
      e₀.hom ≫ (pre (sourceComparison k hk)).app D = _
    rw [pointwiseRestriction_ι_assoc]
    change X.ι ≫ r ≫ e₀.hom ≫ _ = _
    rw [← Category.assoc r, he, Category.assoc, ← NatTrans.comp_app, ← pre_map,
      sourceComparison_ι, pre_map, NatTrans.comp_app]
  rw [hr] at hs
  simpa only [diagramRestriction, cylinderFamily, ← Category.assoc, Subcomplex.lift_ι, l, t] using hs

set_option backward.isDefEq.respectTransparency false in
/-- A pointwise left Kan extension along a lifted small indexing map yields
a left adjoint to its literal precomposition functor. -/
theorem exists_leftAdjoint_pre_ulift {A B : SSet.{u}} (δ : A ⟶ B)
    {D : SSet.{max u v}} [D.Quasicategory]
    (hD : ∀ (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K] (a : K ⟶ D),
      ∃ c : simplicialRightCone K ⟶ D,
        simplicialRightConeDiagram.app K ≫ c = a ∧ IsColimitDiagram c) :
    ∃ E : (ihom (SSet.uliftFunctor.{v,u}.obj A)).obj D ⟶ (ihom (SSet.uliftFunctor.{v,u}.obj B)).obj D,
      IsQuasicategoryLeftAdjoint E ((pre (SSet.uliftFunctor.{v,u}.map δ)).app D) := by
  let F := factorizationData innerAnodyneExtensions innerFibrations
    (LeftExtensionCylinder.projection δ)
  let Q := SSet.uliftFunctor.{v,u}.obj F.Z
  let p := SSet.uliftFunctor.{v,u}.map F.p ≫ (uliftStdIso.{u,v} ⦋1⦌).hom
  let k := (cylinderLiftIso.{u,v} δ).hom ≫ SSet.uliftFunctor.{v,u}.map F.i
  let : InnerFibration F.p := ⟨F.hp⟩
  let : F.Z.Quasicategory := quasicategory_of_innerFibration F.p
  let : Q.Quasicategory := (quasicategory_ulift_iff F.Z).2 inferInstance
  let : FunctorToTypes.Small.{u} Q := fun _ ↦ small_of_injective ULift.down_injective
  have hi : innerAnodyneExtensions k := innerAnodyneExtensions.comp_mem _ _
    (innerAnodyneExtensions.of_isIso _) (innerAnodyneExtensions_ulift.{u,v} F.hi)
  have hk : k ≫ p = LeftExtensionCylinder.projection (SSet.uliftFunctor.{v,u}.map δ) := by
    simp only [k, p, Category.assoc, ← Functor.map_comp_assoc, F.fac]
    exact cylinderLiftIso_projection δ
  obtain ⟨l, hl⟩ := exists_diagramSection_of_small.{u,max u v} hi hk hD
  exact ⟨_, leftKanExtension_isLeftAdjoint hi hk l hl⟩

end

end HigherToposTheory.LeftKanExtension
