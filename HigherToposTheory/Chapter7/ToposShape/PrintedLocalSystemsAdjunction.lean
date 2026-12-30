module

public import HigherToposTheory.Chapter7.ToposShape.AlgebraicLocalSystemsProjection
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceFullFaithfulness
public import HigherToposTheory.Chapter7.ToposShape.PrintedLocalSystemsComparison
import all HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter5.DiagramLinks
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability

/-!
# The printed local-systems right adjoint (HTT Remark 7.1.6.15)

The two fully faithful embeddings of spaces into topoi and pro-spaces
restrict the shape adjunction to spaces. Its left adjoint preserves
colimits and the point, so both restricted functors are equivalent to
the identity. The resulting comparison is on the entire original
classifier. In particular it restricts along the same small coinitial
map used to present the given pro-space.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.SliceClassification
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.EtaleSliceFibration
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape

set_option backward.isDefEq.respectTransparency false in
private theorem isFiberFinal_of_universal_component {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (w : (arrowsFrom F) _⦋0⦌) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (s : Edge (F.app (op ⦋0⦌) x) y) (hs : IsUniversalArrowTo F s)
    (hx : (pullback.snd (arrowEndpoint D 0) F).app (op ⦋0⦌) w = x)
    (hy : (arrowsFromTarget F).app (op ⦋0⦌) w = y)
    (ha : arrowVertexEquiv D ((pullback.fst (arrowEndpoint D 0) F).app (op ⦋0⦌) w) =
      SSet.yonedaEquiv.symm s.edge) : IsFiberFinal (arrowsFromTarget F) w := by
  let b : (Δ[0] : SSet.{v}) ⟶ D := SSet.const y
  let j := simplicialOvercategoryPullbackIsoShared b F
  let z := j.inv.app (op ⦋0⦌) (arrowsIntoVertex F s)
  have hj : j.hom.app (op ⦋0⦌) z = arrowsIntoVertex F s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app j.inv_hom_id (op ⦋0⦌)) _
  have hz : IsFinal _ z := ((isUniversalArrowTo_iff_isFinal F s).1 hs).map_iso j.symm
  let M := relativeLinkToArrowsFromFiber F b
  let p := arrowsFromTarget F
  let l := (pullback.fst p b).app (op ⦋0⦌) (M.app (op ⦋0⦌) z)
  have hl : l = w := by
    apply pullback_simplex_ext
    · have h₁ := ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialOvercategoryPullbackIsoShared_hom_fst b F) (op ⦋0⦌)) z
      let u := (pullback.fst (simplicialOvercategoryProjection b) F).app (op ⦋0⦌) z
      change (pullback.fst (leftJoinExtensionsProjection b) F).app (op ⦋0⦌) (j.hom.app (op ⦋0⦌) z) =
        (simplicialOvercategoryIsoShared b).hom.app (op ⦋0⦌) u at h₁
      rw [hj, arrowsIntoVertex_fst] at h₁
      have hu : u = overcategoryVertex s := by
        have h₂ := congrArg ((simplicialOvercategoryIsoShared b).inv.app (op ⦋0⦌)) h₁.symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (simplicialOvercategoryIsoShared b).hom_inv_id (op ⦋0⦌)) u).symm.trans h₂
      have hA := ConcreteCategory.congr_hom
        (NatTrans.congr_app (relativeLinkToArrowsFromFiber_arrow F b) (op ⦋0⦌)) z
      change (pullback.fst (arrowEndpoint D 0) F).app (op ⦋0⦌) l =
        (overcategoryArrow b).app (op ⦋0⦌) u at hA
      rw [hA, hu]
      apply (arrowVertexEquiv D).injective
      rw [ha]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← arrowVertexEdge_edge_eq, arrowVertexEdge_overcategoryArrow,
        overVertexEdgeStruct_overcategoryVertex]
    · have h₂ := ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialOvercategoryPullbackIsoShared_hom_snd b F) (op ⦋0⦌)) z
      change (arrowsIntoProjection F y).app (op ⦋0⦌) (j.hom.app (op ⦋0⦌) z) =
        (pullback.snd (simplicialOvercategoryProjection b) F).app (op ⦋0⦌) z at h₂
      rw [hj, arrowsIntoVertex_projection] at h₂
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (relativeLinkToArrowsFromFiber_source F b) (op ⦋0⦌)) z).trans (h₂.symm.trans hx.symm)
  have ht : M.app (op ⦋0⦌) z = strictFiberVertex p w hy := by
    apply pullback_simplex_ext
    · exact hl.trans (strictFiberVertex_fst p w hy).symm
    · exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  apply (isFiberFinal_iff p hy).2
  rw [← ht]
  exact isFinal_relativeLinkToArrowsFromFiber F b hz

set_option backward.isDefEq.respectTransparency false in
private theorem exists_family_of_universal_cylinder (p : spacesLifted.{u} ⟶ (rTop.{u} : SSet.{u + 2}))
    (H : SSet.Homotopy (p ≫ coherentShapeFunctor.{u}) spacesToProSpacesLifted.{u})
    (hu : ∀ x, IsUniversalArrowTo (w := p.app (op ⦋0⦌) x) coherentShapeFunctor.{u} (homEdge H x)) :
    ∃ W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u}), W.sliceDiagram = p := by
  let D := proSpacesLifted.{u}
  let F := coherentShapeFunctor.{u}
  let A := spacesLifted.{u}
  let I := (Δ[1] : SSet.{u + 2})
  let a := curry ((β_ I A).hom ≫ H.h)
  have ha₀ : a ≫ arrowEndpoint D 0 = p ≫ F := by
    rw [show a = curry ((β_ I A).hom ≫ H.h) from rfl, curry_arrowEndpoint,
      ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc, H.h₀]
  have ha₁ : a ≫ arrowEndpoint D 1 = spacesToProSpacesLifted := by
    rw [show a = curry ((β_ I A).hom ≫ H.h) from rfl, curry_arrowEndpoint,
      ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc, H.h₁]
  let k : A ⟶ arrowsFrom F := pullback.lift a p ha₀
  have h₀ : k ≫ pullback.fst (arrowEndpoint D 0) F = a := pullback.lift_fst _ _ _
  have h₁ : k ≫ pullback.snd (arrowEndpoint D 0) F = p := pullback.lift_snd _ _ _
  have ht : k ≫ arrowsFromTarget F = spacesToProSpacesLifted := by
    rw [arrowsFromTarget, ← Category.assoc, h₀, ha₁]
  refine ⟨⟨k, ht.trans (Category.id_comp _).symm, ?_⟩, h₁⟩
  intro x
  let : D.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply isFiberFinal_of_universal_component F _ (homEdge H x) (hu x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) x)
  have hk := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) x
  change (pullback.fst (arrowEndpoint D 0) F).app (op ⦋0⦌) (k.app (op ⦋0⦌) x) = a.app (op ⦋0⦌) x at hk
  refine (congrArg (arrowVertexEquiv D) hk).trans ?_
  rw [homEdge_yoneda]
  have he : a.app (op ⦋0⦌) x = SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ A) ≫ a) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [he]
  unfold a
  rw [← curry_natural_left, arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem nonempty_iso_coherentLocalSystems_spaceSliceVertex (K : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk
      ((spacesToProSpacesLifted.{u} ≫ coherentLocalSystemsFunctor.{u}).app (op ⦋0⦌) (ULift.up K)) ≅
        HomotopyCategory.mk (spaceSliceVertex K)) := by
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let j := spacesToProSpacesLifted.{u}
  obtain ⟨ε, hε⟩ :=
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems.{u}.exists_isUniversalArrowTo
  obtain ⟨W, hW⟩ := exists_family_of_universal_cylinder (j ≫ coherentLocalSystemsFunctor)
    (homotopyPrecomp j ε) (fun x ↦ by
      rw [homEdge_homotopyPrecomp]
      exact hε _)
  have h := W.nonempty_stage_iso fixedSliceRepresentability (ULift.up K)
  rw [hW] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_restrictedRightAdjoint_id
    (f g : spacesLifted.{u} ⟶ spacesLifted.{u}) (h : IsQuasicategoryLeftAdjoint f g)
    (hx : IsFinal spacesLifted.{u} (f.app (op ⦋0⦌) (ULift.up (spaces.ofKan onePointSpace.{u})))) :
    AreHomotopic g (𝟙 spacesLifted.{u}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  let F : spaces.{u} ⟶ spaces.{u} := ff.preimage f
  let G : spaces.{u} ⟶ spaces.{u} := ff.preimage g
  have hf : U.map F = f := ff.map_preimage _
  have hg : U.map G = g := ff.map_preimage _
  have ha : IsQuasicategoryLeftAdjoint F G :=
    isQuasicategoryLeftAdjoint_of_uliftFunctor_map (by rw [hf, hg]; exact h)
  rw [← hf] at hx
  have hF := (isInfinityTopos_spaces.isInverseImageFunctor_from_spaces_iff F).2
    ⟨preservesSmallColimits_of_isQuasicategoryLeftAdjoint ha, (isFinal_ulift_iff.{u + 1, u + 2}).1 hx⟩
  have hi : IsQuasicategoryLeftAdjoint (𝟙 spaces.{u}) (𝟙 spaces.{u}) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (by rw [Category.id_comp]; exact .refl _)
      (by rw [Category.id_comp]; exact .refl _)
  have hI := (isInfinityTopos_spaces.isInverseImageFunctor_from_spaces_iff (𝟙 spaces.{u})).2
    ⟨preservesSmallColimits_of_isQuasicategoryLeftAdjoint hi, isFinal_onePointSpace⟩
  have hL := isInfinityTopos_spaces.areHomotopic_of_isInverseImageFunctor_from_spaces hF hI
  have hG := (ha.of_areHomotopic_left hL).areHomotopic_rightAdjoint hi
  have hLift := areHomotopic_uliftFunctor_map.{u + 1, u + 2} hG
  rw [CategoryTheory.Functor.map_id] at hLift
  rw [← hg]
  exact hLift

set_option backward.isDefEq.respectTransparency false in
/-- On representables the right adjoint agrees with the entire certified
slice diagram, including its Cartesian transitions. -/
theorem areHomotopic_coherentLocalSystems_representableSliceFunctor
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    AreHomotopic (spacesToProSpacesLifted.{u} ≫ coherentLocalSystemsFunctor.{u})
      (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop := by
  let i := (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop
  let j := spacesToProSpacesLifted.{u}
  let F := coherentShapeFunctor.{u}
  let G := coherentLocalSystemsFunctor.{u}
  let : spacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hi := isFullyFaithful_representableSliceFunctor hψ
  have hj : SimplicialMap.IsFullyFaithful j :=
    (isFullyFaithful_ulift_iff.{u + 1, u + 2} spacesToProSpaces.{u}).2 spacesToProSpaces_isFullyFaithful
  have hObj (x : spacesLifted.{u} _⦋0⦌) :
      Nonempty (HomotopyCategory.mk ((i ≫ F).app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (j.app (op ⦋0⦌) x)) := by
    obtain ⟨K⟩ := x
    obtain ⟨e⟩ := nonempty_iso_representableSliceFunctor_spaceSliceVertex hψ K
    obtain ⟨u⟩ := nonempty_coherentShapeFunctor_spaceSliceVertex_iso K
    exact ⟨(mapHomotopyCategory F).mapIso e ≪≫ u⟩
  obtain ⟨f, hf⟩ := exists_areHomotopic_comp_of_essentialImage hj (i ≫ F) fun x ↦ by
    obtain ⟨e⟩ := hObj x
    exact ⟨HomotopyCategory.mk x, ⟨e.symm⟩⟩
  obtain ⟨g, hg⟩ := exists_areHomotopic_comp_of_essentialImage hi (j ≫ G) fun x ↦ by
    obtain ⟨K⟩ := x
    obtain ⟨e⟩ := nonempty_iso_representableSliceFunctor_spaceSliceVertex hψ K
    obtain ⟨w⟩ := nonempty_iso_coherentLocalSystems_spaceSliceVertex K
    exact ⟨HomotopyCategory.mk (ULift.up K), ⟨e ≪≫ w.symm⟩⟩
  have ha := isQuasicategoryLeftAdjoint_of_fullyFaithful hi hj
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems hf.symm hg.symm
  let x : spacesLifted.{u} _⦋0⦌ := ULift.up (spaces.ofKan onePointSpace.{u})
  obtain ⟨e⟩ := hf.nonempty_iso_app x
  obtain ⟨w⟩ := hObj x
  have hPoint : IsFinal spacesLifted.{u} (f.app (op ⦋0⦌) x) :=
    isFinal_of_nonempty_iso ((isFinal_ulift_iff.{u + 1, u + 2}).2 isFinal_onePointSpace)
      ⟨hj.ordinary.some.preimageIso (e ≪≫ w).symm⟩
  have hG := areHomotopic_restrictedRightAdjoint_id f g ha hPoint
  exact hg.symm.trans (by simpa only [Category.id_comp] using hG.comp_right i)

/-- The counit restricts to a fiber-final arrow family whose source is
literally the specified classifier in right-adjoint variance. -/
theorem exists_representableSliceArrowFamily_of_classifier
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    ∃ W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u}),
      W.sliceDiagram = (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop := by
  let F := coherentShapeFunctor.{u}
  let G := coherentLocalSystemsFunctor.{u}
  let j := spacesToProSpacesLifted.{u}
  let p := (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨α, hα⟩ := (areHomotopic_coherentLocalSystems_representableSliceFunctor hψ).symm.exists_homotopy
  obtain ⟨ε, hε⟩ := isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems.{u}.exists_isUniversalArrowTo
  let β : SSet.Homotopy ((j ≫ G) ≫ F) j := homotopyPrecomp j ε
  obtain ⟨H, hH⟩ := exists_homotopy_comp (homotopyPostcomp F α) β
  apply exists_family_of_universal_cylinder p H
  intro x
  have h := hH x
  rw [homEdge_homotopyPostcomp] at h
  have hb : homEdge β x = homEdge ε (j.app (op ⦋0⦌) x) := homEdge_homotopyPrecomp j ε x
  rw [hb] at h
  exact ((hε (j.app (op ⦋0⦌) x)).iff_isIso h).2 (hα x)

/-- The original family used for the cofiltered limit comparison and the
certified slice classifier agree on all simplices of the space base. -/
theorem areHomotopic_coherentLocalSystemsSliceFamily_of_classifier
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    AreHomotopic coherentLocalSystemsSliceFamily.{u}.sliceDiagram
      (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop := by
  obtain ⟨W, hW⟩ := exists_representableSliceArrowFamily_of_classifier hψ
  rw [← hW]
  exact coherentLocalSystemsSliceFamily.areHomotopic_sliceDiagram W

/-- The value of the coherent right adjoint is the limit of the printed
local-systems diagram on the literal classifier of the pro-space. -/
theorem nonempty_iso_coherentLocalSystems_printedLimit
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F)
    (L : CofilteredRTopLimitCone ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (proSpaceClassifierProjection F) ≫ (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop)) :
    Nonempty (HomotopyCategory.mk
      (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up (proVertex F hF))) ≅
      HomotopyCategory.mk L.apex) := by
  obtain ⟨W, hW⟩ := exists_representableSliceArrowFamily_of_classifier hψ
  exact nonempty_iso_coherentLocalSystems_printedLimit_of_universalArrows hψ hψ W hW hF L

/-- HTT Remark 7.1.6.15. Coherent shape has a right adjoint whose
values are the actual local-systems limits of the printed diagrams. -/
theorem coherentLocalSystems_printedAdjunction :
    IsQuasicategoryLeftAdjoint coherentShapeFunctor.{u} coherentLocalSystemsFunctor.{u} ∧
    ∀ (F : spaces.{u} ⟶ spaces.{u}) (hF : IsProSpace F),
      ∃ (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
        (_ : ClassifiesCartesianFibration (targetEval spaces.{u})
          (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
        (L : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)),
        Nonempty (HomotopyCategory.mk
          (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up (proVertex F hF))) ≅
          HomotopyCategory.mk L.apex) := by
  refine ⟨isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems, ?_⟩
  intro F hF
  obtain ⟨ψ, hψ, L, _⟩ := exists_isAlgebraic_printedLocalSystemsProjection hF
  exact ⟨ψ, hψ, L, nonempty_iso_coherentLocalSystems_printedLimit hψ hF L⟩

end HigherToposTheory.ToposShape
