module

public import HigherToposTheory.Chapter5.SmallProjectiveObjects
public import HigherToposTheory.Chapter7.ToposShape.ProSpaces
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AccessibleFunctorPresentations
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.GeometricMorphismsNotSmall
import all HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import HigherToposTheory.Chapter7.ToposShape.Accessibility

/-!
# Representable pro-spaces

The locally small Yoneda embedding on the opposite of spaces gives the covariant mapping-space
functors. Taking opposites gives the coherent map from spaces to the original
`Pro(𝒮)` of [HTT Definition 7.1.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732).
A colimit cone of these functors gives a limit cone in `Pro(𝒮)`.

The corepresentable family and its vertex comparison come from the Book's bounded hypercover
presentation (Hub #4070).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_op quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private instance : spaces.{u}.op.Quasicategory := quasicategory_op

private theorem spacesOp_locallySmall (a b : spaces.{u}.op _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace a b) := by
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective b
  exact (isEssentiallySmallSpace_rightMappingSpace_op_iff b a).2
    (isLocallySmallQuasicategory_spaces b a)

/-- The covariant corepresentables on spaces, indexed contravariantly by their corepresenting
vertices. -/
def spacesCorepresentableFamily : spaces.{u}.op ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  locallySmallYonedaEmbedding spaces.{u}.op spacesOp_locallySmall ≫
    (pre (opFunctorCompOpFunctorIso.app spaces.{u}).inv).app spaces.{u}

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}

set_option backward.isDefEq.respectTransparency false in
/-- The actual fibre of the small-space Yoneda family is corepresented by the given space. -/
theorem spacesCorepresentableFamily_corepresented (a : spaces.{u}.op _⦋0⦌) :
    IsCorepresentedInSmallSpaces (opObjEquiv a)
      ((functionSpaceVertexEquiv _ _).symm
        (spacesCorepresentableFamily.app (op ⦋0⦌) a)) := by
  let D := spaces.{u}.op
  let : D.Quasicategory := quasicategory_op
  let j := locallySmallYonedaEmbedding D spacesOp_locallySmall
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let e := (opFunctorCompOpFunctorIso.app spaces.{u}).inv
  let v := functionSpaceVertexEquiv D.op spaces.{u}
  let g := v.symm (j.app (op ⦋0⦌) a)
  have hg : (functionSpaceVertexEquiv _ _).symm
      (spacesCorepresentableFamily.app (op ⦋0⦌) a) = e ≫ g := by
    change (functionSpaceVertexEquiv _ _).symm
      (((pre e).app spaces.{u}).app (op ⦋0⦌) (j.app (op ⦋0⦌) a)) = _
    rw [show j.app (op ⦋0⦌) a = v g from (Equiv.apply_symm_apply _ _).symm]
    have h := functionSpaceVertexEquiv_pre e g
    exact (congrArg (functionSpaceVertexEquiv _ _).symm h).trans (Equiv.symm_apply_apply _ _)
  have hj := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D spacesOp_locallySmall
  obtain ⟨iso⟩ := hj.nonempty_vertex_iso (ULift.up a)
  have hbig : (U.map j ≫ presheavesValueLift D).app (op ⦋0⦌) (ULift.up a) =
      functionSpaceVertexEquiv _ _ (U.map g ≫ spacesValueUniverseLift.{u}) := by
    change (presheavesValueLift D).app (op ⦋0⦌) (ULift.up (j.app (op ⦋0⦌) a)) = _
    rw [show j.app (op ⦋0⦌) a = v g from (Equiv.apply_symm_apply _ _).symm]
    unfold presheavesValueLift
    change ((ihom (U.obj D.op)).map spacesValueUniverseLift.{u}).app (op ⦋0⦌)
      ((simplicialULiftExpComparison D.op spaces.{u}).app (op ⦋0⦌) (ULift.up (v g))) = _
    rw [show v g = functionSpaceVertexEquiv D.op spaces.{u} g from rfl,
      simplicialULiftExpComparison_vertex]
    exact functionSpaceVertexEquiv_post (U.map g) spacesValueUniverseLift.{u}
  rw [hbig, show (printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up a) =
    functionSpaceVertexEquiv _ _ (printedYonedaPresheaf a) from printedYonedaPresheaf_asVertex a] at iso
  have h : AreHomotopic (U.map g ≫ spacesValueUniverseLift.{u}) (printedYonedaPresheaf a) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨iso⟩
  rw [hg, IsCorepresentedInSmallSpaces, Functor.map_comp, Category.assoc,
    printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf, Equiv.symm_apply_apply]
  exact h.comp_left _

/-- A functor corepresented by a small space represents a pro-space. -/
theorem isProSpace_of_corepresentedInSmallSpaces {F : spaces.{u} ⟶ spaces.{u}}
    {x : spaces.{u} _⦋0⦌} (hF : IsCorepresentedInSmallSpaces x F) : IsProSpace F := by
  let p := GeometricMorphismsNotSmall.idGeometricMorphismSpaces.{u}
  exact isProSpace_of_isQuasicategoryLeftAdjoint
    (ToposSpaceTensoring.isQuasicategoryLeftAdjoint_tensorLeft p
      (ToposSpaceTensoring.isTensoringCone_tensoringCone_geometricMorphism p) hF)

/-- The covariant mapping functors, valued in the full subcategory of pro-space functors. -/
def spacesCorepresentableProFunctors : spaces.{u}.op ⟶ (proSpaceFunctors.{u} : SSet.{u + 1}) :=
  Subcomplex.lift spacesCorepresentableFamily
    (range_le_fullSubcategory_of_vertices _ _ fun a ↦
      isProSpace_of_corepresentedInSmallSpaces (spacesCorepresentableFamily_corepresented a))

@[simp, reassoc]
theorem spacesCorepresentableProFunctors_ι :
    spacesCorepresentableProFunctors.{u} ≫ proSpaceFunctors.{u}.ι = spacesCorepresentableFamily.{u} :=
  Subcomplex.lift_ι _ _

/-- The actual functor from spaces to pro-spaces corepresented by those spaces. -/
def spacesToProSpaces : spaces.{u} ⟶ proSpaces.{u} :=
  (opFunctorCompOpFunctorIso.app spaces.{u}).inv ≫ opFunctor.map spacesCorepresentableProFunctors.{u}

set_option backward.isDefEq.respectTransparency false in
theorem spacesToProSpaces_vertex (a : spaces.{u} _⦋0⦌) :
    spacesToProSpaces.app (op ⦋0⦌) a =
      proVertex _ (isProSpace_of_corepresentedInSmallSpaces
        (spacesCorepresentableFamily_corepresented (opObjEquiv.symm a))) := by
  apply opObjEquiv.injective
  apply Subtype.ext
  change spacesCorepresentableFamily.app (op ⦋0⦌) (opObjEquiv.symm a) =
    functionSpaceVertexEquiv _ _ ((functionSpaceVertexEquiv _ _).symm _)
  exact (Equiv.apply_symm_apply _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Spaces embed fully faithfully in the original pro-space quasicategory. -/
theorem spacesToProSpaces_isFullyFaithful : SimplicialMap.IsFullyFaithful spacesToProSpaces.{u} := by
  let D := spaces.{u}.op
  let : D.Quasicategory := quasicategory_op
  let j := locallySmallYonedaEmbedding D spacesOp_locallySmall
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : ((ihom D.op).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (U.obj ((ihom D.op).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hLift : SimplicialMap.IsFullyFaithful (presheavesValueLift D) := by
    have hfac : presheavesValueLift D =
        (simplicialULiftExpComparison D.op spaces.{u} ≫
          (ihom (U.obj D.op)).map spacesValueUniverseLiftToEssSmall.{u}) ≫
          (ihom (U.obj D.op)).map essSmallSpaces.{u}.ι := by
      unfold presheavesValueLift
      rw [Category.assoc, ← Functor.map_comp, spacesValueUniverseLiftToEssSmall_ι]
    rw [hfac]
    exact AccessibleLocalization.isFullyFaithful_comp
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
        (categoricalEquivalences_presheavesValueLiftToEssSmall D))
      (FunctorAccessibility.isFullyFaithful_ihom_map_fullSubcategory _ _ _)
  have hj : SimplicialMap.IsFullyFaithful j := by
    have h := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D spacesOp_locallySmall
    have hj' := isFullyFaithful_of_areHomotopic h.symm (printedYonedaEmbedding_isFullyFaithful D)
    exact (isFullyFaithful_ulift_iff j).1 (hj'.of_comp hLift)
  have hFam : SimplicialMap.IsFullyFaithful spacesCorepresentableFamily.{u} :=
    AccessibleLocalization.isFullyFaithful_comp hj
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
        ((SSet.categoricalEquivalences_iff_pre _).1 (categoricalEquivalences.of_isIso _) _))
  have hPro : SimplicialMap.IsFullyFaithful spacesCorepresentableProFunctors.{u} :=
    SimplicialMap.IsFullyFaithful.of_comp (spacesCorepresentableProFunctors_ι.symm ▸ hFam)
      (isFullyFaithful_fullSubcategory_ι _)
  exact AccessibleLocalization.isFullyFaithful_comp
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))
    (SimplicialMap.isFullyFaithful_op hPro)

private theorem corepresentableCocone_range {K : SSet.{u + 1}} {d : K ⟶ spaces.{u}.op}
    {c : simplicialRightCone K ⟶ (ihom spaces.{u}).obj spaces.{u}}
    (hbase : simplicialRightConeDiagram.app K ≫ c = d ≫ spacesCorepresentableFamily.{u})
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F)
    (hapex : colimitConeApex c = functionSpaceVertexEquiv _ _ F) :
    Subcomplex.range c ≤ proSpaceFunctors.{u} := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) v with ⟨i, rfl⟩ | ⟨a, rfl⟩
  · change IsProSpace ((functionSpaceVertexEquiv _ _).symm
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) i))
    rw [hbase]
    exact isProSpace_of_corepresentedInSmallSpaces
      (spacesCorepresentableFamily_corepresented (d.app (op ⦋0⦌) i))
  · have ha : a = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    subst a
    change IsProSpace ((functionSpaceVertexEquiv _ _).symm
      ((simplicialRightConePoint.app K ≫ c).app (op ⦋0⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))))
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    change IsProSpace ((functionSpaceVertexEquiv _ _).symm (colimitConeApex c))
    rwa [hapex, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A coherent colimit of the space-corepresentable functors, whose apex represents a pro-space,
gives a limit of the opposite space diagram in the original pro-space quasicategory. -/
theorem exists_limitDiagram_of_corepresentableCocone {K : SSet.{u + 1}} (d : K ⟶ spaces.{u}.op)
    (c : simplicialRightCone K ⟶ (ihom spaces.{u}).obj spaces.{u})
    (hbase : simplicialRightConeDiagram.app K ≫ c = d ≫ spacesCorepresentableFamily.{u})
    (hc : IsColimitDiagram c) {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F)
    (hapex : colimitConeApex c = functionSpaceVertexEquiv _ _ F) :
    ∃ q : simplicialLeftCone K.op ⟶ proSpaces.{u},
      simplicialLeftConeDiagram.app K.op ≫ q =
        (opFunctor.map d ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom) ≫ spacesToProSpaces ∧
      IsLimitDiagram q ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex K.op) = proVertex F hF := by
  let r := Subcomplex.lift c (corepresentableCocone_range hbase hF hapex)
  have hr : r ≫ proSpaceFunctors.{u}.ι = c := Subcomplex.lift_ι _ _
  have hb : simplicialRightConeDiagram.app K ≫ r = d ≫ spacesCorepresentableProFunctors.{u} := by
    apply (cancel_mono proSpaceFunctors.{u}.ι).1
    simpa only [Category.assoc, hr, spacesCorepresentableProFunctors_ι] using hbase
  refine ⟨oppositeCoconeDiagram r, ?_,
    (isColimitDiagram_iff_isLimitDiagram_opposite r).1
      (isColimitDiagram_of_fullSubcategory _ r (hr ▸ hc)), ?_⟩
  · change simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram r = _
    rw [oppositeCoconeDiagram_restrict]
    change opFunctor.map (simplicialRightConeDiagram.app K ≫ r) = _
    rw [hb, Functor.map_comp, spacesToProSpaces]
    simp
  · have hpt : simplicialJoinInr K Δ[0] ≫ r = SSet.const (opObjEquiv (proVertex F hF)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply Subtype.ext
      change colimitConeApex (r ≫ proSpaceFunctors.{u}.ι) = functionSpaceVertexEquiv _ _ F
      rwa [hr]
    change SSet.yonedaEquiv (simplicialJoinInl Δ[0] K.op ≫ oppositeCoconeDiagram r) = _
    exact (congrArg SSet.yonedaEquiv (presheaves.oppositeCocone_apex r _ hpt)).trans
      ((SSet.yonedaEquiv_const _).trans (Equiv.symm_apply_apply _ _))

end

end HigherToposTheory.ToposShape
