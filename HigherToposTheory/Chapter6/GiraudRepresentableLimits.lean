module

public import HigherToposTheory.Chapter6.PresheafGiraudLimits
public import HigherToposTheory.Chapter6.YonedaLeftExactAt
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.FilteredUniverse
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- Finite limits are supplied by finite colimits in the actual opposite. -/
theorem exists_finiteLimitDiagram_of_op {K C : SSet.{v}} [K.Finite]
    (hC : AdmitsFiniteColimits C.op) (d : K ⟶ C) :
    ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  have h := (hasKappaSmallLimits_iff_op_hasKappaSmallColimits C Cardinal.aleph0.{v}).2
      (fun {J} hJ p ↦
        letI : J.Finite := (isKappaSmall_aleph0_iff J).1 hJ
        (admitsFiniteColimits_iff_exists_isInfinityColimit C.op).1 hC J p)
  obtain ⟨c, hc⟩ := h ((isKappaSmall_aleph0_iff K).2 inferInstance) d
  exact ⟨(simplicialOvercategoryVertexEquiv d c).val, (simplicialOvercategoryVertexEquiv d c).property,
    (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem exists_limitDiagram_ulift_with_image {B C : SSet.{v}} (j : B ⟶ C)
    (hJ : ∀ (J : SSet.{v}) [J.Finite] (d : J ⟶ B),
      ∃ r : simplicialLeftCone J ⟶ B,
        simplicialLeftConeDiagram.app J ≫ r = d ∧ IsLimitDiagram r ∧ IsLimitDiagram (r ≫ j))
    {K : SSet.{max v w}} [K.Finite] (d : K ⟶ IndAmbient.lift.{v,w}.obj B) :
    ∃ r : simplicialLeftCone K ⟶ IndAmbient.lift.{v,w}.obj B,
      simplicialLeftConeDiagram.app K ≫ r = d ∧ IsLimitDiagram r ∧
        IsLimitDiagram (r ≫ IndAmbient.lift.{v,w}.map j) := by
  let : FunctorToTypes.Small.{v} K := fun _ ↦ inferInstance
  let J : SSet.{v} := FunctorToTypes.shrink.{v} K
  let e := IndAmbient.shrinkLiftIso.{v,w} K
  let V := IndAmbient.lift.{v,w}
  let ff := fullyFaithfulSSetULift.{v,w}
  have hK : IsKappaSmall K Cardinal.aleph0.{v} := (isKappaSmall_aleph0_iff K).2 inferInstance
  let : J.Finite := (isKappaSmall_aleph0_iff J).1
    ((isKappaSmall_ulift_iff.{v,w,v} J _).1 (hK.of_mono e.hom))
  let p : J ⟶ B := ff.preimage (e.hom ≫ d)
  obtain ⟨r, hr, hl, hm⟩ := hJ J p
  let c : simplicialLeftCone (V.obj J) ⟶ V.obj B := (uliftLeftConeIso.{v,w} J).inv ≫ V.map r
  let a := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max v w}) ×ₘ e.inv)
  have hc : simplicialLeftConeDiagram.app (V.obj J) ≫ c = e.hom ≫ d := by
    dsimp only [c]
    rw [← Category.assoc, uliftLeftConeIso_diagram, ← Functor.map_comp, hr]
    exact ff.map_preimage _
  refine ⟨a ≫ c, ?_, (isLimitDiagram_iff_of_iso e.symm c).1 ((isLimitDiagram_ulift_iff r).2 hl), ?_⟩
  · change simplicialJoinInr (Δ[0] : SSet.{max v w}) K ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max v w}) ×ₘ e.inv) ≫ c) = d
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    change e.inv ≫ simplicialLeftConeDiagram.app (V.obj J) ≫ c = d
    rw [hc, Iso.inv_hom_id_assoc]
  · rw [Category.assoc]
    apply (isLimitDiagram_iff_of_iso e.symm (c ≫ V.map j)).1
    change IsLimitDiagram (((uliftLeftConeIso J).inv ≫ V.map r) ≫ V.map j)
    rw [Category.assoc, ← Functor.map_comp]
    exact (isLimitDiagram_ulift_iff (r ≫ j)).2 hm

set_option backward.isDefEq.respectTransparency false in
private theorem exists_limitDiagram_printedYoneda_with_image {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) (K : SSet.{u+1}) [K.Finite]
    (d : K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    ∃ r : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A,
      simplicialLeftConeDiagram.app K ≫ r = d ∧ IsLimitDiagram r ∧
        IsLimitDiagram (r ≫ printedYonedaEmbedding A) := by
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let e := IndAmbient.shrinkLiftIso.{u,u+1} K
  let V := SSet.uliftFunctor.{u+1,u}
  let ff := fullyFaithfulSSetULift.{u,u+1}
  have hK : IsKappaSmall K Cardinal.aleph0.{u} := (isKappaSmall_aleph0_iff K).2 inferInstance
  let : J.Finite := (isKappaSmall_aleph0_iff J).1
    ((isKappaSmall_ulift_iff.{u,u+1,u} J _).1 (hK.of_mono e.hom))
  let p : J ⟶ A := ff.preimage (e.hom ≫ d)
  obtain ⟨r, hr, hl⟩ := exists_finiteLimitDiagram_of_op hA p
  let c := (printedYonedaLiftedConeIso J).inv ≫ V.map r
  have hc : IsLimitDiagram c := isLimitDiagram_printedYonedaLiftedCone r hl
  let a := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ e.inv)
  refine ⟨a ≫ c, ?_, (isLimitDiagram_iff_of_iso e.symm c).1 hc, ?_⟩
  · change simplicialJoinInr (Δ[0] : SSet.{u+1}) K ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ e.inv) ≫ c) = d
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    change e.inv ≫ simplicialLeftConeDiagram.app (V.obj J) ≫ c = d
    have hb : simplicialLeftConeDiagram.app (V.obj J) ≫ c = e.hom ≫ d := by
      dsimp only [c]
      rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp, hr]
      exact ff.map_preimage _
    rw [hb, Iso.inv_hom_id_assoc]
  · rw [Category.assoc]
    exact (isLimitDiagram_iff_of_iso e.symm (c ≫ printedYonedaEmbedding A)).1
      (isLimitDiagram_printedYoneda_of_lifted c hc)

/-- The ambient Yoneda map carries a finite limit cone on the supplied
diagram to a limit cone with the same presheaf values. -/
theorem PresheafAmbient.exists_limitDiagram_yoneda_with_image {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op)
    {K : SSet.{max (u+1) w}} [K.Finite]
    (d : K ⟶ ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A)) :
    ∃ r : simplicialLeftCone K ⟶ ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A),
      simplicialLeftConeDiagram.app K ≫ r = d ∧ IsLimitDiagram r ∧
        IsLimitDiagram (r ≫ yoneda.{u,w} A) :=
  exists_limitDiagram_ulift_with_image (printedYonedaEmbedding A)
    (exists_limitDiagram_printedYoneda_with_image hA) d

set_option backward.isDefEq.respectTransparency false in
/-- When the base of the supplied limit cone consists of representables,
the composite's exactness on the ambient Yoneda map tests the whole cone. -/
theorem PresheafAmbient.preserves_limitDiagram_on_yoneda {A : SSet.{u}} [A.Quasicategory]
    {D K : SSet.{max (u+1) w}} [D.Quasicategory] [K.Finite]
    (hA : AdmitsFiniteColimits A.op)
    (F : presheaves.{u,w} A ⟶ D) (hF : IsLeftExact (yoneda.{u,w} A ≫ F))
    (q : simplicialLeftCone K ⟶ presheaves.{u,w} A) (hq : IsLimitDiagram q)
    (h : ∀ k : K _⦋0⦌, ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k) ∈
      Set.range ((yoneda.{u,w} A).app (op ⦋0⦌))) :
    IsLimitDiagram (q ≫ F) := by
  let j := yoneda.{u,w} A
  let E := fullVertexImage j
  let d := simplicialLeftConeDiagram.app K ≫ q
  let f : K ⟶ (E : SSet.{max (u+1) w}) := Subcomplex.lift d (range_le_fullSubcategory_of_vertices _ d h)
  have hj := categoricalEquivalences_yonedaCorestriction.{u,w} A
  have hA' : (ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A)).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 inferInstance)
  obtain ⟨r, _, hr⟩ := (SSet.categoricalEquivalences_iff_exists_inverse (toFullVertexImage j)).1 hj
  obtain ⟨c, hc, hLim, hYon⟩ := exists_limitDiagram_yoneda_with_image hA (f ≫ r)
  have hId : AreHomotopic (r ≫ toFullVertexImage j) (𝟙 (E : SSet.{max (u+1) w})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  have hBase : AreHomotopic (simplicialLeftConeDiagram.app K ≫ (c ≫ j)) d := by
    rw [← Category.assoc, hc]
    have h' := (hId.comp_right E.ι).comp_left f
    have hi : toFullVertexImage j ≫ E.ι = j := toFullVertexImage_ι j
    have hf : f ≫ E.ι = d := Subcomplex.lift_ι _ _
    have hf' : f ≫ 𝟙 (E : SSet.{max (u+1) w}) ≫ E.ι = d :=
      (congrArg (f ≫ ·) (Category.id_comp E.ι)).trans hf
    simpa only [Category.assoc, hi, hf'] using h'
  apply (isLimitDiagram_postcomp_iff_of_base_homotopy F hq hYon hBase.symm).2
  rw [Category.assoc]
  exact hF.isLimitDiagram_postcomp inferInstance hLim

end HigherToposTheory
