module

public import HigherToposTheory.Chapter5.DiagramLinks
public import HigherToposTheory.Chapter5.DiagramSlicePointTransport
public import HigherToposTheory.Chapter6.SpacesDescent.FinalCommaEdgeConeEquivalence
import HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import HigherToposTheory.Chapter6.MonomorphismCriteria
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction

/-!
# The cone comparison of a family of universal arrows

Each selected arrow is read in the thin comma at its literal target.
The pointwise cone equivalences then control section transport along
one cylinder on the entire original diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open HigherToposTheory.DiagramSliceAdjunction HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe v

namespace HigherToposTheory

noncomputable section

private theorem sharedConeDiagram_of_bookVertex {K D : SSet.{v}} (b : K ⟶ D)
    (z : (simplicialOvercategory b) _⦋0⦌) :
    overcategoryConeDiagram b ((simplicialOvercategoryIsoShared b).hom.app (op ⦋0⦌) z) =
      (simplicialOvercategoryVertexEquiv b z).val := by
  let q : (Δ[0] : SSet.{v}) ⟶ simplicialOvercategory b := SSet.yonedaEquiv.symm z
  let E := (simplicialJoinUnderRightAdjunction K).homEquiv (Δ[0] : SSet.{v}) (Under.mk b)
  let f := E.symm (q ≫ (simplicialOvercategoryIsoShared b).hom)
  have hf : E f = q ≫ (simplicialOvercategoryIsoShared b).hom := Equiv.apply_symm_apply _ _
  let p₀ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v}))
  have hq : q.app (op ⦋0⦌) p₀ = z := by
    exact ((SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{v})) q).symm.trans
      (congrArg SSet.yonedaEquiv (Category.id_comp q))).trans (Equiv.apply_symm_apply _ _)
  have hF : (E f).app (op ⦋0⦌) p₀ = (q ≫ (simplicialOvercategoryIsoShared b).hom).app (op ⦋0⦌) p₀ :=
    congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ leftJoinExtensions b ↦ g.app (op ⦋0⦌) p₀) hf
  have hcomp : (q ≫ (simplicialOvercategoryIsoShared b).hom).app (op ⦋0⦌) p₀ =
      (simplicialOvercategoryIsoShared b).hom.app (op ⦋0⦌) z :=
    congrArg ((simplicialOvercategoryIsoShared b).hom.app (op ⦋0⦌)) hq
  have h₀ := hF.trans hcomp
  have he := simplicialJoinUnderRight_homEquiv_app_right f (op ⦋0⦌) p₀
  dsimp only [p₀] at he
  rw [Equiv.symm_apply_apply, show Prod.mkHom (𝟙 (Δ[0] : SSet.{v})) (𝟙 K) = 𝟙 ((Δ[0] : SSet.{v}), K) from rfl,
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id] at he
  have hRight : ((E f).app (op ⦋0⦌) p₀).right = f.right :=
    he.trans (Category.id_comp f.right)
  have hEval : ((simplicialOvercategoryIsoShared b).hom.app (op ⦋0⦌) z).right =
      ((E f).app (op ⦋0⦌) p₀).right :=
    congrArg (fun vertex : (leftJoinExtensions b) _⦋0⦌ ↦ vertex.right) h₀.symm
  have hValue : f.right = (simplicialOvercategoryVertexEquiv b z).val :=
    (simplicialOvercategoryIsoShared_homEquiv b q).trans (simplicialOvercategoryVertexEquiv_apply_val b z).symm
  exact (overcategoryConeDiagram_eq_right b _).trans (hEval.trans (hRight.trans hValue))

/-- The final vertex in the thin comma represents the given selected arrow,
including its original source in the domain of the functor. -/
theorem exists_thinFinalArrow_readback {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (y : D _⦋0⦌) (w : (arrowsFrom F) _⦋0⦌)
    (hw : (arrowsFromTarget F).app (op ⦋0⦌) w = y)
    (h : IsFiberFinal (arrowsFromTarget F) w) :
    let b : (Δ[0] : SSet.{v}) ⟶ D := SSet.const y
    let r := pullback.fst (leftJoinExtensionsProjection b) F
    let s := pullback.snd (leftJoinExtensionsProjection b) F
    ∃ z : (pullback (leftJoinExtensionsProjection b) F) _⦋0⦌, IsFinal _ z ∧
      s.app (op ⦋0⦌) z = (pullback.snd (arrowEndpoint D 0) F).app (op ⦋0⦌) w ∧
      (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram b (r.app (op ⦋0⦌) z) =
        arrowVertexEquiv D ((pullback.fst (arrowEndpoint D 0) F).app (op ⦋0⦌) w) := by
  intro b r s
  let P₀ (p : (Δ[0] : SSet.{v}) ⟶ D) := Function.Surjective ((overcategoryToFixedTargetArrowFiber p).app (op ⦋0⦌))
  have hsurj : P₀ b := (congrArg P₀ (SSet.yonedaEquiv_symm_zero y)).mp
    (overcategoryToFixedTargetArrowFiber_surjective_vertices y)
  obtain ⟨z, hz, hz'⟩ := exists_finalRelativeLink_preimage F y hsurj w hw h
  let j := simplicialOvercategoryPullbackIsoShared b F
  let z' := j.hom.app (op ⦋0⦌) z
  let u := (pullback.fst (simplicialOvercategoryProjection b) F).app (op ⦋0⦌) z
  let M := relativeLinkToArrowsFromFiber F b
  have hSource := ConcreteCategory.congr_hom
    (NatTrans.congr_app (relativeLinkToArrowsFromFiber_source F b) (op ⦋0⦌)) z
  change (pullback.snd (arrowEndpoint D 0) F).app (op ⦋0⦌)
    ((pullback.fst (arrowsFromTarget F) b).app (op ⦋0⦌) (M.app (op ⦋0⦌) z)) =
      (pullback.snd (simplicialOvercategoryProjection b) F).app (op ⦋0⦌) z at hSource
  change M.app (op ⦋0⦌) z = strictFiberVertex (arrowsFromTarget F) w hw at hz'
  rw [hz', strictFiberVertex_fst] at hSource
  have hs := ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialOvercategoryPullbackIsoShared_hom_snd b F) (op ⦋0⦌)) z
  change s.app (op ⦋0⦌) z' = (pullback.snd (simplicialOvercategoryProjection b) F).app (op ⦋0⦌) z at hs
  refine ⟨z', hz.map_iso j, hs.trans hSource.symm, ?_⟩
  have hArrow := ConcreteCategory.congr_hom
    (NatTrans.congr_app (relativeLinkToArrowsFromFiber_arrow F b) (op ⦋0⦌)) z
  change (pullback.fst (arrowEndpoint D 0) F).app (op ⦋0⦌)
    ((pullback.fst (arrowsFromTarget F) b).app (op ⦋0⦌) (M.app (op ⦋0⦌) z)) =
      (overcategoryToFixedTargetArrowFiber b ≫ pullback.fst (arrowEndpoint D 1) b).app (op ⦋0⦌) u at hArrow
  rw [hz', strictFiberVertex_fst] at hArrow
  have hb := ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialOvercategoryPullbackIsoShared_hom_fst b F) (op ⦋0⦌)) z
  change r.app (op ⦋0⦌) z' = (simplicialOvercategoryIsoShared b).hom.app (op ⦋0⦌) u at hb
  rw [hb, sharedConeDiagram_of_bookVertex, hArrow]
  let k (p : (Δ[0] : SSet.{v}) ⟶ D) : Prop := ∀ v : (simplicialOvercategory p) _⦋0⦌,
    (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv p v).val =
      arrowVertexEquiv D ((overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (arrowEndpoint D 1) p).app
        (op ⦋0⦌) v)
  have hk : k (SSet.yonedaEquiv.symm y) := fun v ↦ by
    simpa only [overcategoryPointEdge] using (arrowVertexEquiv_fixedTargetSliceComparison y v).symm
  exact (congrArg k (SSet.yonedaEquiv_symm_zero y)).mp hk u


/-- A family in the literal arrow pullback gives one cylinder with the specified
original source and target diagrams. -/
@[expose] def coherentArrowFamilyCylinder {C D K : SSet.{v}} (F : C ⟶ D)
    (k : K ⟶ arrowsFrom F) {p : K ⟶ C} {d : K ⟶ D}
    (hp : k ≫ pullback.snd (arrowEndpoint D 0) F = p) (hd : k ≫ arrowsFromTarget F = d) :
    SSet.Homotopy (p ≫ F) d where
  h := (β_ K (Δ[1] : SSet.{v})).hom ≫ uncurry (k ≫ pullback.fst (arrowEndpoint D 0) F)
  h₀ := by
    change SSet.ι₀ ≫ _ = p ≫ F
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry,
      Category.assoc, pullback.condition, ← Category.assoc, hp]
  h₁ := by
    change SSet.ι₁ ≫ _ = d
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    exact (Category.assoc _ _ _).trans hd
  rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _

/-- The restriction of the cylinder to an index point is the actual arrow
underlying that vertex of the family. -/
theorem coherentArrowFamilyCylinder_stage {C D K : SSet.{v}} (F : C ⟶ D)
    (k : K ⟶ arrowsFrom F) {p : K ⟶ C} {d : K ⟶ D}
    (hp : k ≫ pullback.snd (arrowEndpoint D 0) F = p) (hd : k ≫ arrowsFromTarget F = d)
    (i : (Δ[0] : SSet.{v}) ⟶ K) :
    (i ▷ (Δ[1] : SSet.{v})) ≫ (coherentArrowFamilyCylinder F k hp hd).h =
      snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ arrowVertexEquiv D ((k ≫ pullback.fst (arrowEndpoint D 0) F).app (op ⦋0⦌) (SSet.yonedaEquiv i)) := by
  let a := k ≫ pullback.fst (arrowEndpoint D 0) F
  let j : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ K := lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}) ≫ i)
  have hcoords : (i ▷ (Δ[1] : SSet.{v})) ≫ (β_ K (Δ[1] : SSet.{v})).hom = snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, whiskerRight_snd, Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, braiding_hom_snd, whiskerRight_fst, Category.assoc, lift_snd, ← Category.assoc (snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}))]
      exact congrArg (· ≫ i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hArrow : arrowVertexEquiv D (SSet.yonedaEquiv (i ≫ a)) = j ≫ uncurry a := by
    rw [← curry_uncurry a, ← curry_natural_left, arrowVertexEquiv_yonedaEquiv_curry,
      ← Category.assoc, lift_whiskerLeft, uncurry_curry]
  change (i ▷ (Δ[1] : SSet.{v})) ≫ (β_ K (Δ[1] : SSet.{v})).hom ≫ uncurry a = snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ≫
    arrowVertexEquiv D (a.app (op ⦋0⦌) (SSet.yonedaEquiv i))
  rw [← SSet.yonedaEquiv_comp, hArrow, ← Category.assoc, hcoords, Category.assoc]

/-- The actual coherent family of final arrows gives an equivalence of the
cone categories over the source apex. -/
theorem coherentArrowFamilyCylinder_pointwiseConeEquivalence {C D K : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (k : K ⟶ arrowsFrom F)
    {p : K ⟶ C} {d : K ⟶ D}
    (hp : k ≫ pullback.snd (arrowEndpoint D 0) F = p) (hd : k ≫ arrowsFromTarget F = d)
    (hFinal : ∀ a : K _⦋0⦌, IsFiberFinal (arrowsFromTarget F) (k.app (op ⦋0⦌) a))
    (t : Postcomposition (coherentArrowFamilyCylinder F k hp hd)) :
    RightFibrationPointwiseEquivalence (t.coneComparison F) := by
  let h := coherentArrowFamilyCylinder F k hp hd
  apply DiagramSliceAdjunction.Postcomposition.rightFibrationPointwiseEquivalence_of_sectionTransport p F t
  intro x
  let q := simplicialUndercategoryProjection (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D)
  have hq : leftFibrations q := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  obtain ⟨L⟩ := exists_sectionTransportLift (h := h) hq _ (ambientSectionMap_over p F x)
  refine ⟨L, ?_⟩
  intro i
  let a := SSet.yonedaEquiv i
  let w := k.app (op ⦋0⦌) a
  let y := d.app (op ⦋0⦌) a
  have hw : (arrowsFromTarget F).app (op ⦋0⦌) w = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hd (op ⦋0⦌)) a
  have hpw : (pullback.snd (arrowEndpoint D 0) F).app (op ⦋0⦌) w = p.app (op ⦋0⦌) a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) a
  obtain ⟨z, hz, hs, he⟩ := exists_thinFinalArrow_readback F y w hw (hFinal a)
  let b : (Δ[0] : SSet.{v}) ⟶ D := SSet.const y
  let s := pullback.snd (leftJoinExtensionsProjection b) F
  let ap : (Δ[0] : SSet.{v}) ⟶ C := SSet.const z ≫ s
  let e := (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram b
    ((pullback.fst (leftJoinExtensionsProjection b) F).app (op ⦋0⦌) z)
  have hSource : ap = i ≫ p := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.const z ≫ s) = SSet.yonedaEquiv (i ≫ p)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    exact hs.trans hpw
  have hTarget : b = i ≫ d := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D) = SSet.yonedaEquiv (i ≫ d)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  let Q := fun (a' : (Δ[0] : SSet.{v}) ⟶ C) (b' : (Δ[0] : SSet.{v}) ⟶ D) ↦
    ∀ (h' : SSet.Homotopy (a' ≫ F) b'), h'.h = snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ e → ∀ (t' : Postcomposition h'),
      IsIso (classOf (X := kanOvercategoryApexFiber a' x) (Y := kanOvercategoryApexFiber b' (F.app (op ⦋0⦌) x))
        (overcategoryApexFiberChange a' x (𝟙 (Δ[0] : SSet.{v})) F (Category.id_comp _) ≫
          vertexFiberMap _ _ t'.functor t'.functor_projection (SSet.const (F.app (op ⦋0⦌) x))))
  have hChosen : Q ap b := isIso_coneMap_of_thinFinalArrow F b x z hz
  have hStage : Q (i ≫ p) (i ≫ d) := Eq.mp (congrArg₂ Q hSource hTarget) hChosen
  have hEdge : (coneCylinderAtPoint h i).h = snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ e := by
    change (i ▷ (Δ[1] : SSet.{v})) ≫ (coherentArrowFamilyCylinder F k hp hd).h = snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ e
    rw [coherentArrowFamilyCylinder_stage]
    exact congrArg (snd (Δ[0] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ ·) he.symm
  obtain ⟨t'⟩ := exists_postcomposition (coneCylinderAtPoint h i)
  exact hasSimplicialHomotopyInverse_transportFiber_of_pointConeEquivalence x L i t'
    (hStage (coneCylinderAtPoint h i) hEdge t')

end

end HigherToposTheory
