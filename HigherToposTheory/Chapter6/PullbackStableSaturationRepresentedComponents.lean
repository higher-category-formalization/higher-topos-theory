module

public import HigherToposTheory.Chapter6.PullbackStableSaturationDiagonalTransport

import all HigherToposTheory.Chapter6.PullbackStableSaturationDiagonalTransport
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalenceComparisons
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.LimitSectionNaturality
import all HigherToposTheory.Chapter2.LeftFibrationTransportSquare

/-!
# Components of the original represented precomposition edge

The native and represented tests for HTT Proposition 6.2.1.2 use the same
section-space comparisons as the invertibility test of Chapter 5. The
restriction squares also compare the maps on simplicial components. The pointed
fibre transport defining `liftedSpacesTransport` then gives the represented edge.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial

universe u v

namespace HigherToposTheory.PullbackStableSaturation

noncomputable section

open LocalEquivalences KanDiagonals

private theorem surjective_iff_of_equiv_square {A B : Type u} {A' B' : Type v}
    {f : A → B} {g : A' → B'} (a : A ≃ A') (b : B ≃ B')
    (h : ∀ x, g (a x) = b (f x)) : Function.Surjective f ↔ Function.Surjective g := by
  constructor
  · intro hf y
    obtain ⟨y, rfl⟩ := b.surjective y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨a x, h x⟩
  · intro hg y
    obtain ⟨x, hx⟩ := hg (b y)
    obtain ⟨x, rfl⟩ := a.surjective x
    exact ⟨x, b.injective ((h x).symm.trans hx)⟩

private theorem components_bijective_of_geometric {A B : SSet.{u}} (f : A ⟶ B)
    (hf : simplicialGeometricWeakEquivalences f) : Function.Bijective (mapπ₀ f) :=
  (isIso_iff_bijective (π₀Functor.map f)).1 (simplicialGeometricWeakEquivalences_invertedBy_components f hf)

private theorem components_bijective_of_iso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    Function.Bijective (mapπ₀ f) :=
  (isIso_iff_bijective (π₀Functor.map f)).1 inferInstance

private theorem surjective_components_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D)
    (hg : Function.Bijective (mapπ₀ g)) :
    Function.Surjective (mapπ₀ (f ≫ g)) ↔ Function.Surjective (mapπ₀ f) := by
  rw [show mapπ₀ (f ≫ g) = mapπ₀ g ∘ mapπ₀ f from funext (mapπ₀_comp_apply f g)]
  refine ⟨fun h y ↦ ?_, fun h ↦ hg.surjective.comp h⟩
  obtain ⟨x, hx⟩ := h (mapπ₀ g y)
  exact ⟨x, hg.injective hx⟩

private theorem surjective_components_square {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g)
    (ha : Function.Bijective (mapπ₀ a)) (hb : Function.Bijective (mapπ₀ b)) :
    Function.Surjective (mapπ₀ f) ↔ Function.Surjective (mapπ₀ g) :=
  surjective_iff_of_equiv_square (Equiv.ofBijective _ ha) (Equiv.ofBijective _ hb) fun x ↦ by
    change mapπ₀ g (mapπ₀ a x) = mapπ₀ b (mapπ₀ f x)
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, h]

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private def uliftComponentEquiv (X : SSet.{u}) : π₀ X ≃ π₀ (U.obj X) where
  toFun := π₀.lift (fun x ↦ π₀.mk (ULift.up x)) fun _ _ e ↦
    π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
  invFun := π₀.lift (fun x ↦ π₀.mk x.down) fun _ _ e ↦
    π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))
  left_inv c := by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    rfl
  right_inv c := by
    obtain ⟨⟨x⟩, rfl⟩ := π₀.mk_surjective c
    rfl

private theorem surjective_components_ulift {A B : SSet.{u}} (f : A ⟶ B) :
    Function.Surjective (mapπ₀ f) ↔ Function.Surjective (mapπ₀ (U.map f)) :=
  surjective_iff_of_equiv_square (uliftComponentEquiv A) (uliftComponentEquiv B) fun c ↦ by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    rfl

private def oppositeComponentEquiv (X : SSet.{u}) : π₀ X ≃ π₀ X.op where
  toFun := π₀.lift (fun x ↦ π₀.mk (opObjEquiv.symm x)) (fun a b e ↦ by
    symm
    refine π₀.sound (Edge.mk (opObjEquiv.symm e.edge) ?_ ?_)
    · rw [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 2).rev = 0 from rfl, e.tgt_eq]
    · rw [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 2).rev = 1 from rfl, e.src_eq])
  invFun := π₀.lift (fun x ↦ π₀.mk (opObjEquiv x)) (fun a b e ↦ by
    symm
    refine π₀.sound (Edge.mk (opObjEquiv e.edge) ?_ ?_)
    · rw [SSet.δ_opObjEquiv, show (1 : Fin 2).rev = 0 from rfl, e.tgt_eq]
    · rw [SSet.δ_opObjEquiv, show (0 : Fin 2).rev = 1 from rfl, e.src_eq])
  left_inv c := by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact congrArg π₀.mk (opObjEquiv.apply_symm_apply x)
  right_inv c := by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact congrArg π₀.mk (opObjEquiv.symm_apply_apply x)

private theorem surjective_components_op {A B : SSet.{u}} (f : A ⟶ B) :
    Function.Surjective (mapπ₀ f) ↔ Function.Surjective (mapπ₀ (SSet.opFunctor.map f)) :=
  surjective_iff_of_equiv_square (oppositeComponentEquiv A) (oppositeComponentEquiv B) fun c ↦ by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    rfl

private theorem restriction_components_of_baseChange {A B P Q X Y : SSet.{u}}
    {p : P ⟶ X} {q : Q ⟶ Y} {k : X ⟶ Y} {f : P ⟶ Q}
    (pb : IsPullback f p q k) (b : B ⟶ X) (i : A ⟶ B) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction i p b)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction i q (b ≫ k))) := by
  let a := sectionMapIsoOfPullback pb b
  let t := sectionMapIsoOfPullback pb (i ≫ b)
  let e := eqToIso (congrArg (sectionSpace q) (Category.assoc i b k).symm)
  have h : sectionSpaceRestriction i p b ≫ (t ≪≫ e.symm).hom =
      a.hom ≫ sectionSpaceRestriction i q (b ≫ k) := by
    change sectionSpaceRestriction i p b ≫ t.hom ≫ e.inv = _
    have hw : sectionSpaceRestriction i p b ≫ t.hom =
        a.hom ≫ sectionSpaceRestriction i q (b ≫ k) ≫ e.hom :=
      sectionMap_restrict f pb.w b i
    calc
      _ = (sectionSpaceRestriction i p b ≫ t.hom) ≫ e.inv := (Category.assoc _ _ _).symm
      _ = (a.hom ≫ sectionSpaceRestriction i q (b ≫ k) ≫ e.hom) ≫ e.inv := congrArg (· ≫ e.inv) hw
      _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact surjective_components_square a.hom (t ≪≫ e.symm).hom h
    (components_bijective_of_iso _) (components_bijective_of_iso _)

private theorem restriction_components_of_targetIso {E E' S A B : SSet.{u}}
    {p : E ⟶ S} {q : E' ⟶ S} (e : E ≅ E') (he : e.hom ≫ q = p) (b : B ⟶ S) (i : A ⟶ B) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction i p b)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction i q b)) := by
  let a := sectionSpacePostcomposeIso e he b
  let t := sectionSpacePostcomposeIso e he (i ≫ b)
  exact surjective_components_square a.hom t.hom
    (sectionSpaceRestriction_postcompose (Over.homMk e.hom he : Over.mk p ⟶ Over.mk q) b i)
    (components_bijective_of_iso _) (components_bijective_of_iso _)

private theorem restrictTo_comp_cast {E S A B : SSet.{u}} (p : E ⟶ S)
    {b : B ⟶ S} {b' b'' : A ⟶ S} (i : A ⟶ B) (h : i ≫ b = b') (h' : b' = b'') :
    sectionSpaceRestrictTo p i h ≫ eqToHom (congrArg (sectionSpace p) h') =
      sectionSpaceRestrictTo p i (h.trans h') := by
  subst b''
  simp

private theorem restriction_components_of_shapeIso {E S A' A B B' : SSet.{u}}
    (p : E ⟶ S) (b : B ⟶ S) (e : B' ≅ B) (a : A' ≅ A)
    (i : A ⟶ B) (i' : A' ⟶ B') (h : i' ≫ e.hom = a.hom ≫ i) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction i p b)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction i' p (e.hom ≫ b))) := by
  let s := sectionSpaceDiagramIso p b e
  let t := sectionSpaceDiagramIso p (i ≫ b) a
  have hw : a.hom ≫ (i ≫ b) = i' ≫ e.hom ≫ b := by
    rw [← Category.assoc, ← h, Category.assoc]
  let w := eqToIso (congrArg (sectionSpace p) hw)
  have hw : sectionSpaceRestriction i p b ≫ (t ≪≫ w).hom =
      s.hom ≫ sectionSpaceRestriction i' p (e.hom ≫ b) := by
    change sectionSpaceRestrictTo p i rfl ≫
      sectionSpaceRestrictTo p a.hom rfl ≫ eqToHom (congrArg (sectionSpace p) hw) =
      sectionSpaceRestrictTo p e.hom rfl ≫ sectionSpaceRestrictTo p i' rfl
    calc
      _ = (sectionSpaceRestrictTo p i rfl ≫ sectionSpaceRestrictTo p a.hom rfl) ≫ w.hom :=
        (Category.assoc _ _ _).symm
      _ = sectionSpaceRestrictTo p (a.hom ≫ i) (Category.assoc _ _ _) ≫ w.hom :=
        congrArg (· ≫ w.hom) (sectionSpaceRestrictTo_comp p i a.hom rfl rfl)
      _ = sectionSpaceRestrictTo p (a.hom ≫ i) _ := restrictTo_comp_cast p _ _ hw
      _ = sectionSpaceRestrictTo p (i' ≫ e.hom) (Category.assoc _ _ _) :=
        sectionSpaceRestrictTo_congr p h.symm _ _
      _ = _ := (sectionSpaceRestrictTo_comp p e.hom i' rfl rfl).symm
  exact surjective_components_square s.hom (t ≪≫ w).hom hw
    (components_bijective_of_iso _) (components_bijective_of_iso _)

private theorem restriction_components_op {E S A B : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S) (i : A ⟶ B) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction i p b)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction (SSet.opFunctor.map i)
        (SSet.opFunctor.map p) (SSet.opFunctor.map b))) := by
  let O := SSet.opFunctor.{u}
  let a := sectionSpaceOpIso p b
  let t := sectionSpaceOpIso p (i ≫ b)
  let e := eqToIso (congrArg (sectionSpace (O.map p)) (O.map_comp i b))
  have h : O.map (sectionSpaceRestriction i p b) ≫ (t ≪≫ e).hom =
      a.hom ≫ sectionSpaceRestriction (O.map i) (O.map p) (O.map b) := by
    rw [Iso.trans_hom, ← Category.assoc, sectionSpaceOpIso_restriction, sectionSpaceRestrictTo_eq]
    simp [a, e, O]
  exact (surjective_components_op _).trans (surjective_components_square a.hom (t ≪≫ e).hom h
    (components_bijective_of_iso _) (components_bijective_of_iso _))

private theorem restriction_components_ulift {E S : SSet.{u}}
    (p : E ⟶ S) (f : (Δ[1] : SSet.{u}) ⟶ S) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) p f)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) (U.map p) (liftEdge f))) := by
  let i := stdSimplex.δ.{u} (1 : Fin 2)
  let j := stdSimplex.δ.{u + 1} (1 : Fin 2)
  let a := uliftStdIso.{u, u + 1} ⦋0⦌
  let b := uliftStdIso.{u, u + 1} ⦋1⦌
  let y := Iso.refl (U.obj S)
  have hi : U.map i ≫ b.hom = a.hom ≫ j := by
    apply (cancel_epi a.inv).1
    rw [← Category.assoc, Iso.inv_hom_id_assoc]
    have hn := uliftStdIso_inv_natural.{u, u + 1} (SimplexCategory.δ (1 : Fin 2))
    change j ≫ b.inv = a.inv ≫ U.map i at hn
    rw [← hn, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hg : U.map f ≫ y.hom = b.hom ≫ liftEdge f := by simp [y, liftEdge, b, U]
  have hj : U.map (i ≫ f) ≫ y.hom = a.hom ≫ j ≫ liftEdge f := by
    rw [Functor.map_comp, Category.assoc, hg, ← Category.assoc, hi, Category.assoc]
  let s := uliftSectionSpaceIso.{u, u + 1} p f b y (liftEdge f) hg
  let t := uliftSectionSpaceIso.{u, u + 1} p (i ≫ f) a y (j ≫ liftEdge f) hj
  have h := uliftSectionSpaceIso_restriction.{u, u + 1} i p f a b y j (liftEdge f) hi hg
  have he : U.map p ≫ y.hom = U.map p := Category.comp_id _
  refine (surjective_components_ulift _).trans ((surjective_components_square s.hom t.hom h
    (components_bijective_of_iso _) (components_bijective_of_iso _)).trans ?_)
  rw [he]

private theorem restriction_components_over_opUnder {C : SSet.{u}}
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
      (leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)) f)) ↔
    Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
      (simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm z) : Δ[0] ⟶ C.op)) (edgeOp f))) := by
  let q := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm z) : Δ[0] ⟶ C.op)
  let k := (opFunctorCompOpFunctorIso.app C).hom
  let a := (stdSimplex.opIso.{u} ⦋0⦌).symm
  let b := (stdSimplex.opIso.{u} ⦋1⦌).symm
  have hf : b.hom ≫ opFunctor.map (edgeOp f) ≫ k = f := by
    rw [← Category.assoc]
    exact edgeOp_edgeOp f
  rw [restriction_components_op q, restriction_components_of_shapeIso _ _ b a _ _ opSourceCoface,
    restriction_components_of_baseChange (overSections_opUnder_pullback z), Category.assoc, hf]

private theorem restriction_components_of_sectionEquivalence {A B S : SSet.{u}} {P Q : Over S}
    (m : P ⟶ Q) (hm : RightFibrationSectionEquivalence m) (b : B ⟶ S) (i : A ⟶ B) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction i P.hom b)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction i Q.hom b)) := by
  obtain ⟨_, _, h₁⟩ := hm (Over.mk b)
  obtain ⟨_, _, h₂⟩ := hm (Over.mk (i ≫ b))
  exact surjective_components_square _ _ (sectionSpaceRestriction_postcompose m b i)
    (components_bijective_of_geometric _ (simplicialGeometricWeakEquivalences_of_homotopyInverse h₁))
    (components_bijective_of_geometric _ (simplicialGeometricWeakEquivalences_of_homotopyInverse h₂))

private theorem restriction_components_of_pullback {E S B A : SSet.{u}}
    (p : E ⟶ S) (b : B ⟶ S) (i : A ⟶ B) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction i (pullback.snd p b) (𝟙 B))) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction i p b)) := by
  have h := restriction_components_of_baseChange (IsPullback.of_hasPullback p b) (𝟙 B) i
  change _ ↔ Function.Surjective (mapπ₀ (sectionSpaceRestriction i p (𝟙 B ≫ b))) at h
  rwa [Category.id_comp] at h

private theorem restriction_components_evaluation {A : SSet.{u}} [A.Quasicategory]
    (x : A _⦋0⦌) (g : (Δ[1] : SSet.{u + 1}) ⟶ U.obj A) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
      (simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ U.obj A)) g)) ↔
    Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
      pointedSpacesProjection (g ≫ printedYonedaEmbedding A ≫
        evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}))) := by
  let d := stdSimplex.δ.{u + 1} (0 : Fin 2)
  let j := evaluationPresentation A
  let b := g ≫ printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  let p := simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ U.obj A)
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let := evaluationPresentation_target_quasicategory A
  obtain ⟨m, hm⟩ := underSections_presentation_comparison j
    (evaluationPresentation_isCategoricalEquivalence A) (ULift.up x) g
  let e := evaluationSectionsPullbackIso x g
  let a := (Over.forget (Δ[1] : SSet.{u + 1})).mapIso e
  have he := restriction_components_of_targetIso a e.hom.w (𝟙 _) d
  exact (restriction_components_of_pullback p g d).symm.trans
    ((restriction_components_of_sectionEquivalence m hm (𝟙 _) d).trans
      (he.trans (restriction_components_of_pullback pointedSpacesProjection b d)))

private theorem native_represented_restriction_components {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
      (leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)) f)) ↔
    Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
      pointedSpacesProjection (representedEdge z f))) := by
  let p := leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)
  let q := leftJoinExtensionsProjection (SSet.const (ULift.up z) : (Δ[0] : SSet.{u + 1}) ⟶ U.obj C)
  let e := uliftPointOvercategoryIso.{u, u + 1} z
  have h : e.hom ≫ q = U.map p := uliftPointOvercategoryIso_projection z
  have hop := restriction_components_over_opUnder (ULift.up z) (liftEdge f)
  rw [liftEdge_op] at hop
  let : C.op.Quasicategory := quasicategory_op
  exact (restriction_components_ulift p f).trans
    ((restriction_components_of_targetIso e h (liftEdge f) (stdSimplex.δ (1 : Fin 2))).trans
      (hop.trans (restriction_components_evaluation (opObjEquiv.symm z) (liftEdge (edgeOp f)))))

private theorem surjective_kanComponents_comp_left {A B D : KanHomotopyCategory.{u}}
    (f : A ⟶ B) (g : B ⟶ D) [IsIso f] :
    Function.Surjective (kanComponents.map (f ≫ g)) ↔ Function.Surjective (kanComponents.map g) := by
  rw [Functor.map_comp]
  have hf := ((isIso_iff_bijective (kanComponents.map f)).1 inferInstance).surjective
  change Function.Surjective (kanComponents.map g ∘ kanComponents.map f) ↔ _
  refine ⟨fun h y ↦ ?_, fun h ↦ h.comp hf⟩
  obtain ⟨x, hx⟩ := h y
  exact ⟨kanComponents.map f x, hx⟩

private theorem restriction_components_iff_native {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Function.Surjective (kanComponents.map (nativePrecomposition z f)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
        (leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)) f)) := by
  let p := leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)
  let := isIso_rightEdgeEvaluationClass_terminal p hp f
  change Function.Surjective (kanComponents.map
    (inv (rightEdgeEvaluationClass p hp f 0) ≫ rightEdgeEvaluationClass p hp f 1)) ↔ _
  rw [surjective_kanComponents_comp_left]
  change Function.Surjective (mapπ₀ (edgeSectionEvaluation p f 1)) ↔ _
  exact surjective_components_comp _ _ (components_bijective_of_iso (pointSectionSpaceIso p _).hom)

private theorem restriction_components_iff_transportOnEdge
    {E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p) {x y : S _⦋0⦌} (e : S.Edge x y) :
    Function.Surjective (kanComponents.map (transportOnEdge p hp e)) ↔
      Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) p
        (SSet.yonedaEquiv.symm e.edge))) := by
  obtain ⟨hi, h⟩ := transportOnEdge_eq_inv_source_comp_target p hp e
  let := hi
  rw [h, surjective_kanComponents_comp_left]
  change Function.Surjective (mapπ₀ (edgeTargetEvaluation p e)) ↔ _
  let t := eqToIso (congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ S ↦ pullback p a) (KanHomotopyCategory.edgeMap_target e))
  change Function.Surjective (mapπ₀ (edgeSectionEvaluation p _ 0 ≫ t.hom)) ↔ _
  exact (surjective_components_comp _ _ (components_bijective_of_iso t.hom)).trans
    (surjective_components_comp _ _ (components_bijective_of_iso (pointSectionSpaceIso p _).hom))

private theorem restriction_components_iff_transportedArrow (d : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    Function.Surjective (kanComponents.map (DiagonalTransport.transportedArrow d).hom) ↔
      Function.Surjective (mapπ₀
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) pointedSpacesProjection d)) := by
  let e := originalTypedEdge d
  let k := SSet.HomotopyCategory.homMk e
  let t := spacesFibreTransport.isoCopyObj liftedVertexSpace spaceFibreIsoLift
  have h : Arrow.mk (spacesFibreTransport.map k) ≅ DiagonalTransport.transportedArrow d := by
    rw [DiagonalTransport.transportedArrow, liftedSpacesTransport]
    exact Arrow.isoMk (t.app _) (t.app _) (t.hom.naturality k).symm
  refine (surjective_kanComponents_of_arrowIso h).symm.trans ?_
  change Function.Surjective (kanComponents.map
    ((leftFibrationTransportFunctor pointedSpacesProjection leftFibrations_pointedSpacesProjection).map
      (SSet.HomotopyCategory.homMk e))) ↔ _
  rw [leftFibrationTransportFunctor_map_homMk]
  have h' := restriction_components_iff_transportOnEdge pointedSpacesProjection
    leftFibrations_pointedSpacesProjection e
  change _ ↔ Function.Surjective (mapπ₀ (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
    pointedSpacesProjection (SSet.yonedaEquiv.symm (SSet.yonedaEquiv d)))) at h'
  rwa [Equiv.symm_apply_apply] at h'

/-- The component map of native reverse transport is surjective exactly when the
component map of the original represented edge is surjective. -/
theorem surjective_nativePrecomposition_iff_representedEdge_components {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Function.Surjective (kanComponents.map (nativePrecomposition z f)) ↔
      Function.Surjective (kanComponents.map (DiagonalTransport.transportedArrow (representedEdge z f)).hom) :=
  (restriction_components_iff_native z f).trans
    ((native_represented_restriction_components z f).trans
      (restriction_components_iff_transportedArrow (representedEdge z f)).symm)

/-- A surjective component map representing the original native precomposition
also gives surjectivity on components of the original represented edge. -/
theorem surjective_representedEdge_components_of_nativePrecomposition {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h : let p := leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)
      ∃ k : pullback p (stdSimplex.δ (0 : Fin 2) ≫ f) ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ f),
        nativePrecomposition z f = classOf k ∧ Function.Surjective (mapπ₀ k)) :
    Function.Surjective (kanComponents.map (DiagonalTransport.transportedArrow (representedEdge z f)).hom) := by
  obtain ⟨k, hk, hs⟩ := h
  apply (surjective_nativePrecomposition_iff_representedEdge_components z f).1
  rw [hk]
  exact hs

/-- Extension along the original edge gives component surjectivity on its represented edge. -/
theorem surjective_representedEdge_components_of_extension {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hExtend : ∀ (g : C.Edge (endpoint f 0) z),
      ∃ b : (Δ[1] : SSet.{u}) ⟶ C, IsCompositeTriangle f b (SSet.yonedaEquiv.symm g.edge)) :
    Function.Surjective (kanComponents.map (DiagonalTransport.transportedArrow (representedEdge z f)).hom) :=
  surjective_representedEdge_components_of_nativePrecomposition z f
    (exists_nativePrecomposition_surjective_components z f hExtend)

end

end HigherToposTheory.PullbackStableSaturation
