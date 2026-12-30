module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter5.IndAmbientArrows
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse

/-!
# The localization comparison for geometric realizations

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
printed pp. 679–680. Apply the right adjoint to the **unaugmented**
transformation, take a new colimit in presheaves and apply the reflector.
The comparison at the empty ordinal takes place in the arrow ∞-category:
comparing just the two endpoint objects would not suffice.
-/

public section

open CategoryTheory SSet MonoidalClosed MonoidalCategory Opposite
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RealizationLocalization

open EquivalenceCylinderBoundaryReduction (isEquivalenceCylinder_iff)

noncomputable section

/-- The component of a transformation at a specified point of its index. -/
abbrev component {K X : SSet.{u}} (a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (t : (Δ[0] : SSet.{u}) ⟶ K) : (Δ[1] : SSet.{u}) ⟶ X :=
  (functionSpaceVertexEquiv _ _).symm (SSet.yonedaEquiv (t ≫ a))

private theorem component_map {K X Y : SSet.{u}} (a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (t : (Δ[0] : SSet.{u}) ⟶ K) (F : X ⟶ Y) :
    component (a ≫ (ihom Δ[1]).map F) t = component a t ≫ F := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [component, Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
  unfold component
  generalize SSet.yonedaEquiv (t ≫ a) = x
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
  rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_eq_yoneda_curry_fst,
    functionSpaceVertexEquiv_eq_yoneda_curry_fst, ← SSet.yonedaEquiv_comp,
    ← curry_natural_right, Category.assoc]

private theorem colimit_arrows {K X : SSet.{u}} [X.Quasicategory]
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h : ∀ i, IsColimitDiagram (q ≫ arrowEndpoint X i)) : IsColimitDiagram q := by
  have he (s : (Δ[1] : SSet.{u}) _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex s X) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    exact h i
  exact (isColimitDiagram_functorSimplicialSet_iff q
    (fun s ↦ ⟨q ≫ evalAtVertex s X, (Category.assoc _ _ _).symm, he s⟩)).2 he

private theorem apex_iso {K X : SSet.{u}} [X.Quasicategory]
    (p q : simplicialRightCone K ⟶ X)
    (h : simplicialJoinInl K Δ[0] ≫ p = simplicialJoinInl K Δ[0] ≫ q)
    (hp : IsColimitDiagram p) (hq : IsColimitDiagram q) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q))) := by
  let d := simplicialJoinInl K Δ[0] ≫ q
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨p, h⟩
  let y := (simplicialUndercategoryVertexEquiv d).symm ⟨q, rfl⟩
  have hx := (isInfinityColimit_iff_isColimitDiagram d x).2 (by simpa [x] using hp)
  have hy := (isInfinityColimit_iff_isColimitDiagram d y).2 (by simpa [y] using hq)
  obtain ⟨a⟩ := ((isInfinityColimit_iff_isHInitial d x).1 hx).isInitial_homotopyCategory
  obtain ⟨b⟩ := ((isInfinityColimit_iff_isHInitial d y).1 hy).isInitial_homotopyCategory
  have hv (z : (simplicialUndercategory d) _⦋0⦌) :
      (simplicialUndercategoryProjection d).app (op ⦋0⦌) z =
        SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ (simplicialUndercategoryVertexEquiv d z).val) := by
    rw [simplicialUndercategoryVertexEquiv_apply_val, ← simplicialUndercategoryProjection_homEquiv,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have e := (SSet.mapHomotopyCategory (simplicialUndercategoryProjection d)).mapIso
    (a.uniqueUpToIso b)
  change HomotopyCategory.mk ((simplicialUndercategoryProjection d).app _ x) ≅
    HomotopyCategory.mk ((simplicialUndercategoryProjection d).app _ y) at e
  rw [hv, hv] at e
  exact ⟨by simpa only [x, y, Equiv.apply_symm_apply] using e⟩

private theorem counit {P X K : SSet.{u}} [P.Quasicategory] [X.Quasicategory]
    {L : P ⟶ X} {R : X ⟶ P} (adj : IsQuasicategoryLeftAdjoint L R)
    (ff : SimplicialMap.IsFullyFaithful R) (q : K ⟶ X) : AreHomotopic (q ≫ R ≫ L) q := by
  let : P.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj.op
  let E := (q ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h
  have hE := η.isEquivalenceCylinder_whisker_opCounit hη ff q
  have e := functionSpaceIsoClass_eq_of_cylinder E fun t ↦
    (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff E).1 hE t)
  simp only [E, SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc, η.opCounit.h₀, η.opCounit.h₁,
    Category.comp_id] at e
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 e

set_option backward.isDefEq.respectTransparency false in
/-- A colimiting replacement in a reflective presentation compares to the
original transformation on its actual apex edge, not just on objects. -/
theorem compare_apex {P X K : SSet.{u}} [P.Quasicategory] [X.Quasicategory]
    {L : P ⟶ X} {R : X ⟶ P} (adj : IsQuasicategoryLeftAdjoint L R)
    (ff : SimplicialMap.IsFullyFaithful R)
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (p : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj P)
    (h : simplicialJoinInl K Δ[0] ≫ p = simplicialJoinInl K Δ[0] ≫ q ≫ (ihom Δ[1]).map R)
    (hq : ∀ i, IsColimitDiagram (q ≫ arrowEndpoint X i))
    (hp : ∀ i, IsColimitDiagram (p ≫ arrowEndpoint P i)) :
    AreHomotopic (component p (simplicialJoinInr K Δ[0]) ≫ L)
      (component q (simplicialJoinInr K Δ[0])) := by
  let a := p ≫ (ihom Δ[1]).map L
  let b := q ≫ (ihom Δ[1]).map (R ≫ L)
  have ha : IsColimitDiagram a := by
    apply colimit_arrows
    intro i
    unfold a
    rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc]
    exact adj.isColimitDiagram_comp _ (hp i)
  have hb : IsColimitDiagram b := by
    apply colimit_arrows
    intro i
    unfold b
    rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc]
    exact (isColimitDiagram_iff_of_areHomotopic (counit adj ff _)).2 (hq i)
  have hab : simplicialJoinInl K Δ[0] ≫ a = simplicialJoinInl K Δ[0] ≫ b := by
    unfold a b
    rw [← Category.assoc, h, Functor.map_comp, Category.assoc, Category.assoc]
  refine AreHomotopic.trans (g := component q (simplicialJoinInr K Δ[0]) ≫ R ≫ L) ?_
    (counit adj ff _)
  rw [← component_map, ← component_map, areHomotopic_iff_functionSpaceIsoClass_eq]
  unfold functionSpaceIsoClass component
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Quotient.sound (apex_iso a b hab ha hb)

open IndAmbient (lift liftArrows liftCone)
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift uliftStdIso)

private abbrev index := (simplexCategoryNerve.{u}).op

private theorem small_index : FunctorToTypes.Small.{v} index.{u} := by
  intro d
  let e := (nerveAsSmallIso.{0, 0, u} SimplexCategory).app d
  exact small_of_injective (f := fun x : index.obj d ↦ (e.inv (opObjEquiv x)).down)
    (ULift.down_injective.comp (e.toEquiv.symm.injective.comp opObjEquiv.injective))

private def indexIso : lift.{u,v}.obj index.{u} ≅ index.{max u v} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    (Equiv.ulift.trans (opObjEquiv.trans
      (((nerveAsSmallIso.{0, 0, u} SimplexCategory).app d).toEquiv.symm.trans
        (Equiv.ulift.trans (Equiv.ulift.symm.trans
          (((nerveAsSmallIso.{0, 0, max u v} SimplexCategory).app d).toEquiv.trans
            opObjEquiv.symm))))))) (by intros; rfl)

/-- The edge at degree `k` of an augmented transformation. -/
abbrev term {X : SSet.{u}} (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj X))
    (k : ℕ) : (Δ[1] : SSet.{u}) ⟶ X :=
  (functionSpaceVertexEquiv _ _).symm (SSet.yonedaEquiv (a.forget.degree k))

/-- The actual transformation component at the empty ordinal. -/
abbrev augmentation {X : SSet.{u}}
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj X)) : (Δ[1] : SSet.{u}) ⟶ X :=
  component a simplicialObjectAugmentationPoint

private theorem lift_component {X : SSet.{u}} (x : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm ((liftArrows.{u,v} X).app (op ⦋0⦌) (ULift.up x)) =
      uliftStdMapEquiv.{u,v} ⦋1⦌ X ((functionSpaceVertexEquiv _ _).symm x) := by
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
  rw [Equiv.symm_apply_apply]
  exact (Equiv.symm_apply_eq _).2 (liftedStdExp_vertex g)

set_option backward.isDefEq.respectTransparency false in
private theorem lift_augmentation {X : SSet.{u}}
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj X)) :
    component (liftCone.{u,v} (augmentedSimplicialObjectConeEquiv _ a) ≫ liftArrows X)
      (simplicialJoinInr (lift.obj index) Δ[0]) = uliftStdMapEquiv.{u,v} ⦋1⦌ X (augmentation a) := by
  unfold component
  rw [← Category.assoc, IndAmbient.liftCone_point, augmentedSimplicialObjectConeEquiv_inr,
    SSet.yonedaEquiv_comp]
  exact lift_component (SSet.yonedaEquiv a.augmentationVertex)

private theorem map_equivalence {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsEquivalenceEdge e) :
    IsEquivalenceEdge (e ≫ F) := by
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  exact ⟨(I.map F).ofEq (SSet.yonedaEquiv_comp e F).symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem term_map {X Y : SSet.{u}}
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj X)) (F : X ⟶ Y) (k : ℕ) :
    term (a ≫ (ihom Δ[1]).map F) k = term a k ≫ F := by
  unfold term
  rw [AugmentedSimplicialObjectIn.forget_degree, AugmentedSimplicialObjectIn.forget_degree]
  exact component_map a _ F

private theorem lift_term {X : SSet.{u}} {Y : SSet.{max u v}}
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj X))
    (b : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max u v})).obj Y))
    (R : Y ⟶ lift.{u,v}.obj X)
    (h : lift.map a.forget ≫ liftArrows X = indexIso.hom ≫ b.forget ≫ (ihom Δ[1]).map R) (k : ℕ) :
    uliftStdMapEquiv.{u,v} ⦋1⦌ X (term a k) = term b k ≫ R := by
  rw [← term_map, term, term, SimplicialObjectIn.yonedaEquiv_degree,
    SimplicialObjectIn.yonedaEquiv_degree, ← lift_component]
  have hf : AugmentedSimplicialObjectIn.forget (b ≫ (ihom Δ[1]).map R) =
      b.forget ≫ (ihom Δ[1]).map R := by
    rw [← augmentedSimplicialObjectConeEquiv_inl, ← augmentedSimplicialObjectConeEquiv_inl b,
      augmentedSimplicialObjectConeEquiv_apply, augmentedSimplicialObjectConeEquiv_apply,
      Category.assoc, Category.assoc]
  rw [hf]
  let t : index.{u} _⦋0⦌ := opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))
  exact congrArg (functionSpaceVertexEquiv _ _).symm
    (congrArg (fun f ↦ f.app (op ⦋0⦌) (ULift.up.{v} t)) h)

/-- Both ends of an augmented arrow diagram exhibit geometric realizations. -/
abbrev Realizes {X : SSet.{u}}
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj X)) : Prop :=
  ∀ i, IsGeometricRealization (AugmentedSimplicialObjectIn.forget (a ≫ arrowEndpoint X i))
    (a ≫ arrowEndpoint X i)

set_option backward.isDefEq.respectTransparency false in
private theorem realizes_iff {X : SSet.{u}}
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj X)) :
    Realizes a ↔ ∀ i, IsColimitDiagram (augmentedSimplicialObjectConeEquiv _ a ≫ arrowEndpoint X i) := by
  simp only [Realizes, IsGeometricRealization, augmentedSimplicialObjectConeEquiv_apply,
    Category.assoc, true_and]

set_option backward.isDefEq.respectTransparency false in
private theorem replacement (C : SSet.{u}) {X : SSet.{max (u+1) v}}
    (R : X ⟶ PresheafAmbient.presheaves.{u,v} C)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X)) :
    ∃ p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj (printedPresheaves C)),
      lift.map p.forget ≫ liftArrows _ = indexIso.hom ≫ a.forget ≫ (ihom Δ[1]).map R ∧
      Realizes p := by
  let B := printedPresheaves C
  let : FunctorToTypes.Small.{u} index.{u+1} := small_index
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  let := IndAmbient.isIso_liftArrows.{u+1,v} B
  let e := asIso (liftArrows.{u+1,v} B)
  let ff := fullyFaithfulSSetULift.{u+1,v}
  let d := ff.preimage ((indexIso.{u+1,v}.hom ≫ a.forget ≫ (ihom Δ[1]).map R) ≫ e.inv)
  have hex (s : (Δ[1] : SSet.{u+1}) _⦋0⦌) :
      ∃ c : simplicialRightCone index ⟶ B,
        simplicialRightConeDiagram.app _ ≫ c = d ≫ evalAtVertex s B ∧ IsColimitDiagram c :=
    exists_colimitDiagram_functorSpaces _
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSimplicialSet d hex
  let p := (augmentedSimplicialObjectConeEquiv ((ihom (Δ[1] : SSet.{u+1})).obj B)).symm c
  have hp := (augmentedSimplicialObjectConeEquiv ((ihom (Δ[1] : SSet.{u+1})).obj B)).apply_symm_apply c
  refine ⟨p, ?_, (realizes_iff p).2 ?_⟩
  · have hbase : p.forget = d := by
      rw [← augmentedSimplicialObjectConeEquiv_inl, hp]
      exact hc
    rw [hbase]
    change SSet.uliftFunctor.map (ff.preimage _) ≫ e.hom = _
    rw [ff.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro i
    rw [hp]
    exact (isColimitDiagram_functorSimplicialSet_iff c (by rw [hc]; exact hex)).1 hcol
      (stdSimplex.obj₀Equiv.symm i)

set_option backward.isDefEq.respectTransparency false in
private theorem compare_realizations {B : SSet.{u}} {X : SSet.{max u v}}
    [X.Quasicategory] [(lift.{u,v}.obj B).Quasicategory]
    {L : lift.{u,v}.obj B ⟶ X} {R : X ⟶ lift.{u,v}.obj B}
    (adj : IsQuasicategoryLeftAdjoint L R) (ff : SimplicialMap.IsFullyFaithful R)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max u v})).obj X))
    (p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj B))
    (h : lift.map p.forget ≫ liftArrows B = indexIso.hom ≫ a.forget ≫ (ihom Δ[1]).map R)
    (ha : Realizes a) (hp : Realizes p) :
    AreHomotopic (uliftStdMapEquiv.{u,v} ⦋1⦌ B (augmentation p) ≫ L) (augmentation a) := by
  let j := indexIso.{u,v}
  let t := simplicialJoinBifunctor.map (j.hom ×ₘ 𝟙 (Δ[0] : SSet.{max u v}))
  let q := t ≫ augmentedSimplicialObjectConeEquiv _ a
  let r := liftCone.{u,v} (K := index) (augmentedSimplicialObjectConeEquiv _ p) ≫ liftArrows B
  have hr (i : Fin 2) : IsColimitDiagram (r ≫ arrowEndpoint _ i) := by
    unfold r
    rw [Category.assoc, IndAmbient.liftArrows_endpoint]
    have he := (IndAmbient.isColimitDiagram_liftCone_iff.{u,v} _).2 ((realizes_iff p).1 hp i)
    unfold liftCone at *
    rw [Functor.map_comp, ← Category.assoc] at he
    exact he
  have hq (i : Fin 2) : IsColimitDiagram (q ≫ arrowEndpoint X i) := by
    unfold q
    rw [Category.assoc]
    exact (isColimitDiagram_iff_of_iso j _).1 ((realizes_iff a).1 ha i)
  have hb : simplicialJoinInl (lift.obj index) Δ[0] ≫ r =
      simplicialJoinInl (lift.obj index) Δ[0] ≫ q ≫ (ihom Δ[1]).map R := by
    unfold r q t
    rw [← Category.assoc, ← Category.assoc _ (_ ≫ _) ((ihom Δ[1]).map R),
      ← Category.assoc (simplicialJoinInl _ _) (simplicialJoinBifunctor.map _),
      simplicialJoinInl_naturality, Category.assoc j.hom, augmentedSimplicialObjectConeEquiv_inl]
    change (simplicialRightConeDiagram.app _ ≫ liftCone _) ≫ liftArrows B = _
    rw [IndAmbient.liftCone_diagram, Category.assoc j.hom]
    change lift.map (simplicialJoinInl simplexCategoryNerve.op Δ[0] ≫ _) ≫ _ = _
    rw [augmentedSimplicialObjectConeEquiv_inl]
    exact h
  have e := compare_apex (K := lift.{u,v}.obj index) adj ff q r hb hq hr
  have hqa : component q (simplicialJoinInr _ Δ[0]) = augmentation a := by
    unfold component q t
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      augmentedSimplicialObjectConeEquiv_inr]
    rfl
  rw [hqa, show component r (simplicialJoinInr (lift.{u,v}.obj index) Δ[0]) = _ from lift_augmentation p] at e
  exact e

/-- The actual pointwise transformation, including its augmentation. -/
abbrev evaluate {S : SSet.{u+1}}
    (p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj
      (functorSimplicialSet S spaces.{u}))) (s : S _⦋0⦌) :=
  p ≫ (ihom Δ[1]).map (evalAtVertex s spaces.{u})

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation preserves the two given colimits, and all the evaluations
jointly detect them. This uses smallness of the simplex category, not of `S`. -/
theorem realizes_iff_evaluate {S : SSet.{u+1}}
    (p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj
      (functorSimplicialSet S spaces.{u}))) :
    Realizes p ↔ ∀ s, Realizes (evaluate p s) := by
  let : FunctorToTypes.Small.{u} index.{u+1} := small_index
  rw [realizes_iff]
  simp only [realizes_iff, isColimitDiagram_functorSpaces_iff (K := index.{u+1}),
    evaluate, augmentedSimplicialObjectConeEquiv_apply, Category.assoc, arrowEndpoint_postcomp]
  exact forall_comm

/-- Evaluation takes the actual apex component to the apex component. -/
theorem augmentation_evaluate {S : SSet.{u+1}}
    (p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj
      (functorSimplicialSet S spaces.{u}))) (s : S _⦋0⦌) :
    augmentation (evaluate p s) = augmentation p ≫ evalAtVertex s spaces.{u} :=
  component_map _ _ _

/-- Each evaluated transformation still satisfies the original degree bound. -/
theorem equivalences_evaluate {S : SSet.{u+1}}
    (p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj
      (functorSimplicialSet S spaces.{u}))) (s : S _⦋0⦌) (n : ℕ)
    (h : ∀ k ≤ n, IsEquivalenceEdge (term p k)) :
    ∀ k ≤ n, IsEquivalenceEdge (term (evaluate p s) k) := by
  let : (functorSimplicialSet S spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro k hk
  rw [show term (evaluate p s) k = term p k ≫ evalAtVertex s spaces.{u} from term_map p _ k]
  exact map_equivalence _ _ (h k hk)

set_option backward.isDefEq.respectTransparency false in
/-- First reduction of HTT Lemma 6.5.3.10. In the given presentation, lift
through the fully faithful right adjoint *before* realizing. The fresh
presheaf realizations have the same degree bound, and their realized arrow
maps to the original realized arrow up to equivalence. -/
theorem presheaf_replacement {X : SSet.{max (u+1) v}} (C : SSet.{u})
    {L : PresheafAmbient.presheaves.{u,v} C ⟶ X}
    {R : X ⟶ PresheafAmbient.presheaves.{u,v} C}
    (adj : IsQuasicategoryLeftAdjoint L R) (ff : SimplicialMap.IsFullyFaithful R)
    (lex : IsLeftExact L)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (n : ℕ) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    ∃ p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj (printedPresheaves C)),
      Realizes p ∧ (∀ k ≤ n, IsEquivalenceEdge (term p k)) ∧
      AreHomotopic (uliftStdMapEquiv.{u+1,v} ⦋1⦌ _ (augmentation p) ≫ L) (augmentation a) := by
  let : X.Quasicategory := lex.2.1
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨p, hp, hcol⟩ := replacement C R a
  refine ⟨p, hcol, ?_, compare_realizations (B := printedPresheaves C) adj ff a p hp ha hcol⟩
  intro k hk
  apply isEquivalenceEdge_of_ulift.{u+1,v}
  rw [lift_term p a R hp k]
  exact map_equivalence _ _ (h k hk)

/-- In any ∞-topos the given realization arrow is the reflection, up to
arrow equivalence, of one whose evaluations are actual realizations in
small spaces satisfying the same hypotheses. -/
theorem pointwise_replacement {X : SSet.{max (u+1) v}} (hX : IsInfinityTopos.{u,v} X)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (n : ℕ) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    ∃ C : SSet.{u}, C.Quasicategory ∧
      ∃ (L : PresheafAmbient.presheaves.{u,v} C ⟶ X)
        (R : X ⟶ PresheafAmbient.presheaves.{u,v} C),
        IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
        ∃ p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj (printedPresheaves C)),
          (∀ s, Realizes (evaluate p s) ∧ ∀ k ≤ n, IsEquivalenceEdge (term (evaluate p s) k)) ∧
          AreHomotopic (uliftStdMapEquiv.{u+1,v} ⦋1⦌ _ (augmentation p) ≫ L) (augmentation a) := by
  obtain ⟨C, hC, L, R, adj, ff, lex, _⟩ := hX
  obtain ⟨p, hp, he, e⟩ := presheaf_replacement C adj ff lex a ha n h
  exact ⟨C, hC, L, R, adj, ff, lex, p, fun s ↦
    ⟨(realizes_iff_evaluate p).1 hp s, equivalences_evaluate p s n he⟩, e⟩

end

end HigherToposTheory.RealizationLocalization
