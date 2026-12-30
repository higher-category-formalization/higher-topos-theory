module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ProjectiveCoconeComparison
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import HigherToposTheory.Chapter1.InjectiveDiagramModel
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# The injective cone comparison for HTT A.3.6.15 (conclusion)

The index of the limit is the opposite of the proper lower segment. We
compare the literal realized cone with a strict cone of bifibrant objects,
without assuming that objectwise replacement preserves injective fibrancy.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [IsLocallyPresentable.{u} M]
  {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

section Injective

variable {K : Type u} [SmallCategory K] [HasLimitsOfShape K M] {F : K ⥤ M}

set_option backward.isDefEq.respectTransparency false in
/-- Both `F` and an injective replacement of `RQF` are injectively fibrant
replacements of `QF`. Compare their actual legs on `Qc`, including the
weak equivalences at the apex. -/
theorem exists_injective_cone_comparison (c : Cone F) (hF : IsInjectivelyFibrant F) :
    ∃ (P : K ⥤ M) (i : F ⋙ (cofReplacement hI ⋙ fibReplacement hG) ⟶ P),
      IsInjectivelyFibrant P ∧ (∀ j, IsCofibrant (P.obj j) ∧ IsFibrant (P.obj j)) ∧
      (∀ j, WeakEquivalence (i.app j)) ∧
      (IsHomotopyLimit ((Cone.postcompose i).obj
        ((cofReplacement hI ⋙ fibReplacement hG).mapCone c)) → WeakEquivalence (limit.lift F c)) := by
  obtain ⟨N, _, _, _, _, hC, hW, hFib, _⟩ :=
    exists_injectiveDiagramModelCategory K M I G hI hG
  let : ModelCategory (K ⥤ M) := N
  let B := cofReplacement hI ⋙ fibReplacement hG
  let d := factorizationData (trivialCofibrations (K ⥤ M)) (fibrations (K ⥤ M))
    (terminal.from (F ⋙ B))
  let : IsFibrant d.Z := (fibration_iff _).2 (by
    rw [Subsingleton.elim (terminal.from d.Z) d.p]; exact d.hp)
  have hP := OriginalModelSmallColimits.isInjectivelyFibrant_of_isFibrant hFib d.Z
  have hi : ∀ j, WeakEquivalence (d.i.app j) :=
    (diagramWeakEquivalences_iff _).1 (hW ▸ d.hi.2)
  refine ⟨d.Z, d.i, hP, ?_, hi, ?_⟩
  · intro j
    let : IsCofibrant ((F ⋙ B).obj j) := ((bifibrantReplacement hI hG).obj (F.obj j)).property.1
    let : Cofibration (d.i.app j) := (injectiveCofibrations_iff _).1 (hC ▸ d.hi.1) j
    have h := injectiveFibrations_le_projectiveFibrations K M _ hP
    exact ⟨isCofibrant_of_cofibration (d.i.app j),
      (isFibrant_iff _).2 ((projectiveFibrations_iff _).1 h j)⟩
  · intro hc
    let Q := cofReplacement hI
    let S : InjectiveFibrantReplacement (F ⋙ Q) := ⟨F, Functor.whiskerLeft F (cofProjection hI),
      (diagramWeakEquivalences_iff _).2 (fun j ↦ (cofProjection_trivial hI (F.obj j)).2), hF⟩
    let T : InjectiveFibrantReplacement (F ⋙ Q) :=
      ⟨d.Z, Functor.whiskerLeft F (fibInclusion hI hG) ≫ d.i,
        (diagramWeakEquivalences_iff _).2 (fun j ↦ by
          let := (fibInclusion_trivial hI hG (F.obj j)).2
          let := hi j
          change WeakEquivalence ((fibInclusion hI hG).app (F.obj j) ≫ d.i.app j)
          infer_instance), hP⟩
    let R : InjectiveFibrantReplacement d.Z := ⟨d.Z, 𝟙 _,
      (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance), hP⟩
    let e := (Cone.postcompose d.i).obj (B.mapCone c)
    have he : WeakEquivalence (R.comparison e) :=
      (isHomotopyLimit_iff_of_injectiveReplacement hI hG _ R).1 hc
    have ht : WeakEquivalence (T.comparison (Q.mapCone c)) := by
      let := (fibInclusion_trivial hI hG c.pt).2
      have eq : T.comparison (Q.mapCone c) = (fibInclusion hI hG).app c.pt ≫ R.comparison e := by
        apply limit.hom_ext
        intro j
        rw [InjectiveFibrantReplacement.comparison, InjectiveFibrantReplacement.comparison,
          limit.lift_π, Category.assoc, limit.lift_π]
        change Q.map (c.π.app j) ≫ (fibInclusion hI hG).app (F.obj j) ≫ d.i.app j =
          _ ≫ (B.map (c.π.app j) ≫ d.i.app j) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, (fibInclusion hI hG).naturality, Category.assoc]
        rfl
      rw [eq]; infer_instance
    have hs := (isHomotopyLimit_iff_of_injectiveReplacement hI hG (Q.mapCone c) S).1
      ((isHomotopyLimit_iff_of_injectiveReplacement hI hG _ T).2 ht)
    let := (cofProjection_trivial hI c.pt).2
    apply weakEquivalence_of_precomp_of_fac (f := (cofProjection hI).app c.pt)
      (fg := S.comparison (Q.mapCone c))
    apply limit.hom_ext
    intro j
    rw [Category.assoc, limit.lift_π, InjectiveFibrantReplacement.comparison, limit.lift_π]
    exact ((cofProjection hI).naturality (c.π.app j)).symm

end Injective

variable {J : Type u} [PartialOrder J]

/-- Reverse the chains of raised labels and lower each label in the opposite
category. The inverse raises labels before reversing the chains. -/
def raisedOppositeNerveIso (J : Type u) [PartialOrder J] :
    (nerve (Raised.{u,u+1} J)).op ≅ (SSet.uliftFunctor.{u+1,u}).obj (nerve Jᵒᵖ) :=
  let up : J ⥤ Raised.{u,u+1} J :=
    (show Monotone (ULift.up : J → Raised.{u,u+1} J) from fun _ _ h ↦ h).functor
  (nerveOpIso _).symm ≪≫ NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (x ⋙ lower.op)
      invFun := fun x ↦ x.down ⋙ up.op
      left_inv := fun _ ↦ nerve.ext_of_isThin rfl
      right_inv := fun _ ↦ ULift.ext (nerve.ext_of_isThin rfl) }) (fun _ ↦ rfl)

private abbrev LeftIndex (J : Type u) [PartialOrder J] := Join (ULift.{u} (Fin 1)) Jᵒᵖ

private def lowerLeftCone (J : Type u) [PartialOrder J] :
    (Raised.{u,u+1} J ⋆ ULift.{u+1} (Fin 1))ᵒᵖ ⥤ LeftIndex J :=
  (Join.mkFunctor (lower ⋙ (Join.inclRight (ULift.{u} (Fin 1)) Jᵒᵖ).rightOp)
    ((Functor.const (ULift.{u+1} (Fin 1))).obj (op (Join.left (ULift.up 0) : LeftIndex J)))
    { app := fun p ↦ (Join.edge _ _).op
      naturality := by intros; apply Quiver.Hom.unop_inj; apply Subsingleton.elim (α := PUnit) }).leftOp

private def lowerLeftConeNerve (J : Type u) [PartialOrder J] :
    nerve (Raised.{u,u+1} J ⋆ ULift.{u+1} (Fin 1))ᵒᵖ ⟶
      (SSet.uliftFunctor.{u+1,u}).obj (nerve (LeftIndex J)) where
  app _ := ↾fun σ ↦ ULift.up (σ ⋙ lowerLeftCone J)
  naturality _ _ _ := rfl

private theorem leftConeNerve_ext {X : SSet.{u+1}}
    {f g : X ⟶ (SSet.uliftFunctor.{u+1,u}).obj (nerve (LeftIndex J))}
    (h : ∀ z : X _⦋0⦌, f.app _ z = g.app _ z) : f = g := by
  let : Quiver.IsThin (LeftIndex J) := by
    intro x y
    cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance
  ext n σ
  apply ULift.ext
  apply nerve.ext_of_isThin
  funext k
  let ι := SimplexCategory.const ⦋0⦌ n.unop k
  have e := ConcreteCategory.congr_hom (f.naturality ι.op) σ
  have e' := ConcreteCategory.congr_hom (g.naturality ι.op) σ
  exact congrArg (fun t : ((SSet.uliftFunctor.{u+1,u}).obj (nerve (LeftIndex J))) _⦋0⦌ ↦ t.down.obj 0)
    (e.symm.trans ((h (X.map ι.op σ)).trans e'))

set_option backward.isDefEq.respectTransparency false in
private theorem liftedLeftConeIso_apex (K : Type u) [SmallCategory K] :
    simplicialLeftConePoint.app ((SSet.uliftFunctor.{u+1,u}).obj (nerve K)) ≫
      (liftedLeftConeIso K).inv =
    (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u+1,u}).map
      ((stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclLeft (ULift.{u} (Fin 1)) K)) := by
  have h : simplicialLeftConePoint.app (nerve K) ≫ (ordinaryLeftConeIso K).inv =
      (stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclLeft (ULift.{u} (Fin 1)) K) := by
    change simplicialJoinInl Δ[0] (nerve K) ≫
      (simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve K)) ≫ _) = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact congrArg ((stdSimplex.isoNerve 0).hom ≫ ·) (nerveJoinIso_inl _ _)
  rw [← h, Iso.comp_inv_eq, Category.assoc, liftedLeftConeIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc ((SSet.uliftFunctor.{u+1,u}).map _), ← Functor.map_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.trans_hom,
    ← Category.assoc ((SSet.uliftFunctor.{u+1,u}).map _)]
  change _ = _ ≫ ((SSet.uliftFunctor.{u+1,u}).map
    (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] (nerve K)) ≫ _) ≫ _
  erw [uliftJoinIso_inl Δ[0] (nerve K), Iso.eq_inv_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
    (uliftStdIso.{u,u+1} ⦋0⦌).hom (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj (nerve K)))).symm

private theorem opposite_apex {K X : SSet.{u}} (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialJoinInl Δ[0] K.op ≫ oppositeCoconeDiagram f =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInr K Δ[0] ≫ f) := by
  have h : simplicialJoinInl Δ[0] K.op ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInr K Δ[0]) := by
    erw [Iso.comp_inv_eq, Category.assoc]
    exact (congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·)
      (oppositeUnderJoinSimplexIso_free K ⦋0⦌) |>.trans (Iso.inv_hom_id_assoc _ _)).symm
  erw [oppositeCoconeDiagram, ← Category.assoc, h, Category.assoc]

private theorem leftConeChart_eq (J : Type u) [PartialOrder J] :
    coconeChartOp (Raised.{u,u+1} J) ≫ lowerLeftConeNerve J =
      simplicialLeftConeFunctor.map (raisedOppositeNerveIso J).hom ≫ (liftedLeftConeIso Jᵒᵖ).inv := by
  let K := Raised.{u,u+1} J
  let f := coconeChart K
  change (oppositeCoconeDiagram f ≫ (nerveOpIso _).inv) ≫ _ = _
  rw [Category.assoc]
  apply leftConeNerve_ext
  intro z
  rcases simplicialJoin_vertex_mem_range Δ[0] (nerve K).op z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · change (simplicialJoinInl Δ[0] (nerve K).op ≫ oppositeCoconeDiagram f ≫
      (nerveOpIso _).inv ≫ lowerLeftConeNerve J).app _ x =
      (simplicialLeftConePoint.app (nerve K).op ≫ simplicialLeftConeFunctor.map
        (raisedOppositeNerveIso J).hom ≫ (liftedLeftConeIso Jᵒᵖ).inv).app _ x
    rw [← Category.assoc, opposite_apex, ← Category.assoc (simplicialLeftConePoint.app _),
      ← simplicialLeftConePoint.naturality, Category.assoc (((Functor.const SSet).obj Δ[0]).map _),
      liftedLeftConeIso_apex]
    have he : simplicialJoinInr (nerve K) Δ[0] ≫ f =
        SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex K)) := OrdinaryRightCone.nerveIso_inv_apex K
    rw [he]
    exact ULift.ext (ComposableArrows.ext₀ (congrArg (Join.left (D := Jᵒᵖ)) (Subsingleton.elim _ _)))
  · change (simplicialJoinInr Δ[0] (nerve K).op ≫ oppositeCoconeDiagram f ≫
      (nerveOpIso _).inv ≫ lowerLeftConeNerve J).app _ x =
      (simplicialLeftConeDiagram.app (nerve K).op ≫ simplicialLeftConeFunctor.map
        (raisedOppositeNerveIso J).hom ≫ (liftedLeftConeIso Jᵒᵖ).inv).app _ x
    rw [← Category.assoc, oppositeCoconeDiagram_restrict,
      ← Category.assoc (simplicialLeftConeDiagram.app _), ← simplicialLeftConeDiagram.naturality,
      Category.assoc, ← liftedLeftConeIso_base, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have he : simplicialJoinInl (nerve K) Δ[0] ≫ f = nerveMap (OrdinaryRightCone.incl K) :=
      OrdinaryRightCone.nerveIso_inv_base K
    rw [he]
    exact ULift.ext (ComposableArrows.ext₀ rfl)

variable [EnrichedOrdinaryCategory SSet.{u} M]

private def raisedCone {E : Type (u+1)} [SmallCategory E] {F : Jᵒᵖ ⥤ E} (c : Cone F) :
    simplicialLeftCone (nerve (Raised.{u,u+1} J)).op ⟶ nerve E :=
  oppositeCoconeDiagram (nerveCoconeDiagram (coconeRightOpOfCone (c.whisker lower.{u,u+1}.op))) ≫
    (nerveOpIso Eᵒᵖ).inv ≫ nerveMap (unopUnop E)

set_option backward.isDefEq.respectTransparency false in
private theorem raisedCone_eq {E : Type (u+1)} [SmallCategory E] {F : Jᵒᵖ ⥤ E} (c : Cone F) :
    raisedCone c = coconeChartOp (Raised.{u,u+1} J) ≫
      nerveMap (lowerLeftCone J ⋙ ordinaryLeftConeExtension.{u,u+1} c) := by
  rw [raisedCone, oppositeCoconeDiagram_eq_coconeChartOp]
  congr 2
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x with | op x => cases x <;> rfl)
    (fun x y f ↦ ?_)
  cases x with | op x =>
    cases y with | op y =>
      obtain ⟨f⟩ := f
      cases f <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsLocallyPresentable.{u} M] in
private theorem raised_bifibrantConeNerve {F : Jᵒᵖ ⥤ BifibrantObject M} (c : Cone F) :
    raisedCone ((liftedBifibrantOrdinary M).mapCone c) ≫
      ordinaryToSimplicialNerve (BifibrantOrdinary M) =
    simplicialLeftConeFunctor.map (raisedOppositeNerveIso J).hom ≫ bifibrantConeNerve c := by
  rw [raisedCone_eq, bifibrantConeNerve, strictConeNerve,
    ← Category.assoc (simplicialLeftConeFunctor.map _), ← leftConeChart_eq, Category.assoc,
    Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual opposite cone, with the same legs and apex, in the strict
left-cone chart. In particular, reversing the base does not reverse `M`. -/
theorem realizeCone_bifibrantRealization {F : Jᵒᵖ ⥤ M} (c : Cone F) :
    realizeCone.{u+1,u,u} (c.whisker lower.{u,u+1}.op) (bifibrantRealization hI hG) =
    simplicialLeftConeFunctor.map (raisedOppositeNerveIso J).hom ≫
      bifibrantConeNerve ((bifibrantReplacement hI hG).mapCone c) := by
  let L : AsSmall.{u+1} M ⥤ BifibrantOrdinary M :=
    AsSmall.down ⋙ bifibrantReplacement hI hG ⋙ liftedBifibrantOrdinary M
  change raisedCone (AsSmall.up.{u,u+1,u+1}.mapCone c) ≫ nerveMap L ≫
    ordinaryToSimplicialNerve (BifibrantOrdinary M) = _
  rw [← raised_bifibrantConeNerve, raisedCone_eq, raisedCone_eq, Category.assoc,
    ← Category.assoc (nerveMap _), nerveMap_comp_nerveMap, Category.assoc]
  congr 3
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x with | op x => cases x <;> rfl)
    (fun x y f ↦ ?_)
  cases x with | op x =>
    cases y with | op y =>
      obtain ⟨f⟩ := f
      cases f <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      · rfl
      · exact L.map_id _
      · rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsLocallyPresentable.{u} M] in
/-- Compatibility on the crossing arrows gives an equivalence of the entire
cones, not just of the two base diagrams. -/
theorem functionSpaceIsoClass_raised_bifibrantConeNerve_eq
    (hM : IsSimplicialModelCategory.{u} M) {F F' : Jᵒᵖ ⥤ BifibrantObject M}
    {c : Cone F} {c' : Cone F'} (p : F ⟶ F') (a : c.pt ⟶ c'.pt)
    (w : ∀ j, c.π.app j ≫ p.app j = a ≫ c'.π.app j)
    (hp : ∀ j, WeakEquivalence (p.app j).hom) (ha : WeakEquivalence a.hom) :
    functionSpaceIsoClass (simplicialLeftConeFunctor.map (raisedOppositeNerveIso J).hom ≫
      bifibrantConeNerve c) =
    functionSpaceIsoClass (simplicialLeftConeFunctor.map (raisedOppositeNerveIso J).hom ≫
      bifibrantConeNerve c') := by
  let : (modelBifibrantNerve.{u,u+1,u} M).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} M hM
  rw [← raised_bifibrantConeNerve, ← raised_bifibrantConeNerve, raisedCone, raisedCone]
  simp only [Category.assoc]
  let L := liftedBifibrantOrdinary M
  let β := Functor.whiskerLeft lower.{u,u+1}.op (Functor.whiskerRight p L)
  symm
  refine functionSpaceIsoClass_oppositeCoconeDiagram_eq β.rightOp (L.map a).op ?_ _ ?_ ?_
  · intro j
    apply Quiver.Hom.unop_inj
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (w (op j.down)).symm).trans (L.map_comp _ _))
  · intro j
    let := hp (op j.down)
    exact isIso_bifibrantEdge hM (p.app (op j.down))
  · exact isIso_bifibrantEdge hM a

/-- Reverse direction of #3365's strict recognition, restricted to the
opposite poset indices used here. -/
@[expose] def StrictLimitReflection (M : Type (u+1)) [Category.{u} M] [ModelCategory M]
    [EnrichedOrdinaryCategory SSet.{u} M] : Prop :=
  ∀ (J : Type u) [PartialOrder J] [HasLimitsOfShape Jᵒᵖ M] (F : Jᵒᵖ ⥤ M),
    IsInjectivelyFibrant F →
    ∀ (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) (c : Cone F)
      (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
      IsLimitDiagram (bifibrantConeNerve (pointwiseBifibrantCone h c hc)) → IsHomotopyLimit c

omit [EnrichedOrdinaryCategory SSet.{u} M] in
/-- The ordinary replacement at the cone point is bifibrant. -/
theorem replacement_bifibrant (X : M) :
    IsCofibrant ((cofReplacement hI ⋙ fibReplacement hG).obj X) ∧
    IsFibrant ((cofReplacement hI ⋙ fibReplacement hG).obj X) :=
  ((bifibrantReplacement hI hG).obj X).property

set_option backward.isDefEq.respectTransparency false in
/-- An objectwise weak equivalence out of the replacement diagram lets us
check the literal cone in the strict chart. The apex stays fixed. -/
theorem isLimitDiagram_realizeCone_iff_of_pointwiseWeakEquivalence
    (hM : IsSimplicialModelCategory.{u} M) {F P : Jᵒᵖ ⥤ M} (c : Cone F)
    (i : F ⋙ (cofReplacement hI ⋙ fibReplacement hG) ⟶ P)
    (hB : ∀ j, IsCofibrant (P.obj j) ∧ IsFibrant (P.obj j)) (hi : ∀ j, WeakEquivalence (i.app j)) :
    IsLimitDiagram (realizeCone.{u+1,u,u} (c.whisker lower.{u,u+1}.op)
      (bifibrantRealization hI hG)) ↔
    IsLimitDiagram (bifibrantConeNerve (pointwiseBifibrantCone hB
      ((Cone.postcompose i).obj ((cofReplacement hI ⋙ fibReplacement hG).mapCone c))
      (replacement_bifibrant hI hG c.pt))) := by
  let B := bifibrantReplacement hI hG
  let d := (Cone.postcompose i).obj ((cofReplacement hI ⋙ fibReplacement hG).mapCone c)
  have ha : IsCofibrant d.pt ∧ IsFibrant d.pt := (B.obj c.pt).property
  let e := pointwiseBifibrantCone hB d ha
  let β : F ⋙ B ⟶ pointwiseBifibrantDiagram P hB :=
    { app := fun j ↦ ObjectProperty.homMk (i.app j)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (i.naturality f) }
  have h := functionSpaceIsoClass_raised_bifibrantConeNerve_eq hM
    (c := B.mapCone c) (c' := e) β (𝟙 e.pt) (fun _ ↦ (Category.id_comp _).symm)
    hi (show WeakEquivalence (𝟙 d.pt) by infer_instance)
  let : (modelBifibrantNerve.{u,u+1,u} M).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} M hM
  rw [realizeCone_bifibrantRealization]
  exact (isLimitDiagram_iff_of_coneEquivalence _ _ h).trans
    (isLimitDiagram_iff_of_iso (raisedOppositeNerveIso J) (bifibrantConeNerve e)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Test 3 for the original realized cone from strict limit reflection. -/
theorem weakEquivalence_lift_of_strictLimitReflection
    (hM : IsSimplicialModelCategory.{u} M) (test : StrictLimitReflection M)
    [HasLimitsOfShape Jᵒᵖ M] {F : Jᵒᵖ ⥤ M} (c : Cone F) (hF : IsInjectivelyFibrant F)
    (hc : IsLimitDiagram (realizeCone.{u+1,u,u} (c.whisker lower.{u,u+1}.op)
      (bifibrantRealization hI hG))) : WeakEquivalence (limit.lift F c) := by
  obtain ⟨P, i, hP, hB, hi, hd⟩ := exists_injective_cone_comparison hI hG c hF
  exact hd (test J P hP hB _ (replacement_bifibrant hI hG c.pt)
    ((isLimitDiagram_realizeCone_iff_of_pointwiseWeakEquivalence hI hG hM c i hB hi).1 hc))

end

end HigherToposTheory.WeakExponentialLimit
