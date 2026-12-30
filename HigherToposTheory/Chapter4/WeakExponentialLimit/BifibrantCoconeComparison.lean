module

public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Comparing realized and strict bifibrant cocones for HTT A.3.6.15 (iv)

The realization raises the indexing poset before taking the nerve. The strict
cocone of §4.2.4 instead raises its nerve. We identify the two joined maps,
including the legs, not only their restrictions to the base and the apex.
This does not assert that objectwise replacement preserves projective cofibrancy.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section


variable {J : Type u} [PartialOrder J]

/-- Raise the labels of a chain, or equivalently raise the entire chain. -/
def raisedNerveIso (J : Type u) [PartialOrder J] : nerve (Raised.{u,u+1} J) ≅ (SSet.uliftFunctor.{u+1,u}).obj (nerve J) :=
  let up : J ⥤ Raised.{u,u+1} J :=
    (show Monotone (ULift.up : J → Raised.{u,u+1} J) from fun _ _ h ↦ h).functor
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (x ⋙ lower)
      invFun := fun x ↦ x.down ⋙ up
      left_inv := fun _ ↦ nerve.ext_of_isThin rfl
      right_inv := fun _ ↦ ULift.ext (nerve.ext_of_isThin rfl) }) (fun _ ↦ rfl)

private def lowerRightCone (J : Type u) [PartialOrder J] :
    OrdinaryRightCone (Raised.{u,u+1} J) ⥤ OrdinaryRightCone J :=
  Join.mapPair lower ((Functor.const _).obj (ULift.up 0))

private def lowerRightConeNerve (J : Type u) [PartialOrder J] :
    nerve (OrdinaryRightCone (Raised.{u,u+1} J)) ⟶ (SSet.uliftFunctor.{u+1,u}).obj (nerve (OrdinaryRightCone J)) where
  app _ := ↾fun σ ↦ ULift.up (σ ⋙ lowerRightCone J)
  naturality _ _ _ := rfl

private theorem rightConeNerve_ext {X : SSet.{u+1}}
    {f g : X ⟶ (SSet.uliftFunctor.{u+1,u}).obj (nerve (OrdinaryRightCone J))}
    (h : ∀ z : X _⦋0⦌, f.app _ z = g.app _ z) : f = g := by
  let : Quiver.IsThin (OrdinaryRightCone J) := by
    intro x y
    cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance
  ext n σ
  apply ULift.ext
  apply nerve.ext_of_isThin
  funext k
  let ι := SimplexCategory.const ⦋0⦌ n.unop k
  have e := ConcreteCategory.congr_hom (f.naturality ι.op) σ
  have e' := ConcreteCategory.congr_hom (g.naturality ι.op) σ
  exact congrArg (fun t : ((SSet.uliftFunctor.{u+1,u}).obj (nerve (OrdinaryRightCone J))) _⦋0⦌ ↦ t.down.obj 0)
    (e.symm.trans ((h (X.map ι.op σ)).trans e'))

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRightConeIso_apex (J : Type u) [PartialOrder J] :
    simplicialRightConePoint.app ((SSet.uliftFunctor.{u+1,u}).obj (nerve J)) ≫ (liftedRightConeIso J).inv =
      (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u+1,u}).map
        (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex J)) : Δ[0] ⟶ _) := by
  rw [Iso.comp_inv_eq, Category.assoc, liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc ((SSet.uliftFunctor.{u+1,u}).map _), ← Functor.map_comp, OrdinaryRightCone.nerveIso_hom_apex]
  change _ = _ ≫ (SSet.uliftFunctor.{u+1,u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve J) Δ[0]) ≫ _
  rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc ((SSet.uliftFunctor.{u+1,u}).map _), uliftJoinIso_inr]
  rw [Iso.eq_inv_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj (nerve J))) (uliftStdIso.{u,u+1} ⦋0⦌).hom).symm

/-- Compatibility of the two categorical-join charts. The *target* here is
thin; there is no thinness assumption on the model or its coherent nerve. -/
private theorem rightConeChart_eq (J : Type u) [PartialOrder J] :
    coconeChart (Raised.{u,u+1} J) ≫ lowerRightConeNerve J =
      simplicialRightConeFunctor.map (raisedNerveIso J).hom ≫ (liftedRightConeIso J).inv := by
  change (OrdinaryRightCone.nerveIso (Raised.{u,u+1} J)).inv ≫ _ = _
  apply rightConeNerve_ext
  intro z
  rcases simplicialJoin_vertex_mem_range (nerve (Raised.{u,u+1} J)) Δ[0] z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · change (simplicialRightConeDiagram.app _ ≫ (OrdinaryRightCone.nerveIso (Raised.{u,u+1} J)).inv ≫
      lowerRightConeNerve J).app _ x = (simplicialRightConeDiagram.app _ ≫
        simplicialRightConeFunctor.map (raisedNerveIso J).hom ≫ (liftedRightConeIso J).inv).app _ x
    rw [OrdinaryRightCone.nerveIso_inv_base_assoc, ← Category.assoc (simplicialRightConeDiagram.app _),
      ← simplicialRightConeDiagram.naturality, Category.assoc, ← liftedRightConeIso_base,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact ULift.ext (ComposableArrows.ext₀ rfl)
  · change (simplicialRightConePoint.app _ ≫ (OrdinaryRightCone.nerveIso (Raised.{u,u+1} J)).inv ≫
      lowerRightConeNerve J).app _ x = (simplicialRightConePoint.app _ ≫
        simplicialRightConeFunctor.map (raisedNerveIso J).hom ≫ (liftedRightConeIso J).inv).app _ x
    rw [OrdinaryRightCone.nerveIso_inv_apex_assoc, ← Category.assoc (simplicialRightConePoint.app _),
      ← simplicialRightConePoint.naturality, Category.assoc, liftedRightConeIso_apex]
    exact ULift.ext (ComposableArrows.ext₀ rfl)

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [EnrichedOrdinaryCategory SSet.{u} M] [IsLocallyPresentable.{u} M]
  {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

/-- The realized ordinary diagram is precisely the nerve of the strict
bifibrant replacement diagram, in every simplicial degree. -/
theorem realizeFunctor_bifibrantRealization (F : J ⥤ M) :
    realizeFunctor.{u+1,u,u} (lower.{u,u+1} ⋙ F) (bifibrantRealization hI hG) =
      (raisedNerveIso J).hom ≫ bifibrantDiagramNerve (F ⋙ bifibrantReplacement hI hG) := by
  ext n σ
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsLocallyPresentable.{u} M] in
private theorem raised_bifibrantCoconeNerve {F : J ⥤ BifibrantObject M} (c : Cocone F) :
    nerveCoconeDiagram (((liftedBifibrantOrdinary M).mapCocone c).whisker lower.{u,u+1}) ≫
        ordinaryToSimplicialNerve (BifibrantOrdinary M) =
      simplicialRightConeFunctor.map (raisedNerveIso J).hom ≫ bifibrantCoconeNerve c := by
  let d := (liftedBifibrantOrdinary M).mapCocone c
  have eq : coconeJoinExtension ((Functor.const (ULift.{u+1} (Fin 1))).obj (d.whisker lower.{u,u+1})) =
      lowerRightCone J ⋙ ordinaryRightConeExtension.{u,u+1} d := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
    cases f <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl
  rw [nerveCoconeDiagram_eq_coconeChart, eq, bifibrantCoconeNerve, strictCoconeNerve,
    ← Category.assoc (simplicialRightConeFunctor.map _), ← rightConeChart_eq, Category.assoc]
  rw [Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The same comparison on the whole right cone, with the same change of
index. On crossing arrows the functor equality uses the actual cocone legs. -/
theorem realizeCocone_bifibrantRealization {F : J ⥤ M} (c : Cocone F) :
    realizeCocone.{u+1,u,u} (c.whisker lower.{u,u+1}) (bifibrantRealization hI hG) =
      simplicialRightConeFunctor.map (raisedNerveIso J).hom ≫
        bifibrantCoconeNerve ((bifibrantReplacement hI hG).mapCocone c) := by
  rw [realizeCocone, bifibrantRealization, ← Category.assoc, nerveCoconeDiagram_comp_nerveMap]
  exact raised_bifibrantCoconeNerve ((bifibrantReplacement hI hG).mapCocone c)

set_option backward.isDefEq.respectTransparency false in
omit [IsLocallyPresentable.{u} M] in
/-- Objectwise weak equivalences of strict bifibrant cocones give equivalent
maps on the whole raised right cone. The crossing arrows commute by `w`. -/
theorem functionSpaceIsoClass_raised_bifibrantCoconeNerve_eq
    (hM : IsSimplicialModelCategory.{u} M) {F F' : J ⥤ BifibrantObject M}
    {c : Cocone F} {c' : Cocone F'} (p : F ⟶ F') (a : c.pt ⟶ c'.pt)
    (w : ∀ j, c.ι.app j ≫ a = p.app j ≫ c'.ι.app j)
    (hp : ∀ j, WeakEquivalence (p.app j).hom) (ha : WeakEquivalence a.hom) :
    functionSpaceIsoClass (simplicialRightConeFunctor.map (raisedNerveIso J).hom ≫
      bifibrantCoconeNerve c) =
    functionSpaceIsoClass (simplicialRightConeFunctor.map (raisedNerveIso J).hom ≫
      bifibrantCoconeNerve c') := by
  let : (modelBifibrantNerve.{u,u+1,u} M).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} M hM
  rw [← raised_bifibrantCoconeNerve, ← raised_bifibrantCoconeNerve]
  let L := liftedBifibrantOrdinary M
  refine functionSpaceIsoClass_nerveCoconeDiagram_eq
    (Functor.whiskerLeft lower.{u,u+1} (Functor.whiskerRight p L)) (L.map a) ?_ _ ?_ ?_
  · intro j
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (w j.down)).trans (L.map_comp _ _))
  · intro j
    let := hp j.down
    exact isIso_bifibrantEdge hM (p.app j.down)
  · exact isIso_bifibrantEdge hM a

/-- Reindexing here is an isomorphism, so the map comparison transfers
colimit recognition in either direction. -/
theorem isColimitDiagram_bifibrantRealization_iff
    {F : J ⥤ M} (c : Cocone F) :
    IsColimitDiagram (realizeCocone.{u+1,u,u} (c.whisker lower.{u,u+1})
      (bifibrantRealization hI hG)) ↔
    IsColimitDiagram (bifibrantCoconeNerve ((bifibrantReplacement hI hG).mapCocone c)) := by
  rw [realizeCocone_bifibrantRealization]
  exact (isColimitDiagram_iff_of_iso (raisedNerveIso J) _).symm

/-- The vertex is the actual replaced object. -/
theorem bifibrantRealization_obj (X : M) :
    ((bifibrantRealization hI hG).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj X))).obj
      ⟨⟨0⟩⟩ = ULift.up ((bifibrantReplacement hI hG).obj X) := by rfl

/-- The tip of the realized cocone is the replacement of its original apex. -/
theorem realizeCocone_bifibrantRealization_apex {F : J ⥤ M} (c : Cocone F) :
    (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫
      realizeCocone.{u+1,u,u} (c.whisker lower.{u,u+1}) (bifibrantRealization hI hG))).obj
      ⟨⟨0⟩⟩ = ULift.up ((bifibrantReplacement hI hG).obj c.pt) := by
  rw [realizeCocone_inr, SSet.yonedaEquiv_const]
  exact bifibrantRealization_obj hI hG c.pt

set_option backward.isDefEq.respectTransparency false in
/-- The arrow is the coherent edge of the enriched vertex of the replacement
morphism, not just its class in the homotopy category. -/
theorem bifibrantRealization_map {X Y : M} (f : X ⟶ Y) :
    SSet.yonedaEquiv.symm ((bifibrantRealization hI hG).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map f))) =
    ((coherentNerveEdgeEquiv (C := bifibrantSimplicialCategory.{u,u+1,u,0} M)
      (ULift.up ((bifibrantReplacement hI hG).obj X))
      (ULift.up ((bifibrantReplacement hI hG).obj Y))).symm
        (ULift.up ((eHomEquiv SSet.{u} ((bifibrantReplacement hI hG).map f).hom).app
          (op ⦋0⦌) PUnit.unit))).val := by
  rw [bifibrantRealization, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₁]
  exact congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr
    (coherentNerveEdgeEquiv_bifibrantCoherentEdge ((bifibrantReplacement hI hG).map f)))

/-- Reading the comparison on an individual leg gives the replacement of
that leg. -/
theorem realizeCocone_bifibrantRealization_leg {F : J ⥤ M} (c : Cocone F) (j : J) :
    ordinaryNerveCoconeLeg (ULift.up.{u+1} j) ≫
      realizeCocone.{u+1,u,u} (c.whisker lower.{u,u+1}) (bifibrantRealization hI hG) =
    ((coherentNerveEdgeEquiv (C := bifibrantSimplicialCategory.{u,u+1,u,0} M)
      (ULift.up ((bifibrantReplacement hI hG).obj (F.obj j)))
      (ULift.up ((bifibrantReplacement hI hG).obj c.pt))).symm
        (ULift.up ((eHomEquiv SSet.{u} ((bifibrantReplacement hI hG).map (c.ι.app j)).hom).app
          (op ⦋0⦌) PUnit.unit))).val := by
  rw [← bifibrantRealization_map]
  apply SSet.yonedaEquiv.injective
  rw [realizeCocone_leg, Equiv.apply_symm_apply]
  rfl

end

end HigherToposTheory.WeakExponentialLimit
