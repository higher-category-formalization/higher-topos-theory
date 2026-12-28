module

import all HigherToposTheory.Chapter7.VerdierMarkedSource
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.OriginalRefinementComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter6.ConnectivityUniverseLift
import HigherToposTheory.Chapter5.Filtered
import all HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.NerveJoin

/-! Send the strict acyclic marked triangles to the actual completed source slice. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison
open CoherentHypercoverIndex
attribute [local instance] CategoryTheory.uliftCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private abbrev MarkedSource :=
  VerdierClasses.Marked (A := HypercoverIndex.ObjectClass.split J X) a

private abbrev strictMarkedForget : (MarkedSource a)ᵒᵖ ⥤ (CoherentHypercoverIndex.KanIndex (HypercoverIndex.ObjectClass.split J X))ᵒᵖ :=
  ((ObjectProperty.ι _) ⋙ Over.forget a).op

private def markComparison : (Functor.const (MarkedSource a)ᵒᵖ).obj (op (complete a)) ⟶
    strictMarkedForget a where
  app j := Quiver.Hom.op j.unop.obj.hom
  naturality j k f := by
    change 𝟙 _ ≫ Quiver.Hom.op k.unop.obj.hom =
      Quiver.Hom.op j.unop.obj.hom ≫ Quiver.Hom.op f.unop.hom.left
    rw [Category.id_comp, ← op_comp, Over.w f.unop.hom]

private abbrev Pt := ULift.{u + 1} (Discrete PUnit.{u + 1})
private abbrev pt : Pt.{u} := ⟨⟨PUnit.unit⟩⟩

private def strictMarkConeFunctor : Join Pt.{u} (MarkedSource a)ᵒᵖ ⥤ (CoherentHypercoverIndex.KanIndex (HypercoverIndex.ObjectClass.split J X))ᵒᵖ :=
  Join.mkFunctor ((Functor.const Pt.{u}).obj (op (complete a))) (strictMarkedForget a)
    (Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) (markComparison a))

private abbrev ordinaryIndexMap : nerve ((CoherentHypercoverIndex.KanIndex (HypercoverIndex.ObjectClass.split J X))ᵒᵖ) ⟶ comparisonIndex J X :=
  ordinaryToSimplicialNerve ((CoherentHypercoverIndex.KanIndex (HypercoverIndex.ObjectClass.split J X))ᵒᵖ) ≫ (simplicialNerveOppositeIso (CoherentHypercoverIndex.KanIndex (HypercoverIndex.ObjectClass.split J X))).inv

private def strictMarkJoin :
    simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (MarkedSource a)ᵒᵖ) ⟶ comparisonIndex J X :=
  simplicialJoinBifunctor.map (SSet.const (nerveVertex pt.{u}) ×ₘ 𝟙 _) ≫
    (nerveJoinIso Pt.{u} (MarkedSource a)ᵒᵖ).inv ≫ nerveMap (strictMarkConeFunctor a) ≫
      ordinaryIndexMap

private theorem strictMarkJoin_left :
    simplicialJoinInl _ _ ≫ strictMarkJoin a = SSet.const (refinementStage a) := by
  rw [strictMarkJoin, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _)]
  have h := LeanFormalizations.Quasicategories.nerveJoinIso_inl Pt.{u} (MarkedSource a)ᵒᵖ
  have he : simplicialJoinInl (nerve Pt.{u}) (nerve (MarkedSource a)ᵒᵖ) ≫
      (nerveJoinIso Pt.{u} (MarkedSource a)ᵒᵖ).inv = nerveMap (Join.inclLeft Pt.{u} (MarkedSource a)ᵒᵖ) := h
  rw [he, SSet.const_comp]
  rfl

private theorem strictMarkJoin_right :
    simplicialJoinInr _ _ ≫ strictMarkJoin a = nerveMap (strictMarkedForget a) ≫ ordinaryIndexMap := by
  rw [strictMarkJoin, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _)]
  have h := LeanFormalizations.Quasicategories.nerveJoinIso_inr Pt.{u} (MarkedSource a)ᵒᵖ
  have he : simplicialJoinInr (nerve Pt.{u}) (nerve (MarkedSource a)ᵒᵖ) ≫
      (nerveJoinIso Pt.{u} (MarkedSource a)ᵒᵖ).inv = nerveMap (Join.inclRight Pt.{u} (MarkedSource a)ᵒᵖ) := h
  rw [he, Category.id_comp, ← Category.assoc]
  rfl

private abbrev LiftIndex := SSet.uliftFunctor.{u + 2, u + 1}
private abbrev MarkedSourceNerve := LiftIndex.obj (nerve (MarkedSource a)ᵒᵖ)

private def liftedStrictMarkJoin :
    simplicialJoin (Δ[0] : SSet.{u + 2}) (MarkedSourceNerve a) ⟶ largeComparisonIndex J X :=
  (uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ (nerve (MarkedSource a)ᵒᵖ)).inv ≫
    LiftIndex.map (strictMarkJoin a)

private theorem liftedStrictMarkJoin_left :
    simplicialJoinInl _ _ ≫ liftedStrictMarkJoin a = SSet.const (originalLiftedStage a) := by
  rw [liftedStrictMarkJoin, ← Category.assoc]
  have h := uliftStdJoinIso_inl.{u + 1, u + 2} ⦋0⦌ (nerve (MarkedSource a)ᵒᵖ)
  rw [← Iso.eq_comp_inv, Category.assoc] at h
  have hh := congrArg ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ ·) h
  rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hh
  calc
    _ = (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫
        LiftIndex.map (simplicialJoinInl _ _ ≫ strictMarkJoin a) := by
      exact (congrArg (· ≫ LiftIndex.map (strictMarkJoin a)) hh).symm.trans
        (by rw [Category.assoc, ← LiftIndex.map_comp]; rfl)
    _ = _ := by
      rw [strictMarkJoin_left]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact (originalLiftedStage_eq a).symm

/-- The map of the strict acyclic marked nerve into the actual coherent
undercategory, retaining the original mark as part of every simplex. -/
def strictMarkedSourceSlice :
    MarkedSourceNerve a ⟶
      simplicialUndercategory (SSet.const (originalLiftedStage a) : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
  (simplicialUndercategoryHomEquiv _ _).symm ⟨liftedStrictMarkJoin a, liftedStrictMarkJoin_left a⟩

theorem strictMarkedSourceSlice_projection :
    strictMarkedSourceSlice a ≫ simplicialUndercategoryProjection _ =
      LiftIndex.map (nerveMap (strictMarkedForget a) ≫ ordinaryIndexMap) := by
  rw [simplicialUndercategoryProjection_homEquiv, strictMarkedSourceSlice, Equiv.apply_symm_apply]
  change simplicialJoinInr _ _ ≫ liftedStrictMarkJoin a = _
  rw [liftedStrictMarkJoin, ← Category.assoc]
  have h := uliftStdJoinIso_inr.{u + 1, u + 2} ⦋0⦌ (nerve (MarkedSource a)ᵒᵖ)
  rw [← Iso.eq_comp_inv] at h
  change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (LiftIndex.obj (nerve (MarkedSource a)ᵒᵖ)) ≫
    (uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ (nerve (MarkedSource a)ᵒᵖ)).inv) ≫
    LiftIndex.map (strictMarkJoin a) = _
  calc
    _ = LiftIndex.map (simplicialJoinInr _ _ ≫ strictMarkJoin a) :=
      (congrArg (· ≫ LiftIndex.map (strictMarkJoin a)) h).symm.trans
        (LiftIndex.map_comp _ _).symm
    _ = _ := congrArg LiftIndex.map (strictMarkJoin_right a)

private abbrev coherentMarkedSlice :=
  simplicialUndercategory (SSet.const (originalLiftedStage a) : (Δ[0] : SSet.{u + 2}) ⟶ _)

private abbrev strictMarkedComponentFunctor :=
  mapHomotopyCategory (strictMarkedSourceSlice a)

private theorem isFiltered_homotopyCategory_of_filtered {A : SSet.{u}} (hA : HigherToposTheory.IsFiltered A) :
    CategoryTheory.IsFiltered A.HomotopyCategory := by
  obtain ⟨hQ, hCone⟩ := (isFiltered_iff A).1 hA
  let := hQ
  have cone (B : A.Subcomplex) [SSet.Finite B] :
      ∃ (q : simplicialRightCone (B : SSet.{u}) ⟶ A), colimitConeDiagram q = B.ι :=
    hCone (K := (B : SSet.{u})) inferInstance B.ι
  let leg {B : A.Subcomplex} (q : simplicialRightCone (B : SSet.{u}) ⟶ A)
      (hq : colimitConeDiagram q = B.ι) (x : (B : SSet.{u}) _⦋0⦌) :
      Edge x.val (colimitConeApex q) :=
    (colimitConeLeg q x).ofEq (congrArg (fun f : (B : SSet.{u}) ⟶ A => f.app (op ⦋0⦌) x) hq) rfl
  have comp {B : A.Subcomplex} (q : simplicialRightCone (B : SSet.{u}) ⟶ A)
      (hq : colimitConeDiagram q = B.ι) {x y : (B : SSet.{u}) _⦋0⦌} (e : Edge x y) :
      HomotopyCategory.homMk (e.map B.ι) ≫ HomotopyCategory.homMk (leg q hq y) =
        HomotopyCategory.homMk (leg q hq x) := by
    have k (F : (B : SSet.{u}) ⟶ A) (hF : colimitConeDiagram q = F) :
        HomotopyCategory.homMk (e.map F) ≫ HomotopyCategory.homMk
          ((colimitConeLeg q y).ofEq (congrArg (fun f : (B : SSet.{u}) ⟶ A => f.app (op ⦋0⦌) y) hF) rfl) =
        HomotopyCategory.homMk
          ((colimitConeLeg q x).ofEq (congrArg (fun f : (B : SSet.{u}) ⟶ A => f.app (op ⦋0⦌) x) hF) rfl) := by
      subst F
      exact homMk_map_comp_homMk_colimitConeLeg q e
    simpa only [leg] using k B.ι hq
  refine { cocone_objs := ?_, cocone_maps := ?_, nonempty := ?_ }
  · intro x y
    induction x using SSet.HomotopyCategory.rec with | mk x
    induction y using SSet.HomotopyCategory.rec with | mk y
    let B := Subcomplex.ofSimplex x ⊔ Subcomplex.ofSimplex y
    let : SSet.Finite B := finite_sup _ _
    obtain ⟨q, hq⟩ := cone B
    exact ⟨HomotopyCategory.mk (colimitConeApex q),
      HomotopyCategory.homMk (leg q hq ⟨x, Or.inl (Subcomplex.mem_ofSimplex_obj x)⟩),
      HomotopyCategory.homMk (leg q hq ⟨y, Or.inr (Subcomplex.mem_ofSimplex_obj y)⟩), trivial⟩
  · intro x y f g
    induction x using SSet.HomotopyCategory.rec with | mk x
    induction y using SSet.HomotopyCategory.rec with | mk y
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨d, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    let B := Subcomplex.ofSimplex e.edge ⊔ Subcomplex.ofSimplex d.edge
    let : SSet.Finite B := finite_sup _ _
    have he : e.edge ∈ B.obj (op ⦋1⦌) := Or.inl (Subcomplex.mem_ofSimplex_obj _)
    have hd : d.edge ∈ B.obj (op ⦋1⦌) := Or.inr (Subcomplex.mem_ofSimplex_obj _)
    let x' : (B : SSet.{u}) _⦋0⦌ := ⟨x, by
      have hx : A.δ (1 : Fin 2) e.edge = x := e.src_eq
      rw [← hx]
      exact B.map (SimplexCategory.δ (1 : Fin 2)).op he⟩
    let y' : (B : SSet.{u}) _⦋0⦌ := ⟨y, by
      have hy : A.δ (0 : Fin 2) e.edge = y := e.tgt_eq
      rw [← hy]
      exact B.map (SimplexCategory.δ (0 : Fin 2)).op he⟩
    let e' : Edge x' y' := Edge.mk ⟨e.edge, he⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    let d' : Edge x' y' := Edge.mk ⟨d.edge, hd⟩
      (Subtype.ext d.src_eq) (Subtype.ext d.tgt_eq)
    obtain ⟨q, hq⟩ := cone B
    exact ⟨HomotopyCategory.mk (colimitConeApex q), HomotopyCategory.homMk (leg q hq y'),
      (comp q hq e').trans (comp q hq d').symm⟩
  · let B := (⊥ : A.Subcomplex)
    let : SSet.Finite B := finite_bot A
    obtain ⟨q, _⟩ := cone B
    exact ⟨HomotopyCategory.mk (colimitConeApex q)⟩

/-- To reindex the ordinary colimit of components on the coherent slice,
it suffices to realize a specified coherent slice morphism between
strict marks by an original strict marked leg after one more refinement. -/
theorem strictMarkedComponentFunctor_final
    (hFiltered : HigherToposTheory.IsFiltered (coherentMarkedSlice a))
    (hJoint : ∀ p q : (MarkedSourceNerve a).HomotopyCategory,
      ∃ (w : (MarkedSourceNerve a).HomotopyCategory) (_ : p ⟶ w) (_ : q ⟶ w), True)
    (hIncoming : ∀ d : (coherentMarkedSlice a).HomotopyCategory,
      ∃ j : (MarkedSourceNerve a).HomotopyCategory, Nonempty (d ⟶ (strictMarkedComponentFunctor a).obj j))
    (hStrictify : ∀ (j d : (MarkedSourceNerve a).HomotopyCategory)
      (f : (strictMarkedComponentFunctor a).obj j ⟶ (strictMarkedComponentFunctor a).obj d),
      ∃ (k : (MarkedSourceNerve a).HomotopyCategory) (r : j ⟶ k)
        (s : (strictMarkedComponentFunctor a).obj d ⟶ (strictMarkedComponentFunctor a).obj k),
        f ≫ s = (strictMarkedComponentFunctor a).map r) :
    (strictMarkedComponentFunctor a).Final where
  out d := by
    let F := strictMarkedComponentFunctor a
    let : CategoryTheory.IsFiltered (coherentMarkedSlice a).HomotopyCategory :=
      isFiltered_homotopyCategory_of_filtered hFiltered
    have hNonempty : Nonempty (StructuredArrow d F) := by
      obtain ⟨j, ⟨f⟩⟩ := hIncoming d
      exact ⟨StructuredArrow.mk f⟩
    let := hNonempty
    apply IsConnected.of_constant_of_preserves_morphisms
    intro A G h p q
    obtain ⟨w, u, v, _⟩ := hJoint p.right q.right
    obtain ⟨d', g, hg⟩ := IsFilteredOrEmpty.cocone_maps (p.hom ≫ F.map u) (q.hom ≫ F.map v)
    obtain ⟨j, ⟨l⟩⟩ := hIncoming d'
    obtain ⟨k, r, s, hs⟩ := hStrictify w j (g ≫ l)
    have hgs : g ≫ (l ≫ s) = F.map r := (Category.assoc g l s).symm.trans hs
    let t := StructuredArrow.mk (Y := k) (p.hom ≫ F.map (u ≫ r))
    have hp : p ⟶ t := StructuredArrow.homMk (u ≫ r) rfl
    have hq : q ⟶ t := StructuredArrow.homMk (v ≫ r) (by
      change q.hom ≫ F.map (v ≫ r) = p.hom ≫ F.map (u ≫ r)
      simp only [F.map_comp, ← Category.assoc]
      rw [Category.assoc q.hom, Category.assoc p.hom, ← hgs]
      simpa only [Category.assoc] using congrArg (· ≫ l ≫ s) hg.symm)
    exact (h hp).trans (h hq).symm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
