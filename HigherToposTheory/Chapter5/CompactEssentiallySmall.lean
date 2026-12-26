module

public import HigherToposTheory.Chapter5.EssentiallySmallHomotopyRetracts
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter3.CatInfinity
public import Mathlib.CategoryTheory.Presentable.Finite
public import HigherToposTheory.Chapter3.OppositeDiagramNotation
public import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter3.FiniteMarkedPresentability
import HigherToposTheory.Chapter4.OriginalModelSmallColimits
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import HigherToposTheory.Chapter4.CatInfinityModelDiagramTransfer
import all HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedFilteredModel
import HigherToposTheory.Chapter4.ProjectiveReplacementColimitRecognition
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter5.SmallQuasicategoryExhaustion
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.FilteredQuasicategoryColimits
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.CofinalUndercategories
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves

/-!
# κ-compact objects of `Cat∞` are essentially κ-small

The implication (5) ⇒ (3) of
[HTT Proposition 5.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=437)
(April 9, 2017, printed pp. 419–421): for an uncountable regular cardinal `κ`, a small
quasicategory `C` which is a `κ`-compact object of `Cat∞` admits a categorical equivalence from
a `κ`-small quasicategory.

## The argument

This follows the printed proof of (5) ⇒ (1), stopping at the homotopy retract.

* The `κ`-small quasicategorical subcomplexes `K_α ⊆ C` form a `κ`-filtered poset whose union is
  `C` (`exists_isKappaSmall_quasicategory_subcomplex`, HTT p. 420).
* With their natural markings, the inclusions form an ordinary filtered colimit cocone of
  fibrant objects in the absolute marked model structure of `Set⁺_Δ`
  (`isColimit_naturalUnionCocone`).
* A projectively cofibrant replacement of this diagram is an objectwise trivial fibration, and
  a filtered colimit of trivial fibrations of marked simplicial sets is a trivial fibration,
  because the generating cofibrations have finite source and target. So the colimit comparison
  of the replacement is a weak equivalence, and Theorem 4.2.4.1 (in the form
  `DiscreteIndex.isColimitDiagram_of_projectiveReplacement`) shows that the strict cocone is a
  colimit diagram in `Cat∞`. This replaces the printed appeal to the refuted
  Proposition 4.2.4.4.
* Compactness of `C` factors the identity of `C` through a leg of this colimit in the homotopy
  category of `Cat∞`, so `C` is a homotopy retract of some `K_α`. Essential `κ`-smallness of
  homotopy retracts (`isEssentiallyKappaSmall_of_homotopyRetract`) concludes.

The module uses `import all` in three places, all to identify vertices of the strict cocone in
`Cat∞`: the private ordinary-functor presentation of the bifibrant cocone nerve and its private
apex lemma (`BifibrantDiagramNerves`, `OrdinaryEnrichedCoconeRecognition`), and the definition
of the comparison isomorphism between `Cat∞` and the nerve of the marked model
(`CatInfinityMarkedModel`), whose object map is needed. None of these is exported.
-/


open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open HigherToposTheory.EssentiallySmallInfinityCategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CompactEssentiallySmall

/-! ### Filtered colimits of maps with a lifting property -/

/-- In any category, a filtered colimit of maps having the right lifting property against a map
between finitely presentable objects has that lifting property. -/
public theorem hasLiftingProperty_of_filtered_colimit {𝒞 : Type*} [Category 𝒞]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J] {F G : J ⥤ 𝒞} (p : F ⟶ G)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF) (hG : IsColimit cG)
    (f : cF.pt ⟶ cG.pt) (hf : ∀ i, cF.ι.app i ≫ f = p.app i ≫ cG.ι.app i)
    {A B : 𝒞} [IsFinitelyPresentable.{u} A] [IsFinitelyPresentable.{u} B] (j : A ⟶ B)
    (hp : ∀ i, HasLiftingProperty j (p.app i)) : HasLiftingProperty j f := by
  constructor
  intro a b sq
  obtain ⟨m, x, hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hF a
  obtain ⟨n, y, hy⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hG b
  have compare : (x ≫ p.app m) ≫ cG.ι.app m = (j ≫ y) ≫ cG.ι.app n := by
    rw [Category.assoc, ← hf, ← Category.assoc, hx, sq.w, Category.assoc, hy]
  obtain ⟨k, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    hG (x ≫ p.app m) (j ≫ y) compare
  let a' := x ≫ F.map u
  let b' := y ≫ G.map v
  have sk : CommSq a' j (p.app k) b' := ⟨by
    change (x ≫ F.map u) ≫ p.app k = j ≫ y ≫ G.map v
    rw [Category.assoc, p.naturality, ← Category.assoc, ← Category.assoc j y]
    exact huv⟩
  let lk := (hp k).sq_hasLift sk
  let l := sk.lift
  refine CommSq.HasLift.mk' ⟨l ≫ cF.ι.app k, ?_, ?_⟩
  · rw [← Category.assoc, show j ≫ l = a' from sk.fac_left]
    change (x ≫ F.map u) ≫ cF.ι.app k = a
    rwa [Category.assoc, cF.w]
  · rw [Category.assoc, hf, ← Category.assoc, show l ≫ p.app k = b' from sk.fac_right]
    change (y ≫ G.map v) ≫ cG.ι.app k = b
    rwa [Category.assoc, cG.w]

/-- A filtered colimit of maps of marked simplicial sets lifting against the generating
cofibrations lifts against them. -/
public theorem rlp_cofibrationGenerators_colimMap {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J]
    {F G : J ⥤ MarkedSSet.{u}} (p : F ⟶ G)
    (hp : ∀ j, MarkedSSet.cofibrationGenerators.rlp (p.app j)) :
    MarkedSSet.cofibrationGenerators.rlp (colimMap p) := by
  intro A B i hi
  rcases hi with hi | hi
  · rcases hi with ⟨n⟩
    exact hasLiftingProperty_of_filtered_colimit p (colimit.isColimit F) (colimit.isColimit G)
      (colimMap p) (ι_colimMap p) _ (fun k ↦ hp k _ (Or.inl ⟨n⟩))
  · rcases hi with ⟨⟩
    exact hasLiftingProperty_of_filtered_colimit p (colimit.isColimit F) (colimit.isColimit G)
      (colimMap p) (ι_colimMap p) _ (fun k ↦ hp k _ (Or.inr ⟨⟩))

/-- The objects of the absolute marked model which are natural markings of quasicategories are
bifibrant. -/
private theorem isBifibrant_naturalQuasicategory [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
        e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (X : SSet.{u}) [X.Quasicategory] :
    IsCofibrant (MarkedSSet.naturalQuasicategory X) ∧
      IsFibrant (MarkedSSet.naturalQuasicategory X) :=
  ⟨CatInfinityMarkedModel.allCofibrant hC _,
    (hF _).2 ⟨inferInstanceAs X.Quasicategory,
      fun e ↦ MarkedSSet.mem_naturalQuasicategory_marked_iff (X := X) e⟩⟩

section Vertices

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
  {I : Type u} [SmallCategory I] {G : I ⥤ BifibrantObject A}

set_option backward.isDefEq.respectTransparency false in
/-- The apex vertex of a strict bifibrant cocone nerve is its apex. -/
private theorem bifibrantCoconeNerve_apex_vertex (cc : Cocone G) :
    (coherentNerveVertexEquiv (bifibrantSimplicialCategory.{u, u + 1, u, 0} A)
      (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ bifibrantCoconeNerve cc))).down =
      cc.pt := by
  rw [bifibrantCoconeNerve, strictCoconeNerve, ← Category.assoc,
    DiscreteIndex.liftedRightConeIso_apex]
  erw [coherentNerveVertexEquiv_eval]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The vertex of a strict bifibrant cocone nerve at an index is the value of the diagram. -/
private theorem bifibrantCoconeNerve_base_vertex (cc : Cocone G) (k : I) :
    (coherentNerveVertexEquiv (bifibrantSimplicialCategory.{u, u + 1, u, 0} A)
      ((simplicialRightConeDiagram.app _ ≫ bifibrantCoconeNerve cc).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm k)))).down = G.obj k := by
  rw [bifibrantCoconeNerve, strictCoconeNerve_base, coherentNerveVertexEquiv_eval]
  rfl

end Vertices

/-! ### Compact objects are homotopy retracts of filtered stages -/

section Retract

set_option backward.isDefEq.respectTransparency false in
/-- The leg edge of a right cone `c : K▷ ⟶ X` from the base vertex `(d ≫ c)(k)` to the
cone point `y`. -/
private def coneLegEdge {K X : SSet.{u}} (c : simplicialRightCone K ⟶ X) {y : X _⦋0⦌}
    (hy : simplicialRightConePoint.app K ≫ c = SSet.const y) (k : K _⦋0⦌) :
    X.Edge ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) y :=
  Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const k) ≫ c))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
      have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      have h2 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialRightConeFunctor.map (SSet.const k) =
          SSet.const k ≫ simplicialRightConeDiagram.app K :=
        (simplicialRightConeDiagram.naturality (SSet.const k)).symm
      have h12 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const k) ≫ c) =
          (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ c := by
        rw [← Category.assoc, h1, ← Category.assoc _ _ c, h2, Category.assoc]
      rw [h12, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
      have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      have h2 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialRightConeFunctor.map (SSet.const k) =
          simplicialRightConePoint.app K :=
        (simplicialJoinInr_naturality (SSet.const k) (𝟙 (Δ[0] : SSet.{u}))).trans
          (Category.id_comp _)
      have h12 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const k) ≫ c) =
          SSet.const y := by
        rw [← Category.assoc, h1, ← Category.assoc _ _ c, h2, hy]
      rw [h12, SSet.yonedaEquiv_const])

set_option backward.isDefEq.respectTransparency false in
/-- If a vertex `x` of `Cat∞` is `κ`-compact and the apex of a small `κ`-filtered colimit cone
`c`, then the quasicategory `x` is a homotopy retract of the quasicategory at some stage of `c`.
This is the step "`C` is a retract of some `K_α` in the homotopy category" of the printed proof. -/
public theorem exists_homotopyRetract_of_isKappaCompactObject {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}} {x : catInfinity.{u} _⦋0⦌}
    (hx : IsKappaCompactObject.{u + 1, u, u} κ x) (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ catInfinity.{u}) (hc : IsColimitDiagram c)
    (hy : simplicialRightConePoint.app K ≫ c = SSet.const x) :
    ∃ (k : K _⦋0⦌)
      (i : (catInfinity.vertexEquiv x).1 ⟶
        (catInfinity.vertexEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)).1)
      (r : (catInfinity.vertexEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)).1 ⟶
        (catInfinity.vertexEquiv x).1),
      AreHomotopic (i ≫ r) (𝟙 _) := by
  let g : catInfinity.{u}.Edge x x := Edge.id x
  obtain ⟨k, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hK c hc hy g
  have hd12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; ext i; fin_cases i; rfl
  have hd02 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; ext i; fin_cases i; rfl
  let sEdge : catInfinity.{u}.Edge x ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hd12, Category.assoc, h₁,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact g.src_eq)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hd02, Category.assoc, h₀,
          stdSimplex.yonedaEquiv_δ_comp]
        exact (coneLegEdge c hy k).src_eq)
  have hComp : Edge.CompStruct sEdge (coneLegEdge c hy k) g :=
    ⟨SSet.yonedaEquiv T,
      by change catInfinity.{u}.δ (2 : Fin 3) (SSet.yonedaEquiv T) = _
         rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl,
      by change catInfinity.{u}.δ (0 : Fin 3) (SSet.yonedaEquiv T) = _
         rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]; rfl,
      by change catInfinity.{u}.δ (1 : Fin 3) (SSet.yonedaEquiv T) = _
         rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]; rfl⟩
  have h := catInfinity.areHomotopic_of_compStruct hComp
  rw [catInfinity.edgeFunctor_id] at h
  exact ⟨k, catInfinity.edgeFunctor sEdge, catInfinity.edgeFunctor (coneLegEdge c hy k), h.symm⟩

end Retract

/-! ### Reduction of `κ`-filtered colimits to `κ`-directed posets -/

open LeanFormalizations.Quasicategories in
open scoped CategoryTheory.Prod in
/-- Every colimit cone in a quasicategory on a small `κ`-filtered simplicial set restricts along a
cofinal map from the nerve of a `κ`-directed poset in the small universe to a colimit cone
(HTT Proposition 5.3.1.18). This is the first reduction in the printed proof of (3) ⇒ (5) of
Proposition 5.4.1.2. -/
public theorem exists_kappaDirectedPoset_colimitRestriction
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory] {κ : Cardinal.{u}}
    (hK : HigherToposTheory.IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) :
    ∃ (P : Type u) (_ : PartialOrder P),
      ∃ v : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ⟶ K,
        (∀ S : Set P, HasCardinalLT S κ → ∃ b : P, ∀ a ∈ S, a ≤ b) ∧ IsCofinal v ∧
          IsColimitDiagram (simplicialJoinBifunctor.map (v ×ₘ (𝟙 (Δ[0] : SSet.{u + 1}))) ≫ c) := by
  let K₀ := FunctorToTypes.shrink.{u} K
  let e := simplicialShrinkLiftIso K
  have hK₀ : HigherToposTheory.IsKappaFiltered K₀ κ := by
    apply (isKappaFiltered_iff_shared K₀ _).2
    apply (isKappaFiltered_ulift_iff.{u, u + 1, u} K₀ _).1
    exact (isKappaFiltered_iff_shared _ _).1 ((isKappaFiltered_iff_of_iso e _).2 hK)
  obtain ⟨P, hP, f, hDir, hf⟩ := exists_cofinal_filteredPoset hK₀
  let : PartialOrder P := hP
  let v := (SSet.uliftFunctor.{u + 1, u}).map f ≫ e.hom
  have hv : IsCofinal v :=
    IsCofinal.comp ((isCofinal_cofinalLift_iff.{u, u + 1} f).2 hf) (isCofinal_of_isIso e.hom)
  exact ⟨P, hP, v, hDir, hv, (isColimitDiagram_restrict_iff hv c).1 hc⟩

/-! ### Strict filtered colimits of quasicategories -/

section StrictFiltered

variable {I : Type u} [SmallCategory I] (G : I ⥤ SSet.{u}) (hG : ∀ i, (G.obj i).Quasicategory)

/-- The cocone of naturally marked quasicategories induced by a cocone of quasicategories. -/
@[expose] public def naturalQuasicategoryCocone (cG : Cocone G) [cG.pt.Quasicategory] :
    Cocone (naturalQuasicategoryDiagram G hG) where
  pt := MarkedSSet.naturalQuasicategory cG.pt
  ι :=
    { app i :=
        { hom := cG.ι.app i
          map_mem := fun {e} he ↦ by
            let : (G.obj i).Quasicategory := hG i
            let e' : (Δ[1] : SSet.{u}) ⟶ G.obj i := e
            change e' ∈ (MarkedSSet.naturalQuasicategory (G.obj i)).marked at he
            change e' ≫ cG.ι.app i ∈ (MarkedSSet.naturalQuasicategory cG.pt).marked
            rw [MarkedSSet.mem_naturalQuasicategory_marked_iff] at he ⊢
            obtain ⟨I⟩ := he
            exact ⟨(I.map (cG.ι.app i)).ofEq (SSet.yonedaEquiv_comp e' (cG.ι.app i)).symm⟩ }
      naturality := fun _ _ f ↦ MarkedSSet.hom_ext (cG.ι.naturality f) }

/-- For a filtered index category, the naturally marked cocone of a colimit cocone of
quasicategories is a colimit of marked simplicial sets. -/
public def isColimit_naturalQuasicategoryCocone [CategoryTheory.IsFiltered I] {cG : Cocone G}
    [cG.pt.Quasicategory] (hcG : IsColimit cG) :
    IsColimit (naturalQuasicategoryCocone G hG cG) := by
  let D := naturalQuasicategoryDiagram G hG
  have hI := MarkedSSet.isColimitImageCocone D (c := (cG : Cocone (D ⋙ MarkedSSet.forget))) hcG
  have hmark := (quasicategory_and_marked_iff_of_filtered_isColimit hI
    hG (fun i e ↦ @MarkedSSet.mem_naturalQuasicategory_marked_iff _ (hG i) e)).2
  refine IsColimit.ofIsoColimit hI (Cocone.ext
    { hom := { hom := 𝟙 cG.pt, map_mem := fun {e} he ↦ ?_ }
      inv := { hom := 𝟙 cG.pt, map_mem := fun {e} he ↦ ?_ }
      hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
      inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _) } fun i ↦ MarkedSSet.hom_ext ?_)
  · have h := (MarkedSSet.mem_naturalQuasicategory_marked_iff (X := cG.pt) e).2 ((hmark e).1 he)
    erw [Category.comp_id]
    exact h
  · have h := (hmark e).2 ((MarkedSSet.mem_naturalQuasicategory_marked_iff (X := cG.pt) e).1 he)
    erw [Category.comp_id]
    exact h
  · exact Category.comp_id _

end StrictFiltered

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
open MarkedSSet CatInfinityMarkedModel in
/-- **Strict filtered colimits of quasicategories are colimits in `Cat∞`.** Let `F : I ⥤ SSet`
be a diagram of quasicategories indexed by a small filtered category, with colimit cocone `c`.
Then there is a colimit diagram in `Cat∞` on the nerve of `I` whose apex is the quasicategory
`c.pt` and whose value at each `i : I` is `F.obj i`.

This is the step of the printed proof of Proposition 5.4.1.2 which says that a filtered colimit
of fibrant marked simplicial sets is a homotopy colimit, so that Theorem 4.2.4.1 applies. The
proof replaces the strict diagram projectively cofibrantly
(`DiscreteIndex.isColimitDiagram_of_projectiveReplacement`). -/
public theorem exists_strictColimitCone_catInfinity {I : Type u} [SmallCategory I]
    [CategoryTheory.IsFiltered I] (G : I ⥤ SSet.{u}) (hG : ∀ i, (G.obj i).Quasicategory)
    {cG : Cocone G} (hcG : IsColimit cG) :
    ∃ (hpt : cG.pt.Quasicategory)
      (q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶ catInfinity.{u}),
      IsColimitDiagram q ∧
      simplicialRightConePoint.app _ ≫ q = SSet.const (catInfinity.vertexEquiv.symm ⟨cG.pt, hpt⟩) ∧
      ∀ i, catInfinity.vertexEquiv ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm i))) = ⟨G.obj i, hG i⟩ := by
  let hpt : cG.pt.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_of_filtered_isColimit hcG hG
  refine ⟨hpt, ?_⟩
  obtain ⟨M, hC, hW, -, hF, -⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := M
  let : ModelCategory SharpEnrichment.{u} := M
  obtain ⟨-, -, hLP, -⟩ := exists_absoluteModelNerveIso.{u}
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := hLP
  let : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
  have hI : (cofibrationGenerators : MorphismProperty MarkedSSet.{u}).rlp =
      trivialFibrations MarkedSSet.{u} := by
    rw [← rlp_weakSaturation, weakSaturation_cofibrationGenerators, ← hC, cofibrations_rlp]
  obtain ⟨I₀, J₀, hI₀s, hJ₀s, hI₀, hJ₀⟩ :=
    OriginalModelSmallColimits.exists_absoluteModel_generators hC hW
  let : IsSmall.{u} I₀ := hI₀s
  let : IsSmall.{u} J₀ := hJ₀s
  have hA := absoluteMarked_isSimplicialModelCategory hC hW
  let F : I ⥤ SharpEnrichment.{u} := naturalQuasicategoryDiagram G hG
  let c : Cocone F := naturalQuasicategoryCocone G hG cG
  have hcol : IsColimit c := isColimit_naturalQuasicategoryCocone G hG hcG
  have h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j) := fun j ↦
    @isBifibrant_naturalQuasicategory _ hC hF (G.obj j) (hG j)
  have hc : IsCofibrant c.pt ∧ IsFibrant c.pt := isBifibrant_naturalQuasicategory hC hF cG.pt
  let PM := projectiveDiagramModelCategory (I) SharpEnrichment.{u} I₀ J₀ hI₀ hJ₀
  let := PM
  obtain ⟨hFib, hWd, hCof⟩ := projectiveDiagramModelCategory_classes (J := I)
    (A := SharpEnrichment.{u}) I₀ J₀ hI₀ hJ₀
  let i₀ := (Functor.isInitialConst (I) initialIsInitial).to F
  let R := MorphismProperty.factorizationData (HomotopicalAlgebra.cofibrations _)
    (trivialFibrations _) i₀
  let : IsCofibrant R.Z := (isCofibrant_iff_of_isInitial R.i
    (Functor.isInitialConst (I) initialIsInitial)).2 ((cofibration_iff _).2 R.hi)
  have hp : ∀ j, trivialFibrations SharpEnrichment.{u} (R.p.app j) := by
    intro j
    have h₁ := R.hp.1
    have h₂ := R.hp.2
    rw [hFib] at h₁
    rw [hWd] at h₂
    exact ⟨h₁ j, h₂ j⟩
  have hα : ∀ j, WeakEquivalence (R.p.app j) := fun j ↦ (weakEquivalence_iff _).2 (hp j).2
  have hF' : ∀ j, IsCofibrant (R.Z.obj j) := fun j ↦ allCofibrant hC _
  have hrlp : (cofibrationGenerators : MorphismProperty MarkedSSet.{u}).rlp (colimMap R.p) :=
    rlp_cofibrationGenerators_colimMap (F := R.Z) (G := F) R.p fun j ↦ by
      rw [hI]
      exact hp j
  have hdesc : colimit.desc R.Z ((Cocone.precompose R.p).obj c) =
      colimMap R.p ≫ colimit.desc F c := by
    apply colimit.hom_ext
    intro j
    simp
  have : WeakEquivalence (colimit.desc R.Z ((Cocone.precompose R.p).obj c)) := by
    rw [hdesc]
    have h₁ : WeakEquivalence (colimMap R.p) := by
      rw [hI] at hrlp
      exact (weakEquivalence_iff _).2 hrlp.2
    have : IsIso (colimit.desc F c) :=
      inferInstanceAs (IsIso ((colimit.isColimit F).coconePointUniqueUpToIso hcol).hom)
    infer_instance
  have hcM := DiscreteIndex.isColimitDiagram_of_projectiveReplacement h c hc hA hFib hWd hF'
    R.p hα
  let : (simplicialNerveFunctor.obj simplicialModel.{u}).Quasicategory :=
    absoluteModelNerve_quasicategory hC hW
  let e := nerveIso hC hF
  let c' : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (I))) ⟶
      simplicialNerveFunctor.obj simplicialModel.{u} :=
    bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc)
  have hvert : ∀ v : catInfinity.{u} _⦋0⦌,
      coherentNerveVertexEquiv simplicialModel.{u} (e.hom.app (op ⦋0⦌) v) =
        (comparison hC hF).obj (catInfinity.vertexEquiv v) :=
    fun v ↦ coherentNerveVertexEquiv_naturality (comparison hC hF) v
  refine ⟨c' ≫ e.inv, ?_, ?_, ?_⟩
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) c').2 hcM
  · have hw : SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c') =
        e.hom.app (op ⦋0⦌) (catInfinity.vertexEquiv.symm ⟨cG.pt, hpt⟩) := by
      apply (coherentNerveVertexEquiv simplicialModel.{u}).injective
      rw [hvert, Equiv.apply_symm_apply]
      apply ULift.ext
      refine (bifibrantCoconeNerve_apex_vertex (pointwiseBifibrantCocone h c hc)).trans ?_
      exact ((bifibrantObjectEquiv hF hC).apply_symm_apply ⟨c.pt, hc⟩).symm
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hw]
    refine (ConcreteCategory.congr_hom (Iso.hom_inv_id_app e (op ⦋0⦌)) _).trans ?_
    rw [SSet.yonedaEquiv_const]
    rfl
  · intro i
    let v := (simplicialRightConeDiagram.app _ ≫ c' ≫ e.inv).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm i))
    have hv : e.hom.app (op ⦋0⦌) v =
        (simplicialRightConeDiagram.app _ ≫ c').app (op ⦋0⦌) (ULift.up (nerveEquiv.symm i)) :=
      ConcreteCategory.congr_hom (Iso.inv_hom_id_app e (op ⦋0⦌)) _
    have hB : bifibrantObjectEquiv hF hC (catInfinity.vertexEquiv v) = ⟨F.obj i, h i⟩ := by
      have h₁ := hvert v
      rw [hv] at h₁
      have h₂ := congrArg ULift.down h₁
      rw [bifibrantCoconeNerve_base_vertex] at h₂
      exact h₂.symm
    have := congrArg (bifibrantObjectEquiv hF hC).symm hB
    rw [Equiv.symm_apply_apply] at this
    exact this

/-! ### The union cocone of κ-small sub-quasicategories -/

variable (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{u})

/-- The poset of `κ`-small quasicategorical subcomplexes of `C`. -/
public abbrev Stage : Type u :=
  {B : C.Subcomplex // IsKappaSmall B.toSSet κ ∧ B.toSSet.Quasicategory}

variable {C κ}

/-- The underlying subcomplexes of the stages. -/
public abbrev stageSubcomplex : Stage C κ → C.Subcomplex := fun B ↦ B.1

omit [C.Quasicategory] in
public theorem stageSubcomplex_monotone : Monotone (stageSubcomplex (C := C) (κ := κ)) :=
  fun _ _ h ↦ h

variable (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
include hκ hκ₀

/-- Every finite family of stages has an upper bound, and so does every `κ`-small family. -/
public theorem exists_stage_upperBound (S : Set (Stage C κ)) (hS : HasCardinalLT S κ) :
    ∃ b : Stage C κ, ∀ a ∈ S, a ≤ b := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  let A : S → C.Subcomplex := fun a ↦ a.1.1
  have hA := IsKappaSmall.iSup A hS (fun a ↦ a.1.2.1)
  obtain ⟨B, hB, hs, hq⟩ := exists_isKappaSmall_quasicategory_subcomplex (C := C) hκ hκ₀ _ hA
  exact ⟨⟨B, hs, hq⟩, fun a ha ↦ (le_iSup A ⟨a, ha⟩).trans hB⟩

/-- The poset of stages is filtered. -/
public theorem isFiltered_stage : CategoryTheory.IsFiltered (Stage C κ) := by
  have h₀ := exists_stage_upperBound (C := C) hκ hκ₀ ∅ (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
  obtain ⟨i, -⟩ := h₀
  exact
    { nonempty := ⟨i⟩
      cocone_objs := fun j k ↦ by
        obtain ⟨l, hl⟩ := exists_stage_upperBound (C := C) hκ hκ₀ {j, k}
          (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
        exact ⟨l, homOfLE (hl j (by simp)), homOfLE (hl k (by simp)), trivial⟩
      cocone_maps := fun _ j _ _ ↦ ⟨j, 𝟙 j, Subsingleton.elim _ _⟩ }

omit hκ hκ₀ in
/-- The union cocone of the stages: the inclusions `K_α ⊆ C`. -/
public abbrev stageCocone :
    Cocone (subcomplexUnionDiagram (stageSubcomplex_monotone (C := C) (κ := κ))) :=
  subcomplexUnionCocone stageSubcomplex_monotone

/-- The union cocone of the stages is a colimit of simplicial sets. -/
public def isColimit_stageCocone : IsColimit (stageCocone (C := C) (κ := κ)) :=
  let : CategoryTheory.IsFiltered (Stage C κ) := isFiltered_stage hκ hκ₀
  isColimit_subcomplexUnionCocone stageSubcomplex_monotone
    (iSup_small_quasicategory_subcomplex_eq_top C hκ hκ₀)

omit hκ hκ₀ in
/-- The diagram of stages with their natural markings. -/
@[deprecated "Use `naturalQuasicategoryDiagram`." (since := "2026-12-25")]
public abbrev naturalUnionDiagram : Stage C κ ⥤ MarkedSSet.{u} :=
  naturalQuasicategoryDiagram (subcomplexUnionDiagram stageSubcomplex_monotone) (fun B ↦ B.2.2)

omit hκ hκ₀ in
/-- The inclusions of the naturally marked stages into the naturally marked quasicategory `C`. -/
@[deprecated "Use `naturalQuasicategoryCocone`." (since := "2026-12-25")]
public abbrev naturalUnionCocone : Cocone (naturalQuasicategoryDiagram
    (subcomplexUnionDiagram (stageSubcomplex_monotone (C := C) (κ := κ))) (fun B ↦ B.2.2)) :=
  @naturalQuasicategoryCocone _ _ _ _ (stageCocone (C := C) (κ := κ))
    (inferInstanceAs C.Quasicategory)

/-- The naturally marked union cocone is a colimit of marked simplicial sets. -/
@[deprecated "Use `isColimit_naturalQuasicategoryCocone`." (since := "2026-12-25")]
public def isColimit_naturalUnionCocone :
    IsColimit (@naturalQuasicategoryCocone _ _ _ (fun B : Stage C κ ↦ B.2.2)
      (stageCocone (C := C) (κ := κ)) (inferInstanceAs C.Quasicategory)) :=
  let : CategoryTheory.IsFiltered (Stage C κ) := isFiltered_stage hκ hκ₀
  @isColimit_naturalQuasicategoryCocone _ _ _ _ _ _ (inferInstanceAs C.Quasicategory)
    (isColimit_stageCocone hκ hκ₀)

/-- **The union cocone is a colimit in `Cat∞`.** For uncountable regular `κ`, the strict cocone
of inclusions of the `κ`-small quasicategorical subcomplexes of `C` is a colimit diagram in
`Cat∞`. Its apex is `C`, and each of its stages is a `κ`-small quasicategory. -/
public theorem exists_unionColimitCone :
    ∃ c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Stage C κ))) ⟶
        catInfinity.{u},
      IsColimitDiagram c ∧
      simplicialRightConePoint.app _ ≫ c =
        SSet.const (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩) ∧
      ∀ k, IsEssentiallyKappaSmall
        (catInfinity.vertexEquiv ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) k)).1 κ := by
  let : CategoryTheory.IsFiltered (Stage C κ) := isFiltered_stage hκ hκ₀
  obtain ⟨hpt, q, hq, hapex, hstage⟩ := exists_strictColimitCone_catInfinity
    (subcomplexUnionDiagram (stageSubcomplex_monotone (C := C) (κ := κ))) (fun B ↦ B.2.2)
    (isColimit_stageCocone (C := C) hκ hκ₀)
  refine ⟨q, hq, hapex, ?_⟩
  rintro ⟨σ⟩
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective σ
  rw [hstage B]
  exact @isEssentiallyKappaSmall_of_isKappaSmall _ B.2.2 _ B.2.1

end CompactEssentiallySmall

open CompactEssentiallySmall in
/-- **HTT Proposition 5.4.1.2, (5) ⇒ (3)**
([HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=437)). Let `κ` be an uncountable
regular cardinal and `C` a small quasicategory. If `C` is a `κ`-compact object of `Cat∞`, then
`C` is essentially `κ`-small: it receives a categorical equivalence from a `κ`-small
quasicategory. -/
public theorem isEssentiallyKappaSmall_of_isKappaCompactObject {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (h : IsKappaCompactObject.{u + 1, u, u} κ
      (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩)) :
    IsEssentiallyKappaSmall C κ := by
  obtain ⟨c, hc, hapex, hstage⟩ := exists_unionColimitCone (C := C) hκ hκ₀
  let K := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Stage C κ))
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  have hK : IsKappaFiltered K κ := by
    rw [isKappaFiltered_iff_shared, LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff,
      ← isKappaFiltered_iff_shared, isKappaFiltered_nerve_iff hκ]
    exact exists_stage_upperBound hκ hκ₀
  obtain ⟨k, i, r, hir⟩ := exists_homotopyRetract_of_isKappaCompactObject h hK c hc hapex
  have hC : (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩)).1 = C :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let D := catInfinity.vertexEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)
  let : D.1.Quasicategory := D.2
  revert i r
  rw [hC]
  intro i r hir
  exact isEssentiallyKappaSmall_of_homotopyRetract i r hir (hstage k)


/-- **HTT Proposition 5.4.1.2, (5) ⇒ (4).** For uncountable regular `κ`, a small
quasicategory which is `κ`-compact in `Cat∞` admits a categorical equivalence from a `κ`-small
simplicial set. -/
public theorem hasKappaSmallPresentation_of_isKappaCompactObject {C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (h : IsKappaCompactObject.{u + 1, u, u} κ
      (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩)) :
    HasKappaSmallPresentation C κ :=
  (isEssentiallyKappaSmall_of_isKappaCompactObject hκ hκ₀ h).hasKappaSmallPresentation

/-- **HTT Proposition 5.4.1.2, (5) ⇒ (2).** For uncountable regular `κ`, the chosen minimal
model of a small quasicategory which is `κ`-compact in `Cat∞` is `κ`-small. -/
public theorem isKappaSmall_minimalModel_of_isKappaCompactObject {C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (h : IsKappaCompactObject.{u + 1, u, u} κ
      (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩)) :
    let : InnerFibration (terminal.from C) :=
      (SSet.quasicategory_iff_innerFibration C).1 inferInstance
    IsKappaSmall (minimalModel (terminal.from C)).toSSet κ :=
  (isEssentiallyKappaSmall_iff_isKappaSmall_minimalModel C κ).1
    (isEssentiallyKappaSmall_of_isKappaCompactObject hκ hκ₀ h)

end

end HigherToposTheory
