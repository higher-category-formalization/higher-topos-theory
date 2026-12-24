module

public import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
public import HigherToposTheory.Chapter5.CompactColimits
public import HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration
import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyne
public import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.CategoryTheory.MorphismProperty.Retract
import HigherToposTheory.Chapter5.CorepresentingCylinderFamily
public import HigherToposTheory.Chapter5.ConeCylinderComparison
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Compact presheaves

[HTT Proposition 5.3.4.17, printed p. 402](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=420).
The forward construction uses the simplicial subsets of the actual Yoneda slice.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v shape

namespace HigherToposTheory

noncomputable section

private theorem point_eq_const {C : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ C) :
    p = SSet.const (SSet.yonedaEquiv p) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]

private theorem const_vertex {T C : SSet.{u}} (a : T _⦋0⦌) (x : C _⦋0⦌) :
    (SSet.const x : T ⟶ C).app (op ⦋0⦌) a = x := by
  change SSet.yonedaEquiv (SSet.const a ≫ SSet.const x) = x
  rw [SSet.comp_const, SSet.yonedaEquiv_const]

private theorem const_simplex_one {T C : SSet.{u}} (a : T _⦋1⦌) (x : C _⦋0⦌) :
    (SSet.const x : T ⟶ C).app (op ⦋1⦌) a = (SSet.Edge.id x).edge := by
  change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = _
  rw [SSet.Edge.id_edge]
  have eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by decide
  rw [eq]
  rfl

private theorem edge_ofEq_refl {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) :
    e.ofEq rfl rfl = e := SSet.Edge.ext rfl


/-- The inclusion poset of the `κ`-small simplicial subsets of a diagram. -/
abbrev SmallSimplicialSubsets (K : SSet.{u}) (κ : Cardinal.{v}) :=
  {S : K.Subcomplex // IsKappaSmall S.toSSet κ}

/-- The indexing nerve is filtered at the original cardinal, including at `ℵ₀`. -/
theorem isKappaFiltered_smallSimplicialSubsets (K : SSet.{u}) {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) : IsKappaFiltered (nerve (SmallSimplicialSubsets K κ)) κ := by
  apply (isKappaFiltered_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isKappaFiltered_nerve_of_upperBounds hκ
  intro S hS
  let A (i : S) : K.Subcomplex := i.val.val
  let : Fact κ.IsRegular := ⟨hκ⟩
  exact ⟨⟨⨆ i, A i, IsKappaSmall.iSup A hS (fun i ↦ i.val.property)⟩,
    fun i hi ↦ le_iSup A ⟨i, hi⟩⟩

private theorem iSup_smallSimplicialSubsets_eq_top (K : SSet.{u}) {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) : (⨆ S : SmallSimplicialSubsets K κ, S.val) = ⊤ := by
  rw [eq_top_iff, ← SSet.N.iSup_subcomplex_eq_top K]
  refine iSup_le fun s ↦ ?_
  exact le_iSup (fun S : SmallSimplicialSubsets K κ ↦ S.val)
    ⟨s.subcomplex, hasCardinalLT_of_finite _ κ hκ.aleph0_le⟩

private theorem small_subcomplex_of_degreewiseSmall (K : SSet.{u})
    [FunctorToTypes.Small.{shape} K] : Small.{shape} K.Subcomplex := by
  apply small_of_injective (f := fun S : K.Subcomplex ↦ fun d ↦ S.obj d)
  intro S T h
  exact Subfunctor.ext h

/-- Each degree of the stage nerve is small in the universe of the degrees of the original diagram. -/
theorem small_nerve_smallSimplicialSubsets (K : SSet.{u}) (κ : Cardinal.{v})
    [FunctorToTypes.Small.{shape} K] :
    FunctorToTypes.Small.{shape} (nerve (SmallSimplicialSubsets K κ)) := by
  let : Small.{shape} K.Subcomplex := small_subcomplex_of_degreewiseSmall K
  intro d
  let f (x : (nerve (SmallSimplicialSubsets K κ)).obj d) := x.obj
  apply small_of_injective (f := f)
  intro x y h
  exact ComposableArrows.ext (congrFun h) (by subsingleton)

open DiagramDecomposition in
/-- The literal diagram of inclusions of the small subsets of `K`. -/
abbrev smallSimplicialSubsetDiagram (K : SSet.{u}) (κ : Cardinal.{v}) :
    SmallSimplicialSubsets K κ ⥤ Over K :=
  subcomplexDiagram ⟨Subtype.val, fun _ _ h ↦ h⟩

set_option backward.isDefEq.respectTransparency false in
open DiagramDecomposition in
/-- The original colimit cone extends coherently across the stage colimits.
The two restrictions are along the actual prefix and stage nerve inclusions. -/
theorem exists_colimitCone_smallSimplicialSubsets {K C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (c : simplicialRightCone K ⟶ C)
    (hc : IsColimitDiagram c)
    (hstage : ∀ S : SmallSimplicialSubsets K κ, ∃ q : simplicialRightCone S.val.toSSet ⟶ C,
      simplicialRightConeDiagram.app S.val.toSSet ≫ q =
        S.val.ι ≫ simplicialRightConeDiagram.app K ≫ c ∧ IsColimitDiagram q) :
    let F := smallSimplicialSubsetDiagram K κ
    ∃ Q : simplicialRightCone (decompositionSSet F) ⟶ C,
      simplicialRightConeFunctor.map (prefixInclusion F) ≫ Q = c ∧
      (∀ S, IsColimitDiagram (coneMap F S ≫ simplicialRightConeDiagram.app _ ≫ Q)) ∧
      IsColimitDiagram (simplicialRightConeFunctor.map (nerveInclusion F) ≫ Q) := by
  classical
  let F := smallSimplicialSubsetDiagram K κ
  let p := simplicialRightConeDiagram.app K ≫ c
  choose q hq hqcol using hstage
  obtain ⟨r, hr, hcones⟩ := (extension_and_trivialKanFibrations F p q hq hqcol).1
  let i := prefixInclusion F
  let j := nerveInclusion F
  have hi := trivialKanFibrations_decompositionRestrict F p r hr
    (fun S ↦ (hcones S).symm ▸ hqcol S)
  have hFiltered := (isKappaFiltered_iff_shared _ _).1 (isKappaFiltered_smallSimplicialSubsets K hκ)
  let : IsDirectedOrder (SmallSimplicialSubsets K κ) :=
    ⟨fun a b ↦ by
      have hset := hasCardinalLT_of_finite ({a, b} : Set (SmallSimplicialSubsets K κ))
        κ hκ.aleph0_le
      obtain ⟨k, hk⟩ := LeanFormalizations.Quasicategories.exists_upperBound_of_isKappaFiltered_nerve
        hFiltered ({a, b} : Set (SmallSimplicialSubsets K κ)) hset
      exact ⟨k, hk a (by simp), hk b (by simp)⟩⟩
  let A : SmallSimplicialSubsets K κ →o K.Subcomplex := ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hLifts := (simplexLiftConditions_subcomplexDiagram_iff A).2
    (fun _ σ ↦ isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram A
      (iSup_smallSimplicialSubsets_eq_top K hκ) σ)
  have hj : IsRightAnodyne j := isRightAnodyne_nerveInclusion F hLifts.1 hLifts.2
  let restr := simplicialUndercategoryChange (r := p) r i (𝟙 C)
    (by rw [Category.comp_id, hr])
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hi
  let y := s.app (op ⦋0⦌) x
  have hy : restr.app (op ⦋0⦌) y = x :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) x) hs
  let Q := (simplicialUndercategoryVertexEquiv r y).val
  have hbase : simplicialRightConeDiagram.app _ ≫ Q = r :=
    (simplicialUndercategoryVertexEquiv r y).property
  have hres : simplicialRightConeFunctor.map i ≫ Q = c := by
    have hh := congrArg (fun z ↦ (simplicialUndercategoryVertexEquiv p z).val) hy
    rw [Equiv.apply_symm_apply] at hh
    rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp] at hh
    dsimp only [restr] at hh
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id] at hh
    rw [← simplicialUndercategoryVertexEquiv_apply_val] at hh
    exact hh
  refine ⟨Q, hres, fun S ↦ ?_, (isColimitDiagram_restrict_iff
    (isCofinal_of_isRightAnodyne hj) Q).1 ?_⟩
  · change IsColimitDiagram (coneMap F S ≫ simplicialRightConeDiagram.app _ ≫ Q)
    rw [hbase, hcones]
    exact hqcol S
  · apply (isInfinityColimit_iff_isColimitDiagram r y).1
    apply (isInitial_iff_of_trivialKanFibrations hi y).2
    change IsInfinityColimit p (restr.app (op ⦋0⦌) y)
    rw [hy]
    apply (isInfinityColimit_iff_isColimitDiagram p x).2
    simpa only [x, Equiv.apply_symm_apply] using hc

/-- The literal small presheaf quasicategory has all colimits indexed in the
universe of its values. -/
theorem hasSmallKappaFilteredColimits_printedPresheaves (A : SSet.{u}) (κ : Cardinal.{v}) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u+1, v, u} (printedPresheaves A) κ :=
  fun _ f ↦ exists_colimitDiagram_functorSpaces f

open MonoidalClosed in
/-- The literal representable is compact because its actual point slice classifies evaluation. -/
theorem isSmallKappaCompact_printedYonedaVertex {A : SSet.{u}}
    (a : A _⦋0⦌) (κ : Cardinal.{v}) :
    IsSmallKappaCompact.{u+1, v, u} (SSet.const (printedYonedaVertex a)) κ := by
  intro K _ hK c hc
  let : K.Quasicategory := hK.1
  let P := printedPresheaves A
  let x : Δ[0] ⟶ P := SSet.const (printedYonedaVertex a)
  let e := evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}
  let E := Over.mk pointedSpacesProjection.{u}
  let z := printedYonedaEvaluation_corepresentable a
  have h := zigzag_pullback c z
  let i := ((Over.pullbackComp c e).app E).symm
  have hpull := LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (c ≫ e)) leftFibrations_pointedSpacesProjection
  have hz : LeftFibrationCovariantZigzag (corepresentingLeftFibration x c)
      (Over.mk (pullback.snd pointedSpacesProjection (c ≫ e))) :=
    Relation.EqvGen.trans _ _ _ h (LeftFibrationCovariantZigzag.of_iso i hpull)
  exact (isColimitDiagram_corepresentingSpaces_iff x c).2
    ((isColimitDiagram_iff_geometric_corepresentingConeComparison x c _ hz).1
      ((isColimitDiagram_functorSpaces_iff c).1 hc (printedYonedaEvaluationVertex a)))

open DiagramDecomposition PointwiseKanExtension in
/-- The canonical density cone on the raw slice is the colimit of its
`κ`-small stages, with all the stage cones retained in the same extension. -/
theorem exists_printedYonedaDensityStageColimit (A : SSet.{u}) [A.Quasicategory]
    (X : (printedPresheaves A) _⦋0⦌) {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    let K := printedYonedaDensityIndex A X
    let F := smallSimplicialSubsetDiagram K κ
    ∃ Q : simplicialRightCone (decompositionSSet F) ⟶ printedPresheaves A,
      simplicialRightConeFunctor.map (prefixInclusion F) ≫ Q = printedYonedaDensityCone A X ∧
      (∀ S, IsColimitDiagram (coneMap F S ≫ simplicialRightConeDiagram.app _ ≫ Q)) ∧
      IsColimitDiagram (simplicialRightConeFunctor.map (nerveInclusion F) ≫ Q) := by
  let K := printedYonedaDensityIndex A X
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A X
  apply exists_colimitCone_smallSimplicialSubsets hκ _ (isColimitDiagram_printedYonedaDensityCone A X)
  intro S
  let : FunctorToTypes.Small.{u} S.val.toSSet := fun d ↦
    small_of_injective (f := fun x : S.val.toSSet.obj d ↦ (x.val : K.obj d)) Subtype.val_injective
  exact exists_colimitDiagram_functorSpaces
    (S.val.ι ≫ simplicialRightConeDiagram.app K ≫ printedYonedaDensityCone A X)


section Retracts

open MonoidalCategory MonoidalClosed
open SSet.HomotopyCategory (mk homMk)

private def homotopyEvaluation (T S : SSet.{u}) :
    T.HomotopyCategory ⥤ ((ihom T).obj S).HomotopyCategory ⥤ S.HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse
    ((SSet.truncation 2).obj T) ((SSet.truncation 2).obj ((ihom T).obj S)) ⋙
      (Functor.whiskeringRight _ _ _).obj (SSet.mapHomotopyCategory ((ihom.ev T).app S))

private theorem isIso_familyMap_of_retract {A B D : Type*} [Category A] [Category B]
    [Category D] (F : A ⥤ B ⥤ D) {x y : A} (r : Retract x y)
    {a b : B} (m : a ⟶ b) (hm : IsIso ((F.obj y).map m)) :
    IsIso ((F.obj x).map m) := by
  apply MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D) ?_ hm
  refine ⟨Arrow.homMk ((F.map r.i).app a) ((F.map r.i).app b) ((F.map r.i).naturality m).symm,
    Arrow.homMk ((F.map r.r).app a) ((F.map r.r).app b) ((F.map r.r).naturality m).symm, ?_⟩
  apply Arrow.hom_ext
  · exact congrArg (fun f : F.obj x ⟶ F.obj x ↦ f.app a)
      ((F.map_comp r.i r.r).symm.trans (by rw [r.retract, F.map_id]))
  · exact congrArg (fun f : F.obj x ⟶ F.obj x ↦ f.app b)
      ((F.map_comp r.i r.r).symm.trans (by rw [r.retract, F.map_id]))

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_evalAtVertex_of_retract {T S : SSet.{u}} {x y : T _⦋0⦌}
    (r : Retract (mk x) (mk y)) {a b : ((ihom T).obj S) _⦋0⦌}
    (e : SSet.Edge a b) (hy : IsIso (homMk (e.map (evalAtVertex y S)))) :
    IsIso (homMk (e.map (evalAtVertex x S))) := by
  have he (t : T _⦋0⦌) :
      IsIso (((homotopyEvaluation T S).obj (mk t)).map (homMk e)) ↔
        IsIso (homMk (e.map (evalAtVertex t S))) := by
    unfold evalAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    let ev := (ihom.ev T).app S
    change IsIso (homMk ((SSet.Edge.ofTruncated ((SSet.Edge.id t).toTruncated.tensor e.toTruncated)).map ev)) ↔
      IsIso (homMk ((e.map (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 _))).map ev))
    let j := CartesianMonoidalCategory.lift (SSet.const t : (ihom T).obj S ⟶ T) (𝟙 _)
    have ja : j.app (op ⦋0⦌) a = (t, a) := Prod.ext (const_vertex a t) rfl
    have jb : j.app (op ⦋0⦌) b = (t, b) := Prod.ext (const_vertex b t) rfl
    have eq : ((e.map j).ofEq ja jb) =
        SSet.Edge.ofTruncated ((SSet.Edge.id t).toTruncated.tensor e.toTruncated) := by
      apply SSet.Edge.ext
      exact Prod.ext (const_simplex_one e.edge t) rfl
    have hcast {W : SSet.{u}} {x x' y y' : W _⦋0⦌} (hx : x = x') (hy : y = y')
        (e : W.Edge x y) (f : W ⟶ S) :
        IsIso (homMk ((e.ofEq hx hy).map f)) ↔ IsIso (homMk (e.map f)) := by
      subst x' y'
      rw [edge_ofEq_refl]
    rw [← eq]
    exact hcast ja jb (e.map j) ev
  exact (he x).1 (isIso_familyMap_of_retract (homotopyEvaluation T S) r (homMk e) ((he y).2 hy))

private theorem isInfinityColimit_iff_isIso_comparison {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) {a b : (simplicialUndercategory p) _⦋0⦌}
    (ha : IsInfinityColimit p a) (e : SSet.Edge a b) :
    IsInfinityColimit p b ↔ IsIso (homMk (e.map (simplicialUndercategoryProjection p))) := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have hA := ha.isHInitial
  let hA' : Limits.IsInitial (mk a) := hA.isInitial_homotopyCategory.some
  constructor
  · intro hb
    let hB' : Limits.IsInitial (mk b) :=
      hb.isHInitial.isInitial_homotopyCategory.some
    have h : homMk e = (hA'.uniqueUpToIso hB').hom := hA'.hom_ext _ _
    let : IsIso (homMk e) := h.symm ▸ (hA'.uniqueUpToIso hB').isIso_hom
    exact (SSet.mapHomotopyCategory (simplicialUndercategoryProjection p)).map_isIso (homMk e)
  · intro h
    let : IsIso (homMk e) := isIso_homMk_of_isLeftFibration _
      (isLeftFibration_simplicialUndercategoryProjection p) e h
    apply (isInfinityColimit_iff_isHInitial p b).2
    exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk e))).1 hA

set_option backward.isDefEq.respectTransparency false in
/-- In a family of space-valued cones, colimit evaluation is closed under
retracts of parameters in the homotopy category. -/
theorem isColimitDiagram_evalAtVertex_of_retract {K T : SSet.{u+1}}
    [FunctorToTypes.Small.{u} K] {x y : T _⦋0⦌} (r : Retract (mk x) (mk y))
    (d : simplicialRightCone K ⟶ (ihom T).obj spaces.{u})
    (hy : IsColimitDiagram (d ≫ evalAtVertex y spaces.{u})) :
    IsColimitDiagram (d ≫ evalAtVertex x spaces.{u}) := by
  let C := (ihom T).obj spaces.{u}
  let : C.Quasicategory := functorSimplicialSet_quasicategory T spaces.{u}
  let p : K ⟶ C := simplicialRightConeDiagram.app K ≫ d
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSpaces (K := K) p
  let a := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  let b := (simplicialUndercategoryVertexEquiv p).symm ⟨d, rfl⟩
  have ha : IsInfinityColimit p a := (isInfinityColimit_iff_isColimitDiagram p a).2
    (by
      rw [show (simplicialUndercategoryVertexEquiv p a).val = c from congrArg Subtype.val
        ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨c, hc⟩)]
      exact hcol)
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let hA : Limits.IsInitial (mk a) := ha.isHInitial.isInitial_homotopyCategory.some
  obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (hA.to (mk b))
  let f := e.map (simplicialUndercategoryProjection p)
  have ev (t : T _⦋0⦌) : IsColimitDiagram (d ≫ evalAtVertex t spaces.{u}) ↔
      IsIso (homMk (f.map (evalAtVertex t spaces.{u}))) := by
    let k := evalAtVertex t spaces.{u}
    let g := simplicialUndercategoryPostcomp p k
    have ha' : IsInfinityColimit (p ≫ k) (g.app (op ⦋0⦌) a) := by
      apply (isInfinityColimit_iff_isColimitDiagram _ _).2
      rw [simplicialUndercategoryVertexEquiv_postcomp, show
        (simplicialUndercategoryVertexEquiv p a).val = c from congrArg Subtype.val
          ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨c, hc⟩)]
      exact (isColimitDiagram_functorSpaces_iff c).1 hcol t
    have he := isInfinityColimit_iff_isIso_comparison (p ≫ k) ha' (e.map g)
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp] at he
    have hb : (simplicialUndercategoryVertexEquiv p b).val = d :=
      congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨d, rfl⟩)
    change IsColimitDiagram ((simplicialUndercategoryVertexEquiv p b).val ≫ k) ↔ _ at he
    rw [hb] at he
    change IsColimitDiagram (d ≫ k) ↔
      IsIso (homMk (e.map (g ≫ simplicialUndercategoryProjection (p ≫ k)))) at he
    dsimp only [g, simplicialUndercategoryPostcomp] at he
    rw [simplicialUndercategoryChange_projection] at he
    exact he
  exact (ev x).2 (isIso_evalAtVertex_of_retract r f ((ev y).1 hy))

open CartesianMonoidalCategory in
private def liftTensor (A B : SSet.{u}) :
    (SSet.uliftFunctor.{u+1, u}).obj A ⊗ (SSet.uliftFunctor.{u+1, u}).obj B ⟶
      (SSet.uliftFunctor.{u+1, u}).obj (A ⊗ B) where
  app _ := ↾fun z ↦ ULift.up (z.1.down, z.2.down)
  naturality := by intros; rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
open CartesianMonoidalCategory in
/-- Compactness at any indexing bound is invariant under retracts of the
original vertices in the homotopy category. -/
theorem isSmallKappaCompact_of_retract {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} {κ : Cardinal.{v}} (r : Retract (mk x) (mk y))
    (hy : IsSmallKappaCompact.{u, v, shape} (SSet.const y) κ) :
    IsSmallKappaCompact.{u, v, shape} (SSet.const x) κ := by
  intro K _ hK c hc
  let L := SSet.uliftFunctor.{u+1, u}
  let T := L.obj C.op
  let k := liftCorepresentingCone c
  let H : T ⊗ simplicialRightCone (L.obj K) ⟶ spaces.{u} :=
    lift (snd _ _ ≫ k ≫ L.map (opFunctorCompOpFunctorIso.app C).inv) (fst _ _) ≫
      liftTensor C.op.op C.op ≫ printedYonedaMap C.op
  let d := curry H
  let : FunctorToTypes.Small.{u} (L.obj K) := fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u+1} _))
  have hev (a : C _⦋0⦌) :
      d ≫ evalAtVertex (ULift.up (SSet.opObjEquiv.symm a) : T _⦋0⦌) spaces.{u} =
        k ≫ corepresentingSpaces (SSet.const a) := by
    rw [comp_evalAtVertex, uncurry_curry]
    simp only [corepresentingSpaces, SSet.yonedaEquiv_const, printedCovariantYonedaRestriction]
    simp only [H, ← Category.assoc]
    apply congrArg (· ≫ printedYonedaMap C.op)
    have hh : lift (SSet.const (ULift.up (opObjEquiv.symm a) : T _⦋0⦌)) (𝟙 _) ≫
        lift (snd T _ ≫ k ≫ L.map (opFunctorCompOpFunctorIso.app C).inv) (fst T _) =
        lift (k ≫ L.map (opFunctorCompOpFunctorIso.app C).inv)
          (SSet.const (ULift.up (opObjEquiv.symm a) : T _⦋0⦌)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [Category.assoc] at hh ⊢
    rw [← Category.assoc, hh]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  obtain ⟨i, hi⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom r.i
  obtain ⟨j, hj⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom r.r
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := i) (f := j) (g := SSet.Edge.id x) (by rw [hi, hj]; exact r.retract.trans (HomotopyCategory.homMk_id x).symm)
  let ex : T.Edge (ULift.up (opObjEquiv.symm x)) (ULift.up (opObjEquiv.symm y)) :=
    SSet.Edge.mk (ULift.up (opEdge j).edge) (congrArg ULift.up (opEdge j).src_eq)
      (congrArg ULift.up (opEdge j).tgt_eq)
  let ey : T.Edge (ULift.up (opObjEquiv.symm y)) (ULift.up (opObjEquiv.symm x)) :=
    SSet.Edge.mk (ULift.up (opEdge i).edge) (congrArg ULift.up (opEdge i).src_eq)
      (congrArg ULift.up (opEdge i).tgt_eq)
  let t' := opTriangle t
  let b : T _⦋0⦌ := ULift.up (opObjEquiv.symm x)
  have ht' : SSet.Edge.CompStruct ex ey (SSet.Edge.id (X := T) b) :=
    SSet.Edge.CompStruct.mk (ULift.up t'.simplex) (congrArg ULift.up t'.d₂)
      (congrArg ULift.up t'.d₀) (by
        change ULift.up (C.op.δ 1 t'.simplex) = ULift.up (SSet.Edge.id (opObjEquiv.symm x)).edge
        exact (congrArg ULift.up t'.d₁).trans
          (congrArg (fun e : C.op.Edge (opObjEquiv.symm x) (opObjEquiv.symm x) ↦ ULift.up e.edge)
            (opEdge_id x)))
  let b' : T _⦋0⦌ := ULift.up (opObjEquiv.symm y)
  let rr : Retract (HomotopyCategory.mk (X := T) b) (HomotopyCategory.mk (X := T) b') :=
    ⟨homMk ex, homMk ey, (HomotopyCategory.homMk_comp_homMk ht').trans (HomotopyCategory.homMk_id b)⟩
  rw [← hev x]
  apply isColimitDiagram_evalAtVertex_of_retract rr
  rw [hev y]
  exact hy hK c hc

end Retracts


section IdentityFactorization

open MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint fixedSourceArrows
  fixedSourceArrowsInclusion fixedSourceArrowsTarget leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge evaluatedEdge_naturality)
open SSet.HomotopyCategory (mk homMk)

private def arrowAt {T C : SSet.{u}} (f : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    {s t : T ⟶ C} (hs : f ≫ arrowEndpoint C 0 = s) (ht : f ≫ arrowEndpoint C 1 = t)
    (a : T _⦋0⦌) : C.Edge (s.app _ a) (t.app _ a) :=
  (evaluatedEdge (f.app _ a)).ofEq (congrArg (fun g ↦ g.app (op ⦋0⦌) a) hs)
    (congrArg (fun g ↦ g.app (op ⦋0⦌) a) ht)

set_option backward.isDefEq.respectTransparency false in
private theorem arrowAt_naturality {T C : SSet.{u}}
    (f : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) {s t : T ⟶ C}
    (hs : f ≫ arrowEndpoint C 0 = s) (ht : f ≫ arrowEndpoint C 1 = t)
    {a b : T _⦋0⦌} (e : T.Edge a b) :
    homMk (e.map s) ≫ homMk (arrowAt f hs ht b) =
      homMk (arrowAt f hs ht a) ≫ homMk (e.map t) := by
  subst s t
  exact evaluatedEdge_naturality (homMk (e.map f))

private theorem const_edge {T C : SSet.{u}} {a b : T _⦋0⦌}
    (e : T.Edge a b) (x : C _⦋0⦌) :
    (e.map (SSet.const x)).ofEq (const_vertex a x) (const_vertex b x) = SSet.Edge.id x := by
  apply SSet.Edge.ext
  exact const_simplex_one e.edge x

set_option backward.isDefEq.respectTransparency false in
/-- The actual cylinder edge from a diagram vertex to its specified cone apex. -/
def rightConeLegEdge {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) (a : K _⦋0⦌) :
    C.Edge ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) a)
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
  let x := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
  have hx : simplicialRightConePoint.app K ≫ c = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  exact (arrowAt (curry (coneCylinderCollapse K ≫ c))
    (s := simplicialRightConeDiagram.app K ≫ c) (t := SSet.const x)
    (by rw [curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint_zero_coneCylinderCollapse]; rfl)
    (by rw [curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint_one_coneCylinderCollapse,
      Category.assoc]; exact (congrArg (SSet.stdSimplex.isTerminalObj₀.from K ≫ ·) hx).trans (SSet.comp_const _ _)) a).ofEq
    rfl (const_vertex a x)

private theorem arrowAt_edge_curry {T C : SSet.{u}} (H : (Δ[1] : SSet.{u}) ⊗ T ⟶ C)
    {s t : T ⟶ C} (hs : curry H ≫ arrowEndpoint C 0 = s)
    (ht : curry H ≫ arrowEndpoint C 1 = t) (a : T _⦋0⦌) :
    (arrowAt (curry H) hs ht a).edge = H.app _ (
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.intervalEdge.edge,
      (SSet.Edge.id a).edge) := by
  rw [show (arrowAt (curry H) hs ht a).edge = (evaluatedEdge ((curry H).app _ a)).edge from rfl,
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge, ← SSet.Edge.map_id]
  change (((Δ[1] : SSet.{u}) ◁ curry H) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C).app
      (op ⦋1⦌) (_, (SSet.Edge.id a).edge) = H.app _ (_, (SSet.Edge.id a).edge)
  rw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  rfl

/-- The edge of the specified cone leg is the image of the interval at the
given vertex under the original cone cylinder. -/
theorem rightConeLeg_edge_eq {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C)
    (a : K _⦋0⦌) :
    (rightConeLegEdge c a).edge = (coneCylinderCollapse K ≫ c).app (op ⦋1⦌)
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.intervalEdge.edge,
        (SSet.Edge.id a).edge) := by
  exact arrowAt_edge_curry (coneCylinderCollapse K ≫ c) rfl rfl a

/-- The original leg is the image under the given cone of the leg in its shape. -/
theorem rightConeLeg_edge {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C)
    (a : K _⦋0⦌) :
    (rightConeLegEdge c a).edge = c.app (op ⦋1⦌) (rightConeLegEdge (𝟙 _) a).edge := by
  rfl

private def fixedEndpointClasses {U C : SSet.{u}} {x y : C _⦋0⦌}
    (g : U ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₀ : g ≫ arrowEndpoint C 0 = SSet.const x) (h₁ : g ≫ arrowEndpoint C 1 = SSet.const y) :
    π₀ U → (mk x ⟶ mk y) :=
  π₀.lift (fun z ↦ homMk ((arrowAt g h₀ h₁ z).ofEq (const_vertex z x) (const_vertex z y)))
    fun a b e ↦ by
      have hn := arrowAt_naturality g h₀ h₁ e
      have hSquare {x₀ x₁ y₀ y₁ : C _⦋0⦌}
          (hx₀ : x₀ = x) (hx₁ : x₁ = x) (hy₀ : y₀ = y) (hy₁ : y₁ = y)
          (l : C.Edge x₀ x₁) (r : C.Edge y₀ y₁) (a' : C.Edge x₀ y₀) (b' : C.Edge x₁ y₁)
          (hl : l.ofEq hx₀ hx₁ = SSet.Edge.id x) (hr : r.ofEq hy₀ hy₁ = SSet.Edge.id y)
          (h : homMk l ≫ homMk b' = homMk a' ≫ homMk r) :
          homMk (a'.ofEq hx₀ hy₀) = homMk (b'.ofEq hx₁ hy₁) := by
        subst x₀ x₁ y₀ y₁
        change l = _ at hl
        change r = _ at hr
        simpa only [edge_ofEq_refl, hl, hr, HomotopyCategory.homMk_id, Category.id_comp, Category.comp_id] using h.symm
      exact hSquare _ _ _ _ _ _ _ _ (const_edge e x) (const_edge e y) hn

set_option backward.isDefEq.respectTransparency false in
/-- Actual compactness factors the identity through a leg of the original
filtered colimit cone, in the homotopy category of the ambient quasicategory. -/
theorem exists_factor_identity_of_isSmallKappaCompact {K C : SSet.{u}} [C.Quasicategory]
    [FunctorToTypes.Small.{shape} K] {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (h : IsSmallKappaCompact.{u, v, shape}
      (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))) κ) :
    let x := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
    ∃ (a : K _⦋0⦌) (s : C.Edge x ((simplicialRightConeDiagram.app K ≫ c).app _ a)),
      homMk s ≫ homMk (rightConeLegEdge c a) = 𝟙 (mk x) := by
  let x := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
  let j := simplicialRightConePoint.app K
  let i := simplicialRightConeDiagram.app K
  let E := corepresentingCylinderFamily x c
  let p := E.hom
  have hp := leftFibrations_corepresentingCylinderFamily x c
  let : K.Quasicategory := hK.1
  let : (simplicialRightCone K).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K Δ[0]
  let m := corepresentingLeftFibrationToCylinder (rfl : SSet.const x = SSet.const x) c
  have hm := categoricalEquivalences_corepresentingLeftFibrationToCylinder (rfl : SSet.const x = SSet.const x) c
  have hz : LeftFibrationCovariantZigzag (corepresentingLeftFibration (SSet.const x) c) E :=
    Relation.EqvGen.rel _ _ ⟨(isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_corepresentingLeftFibration (SSet.const x) c), hp, m,
      covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m hm⟩
  have hgeo : simplicialGeometricWeakEquivalences (pullback.fst p i) :=
    (hz.geometric_restriction_iff i).1 ((isColimitDiagram_corepresentingSpaces_iff _ c).1 (h hK c hc))
  let f : E.left ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    pullback.fst (fixedSourceArrowsTarget x) c ≫ fixedSourceArrowsInclusion x
  have h₀ : f ≫ arrowEndpoint C 0 = SSet.const x := by
    rw [Category.assoc]
    change _ ≫ pullback.fst (arrowEndpoint C 0) (SSet.const x : Δ[0] ⟶ C) ≫ _ = _
    rw [pullback.condition]
    simp [SSet.comp_const]
  have h₁ : f ≫ arrowEndpoint C 1 = p ≫ c :=
    Category.assoc .. |>.trans pullback.condition
  let A := pullback p j
  let inc : A ⟶ E.left := pullback.fst p j
  have hA₀ : (inc ≫ f) ≫ arrowEndpoint C 0 = SSet.const x := by
    rw [Category.assoc, h₀, SSet.comp_const]
  have hx : j ≫ c = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hA₁ : (inc ≫ f) ≫ arrowEndpoint C 1 = SSet.const x := by
    rw [Category.assoc, h₁, ← Category.assoc, pullback.condition, Category.assoc, hx, SSet.comp_const]
  let label := fixedEndpointClasses (inc ≫ f) hA₀ hA₁
  let idAr := (LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv (T := (Δ[0] : SSet.{u})) x).symm
    ⟨SSet.const x, SSet.comp_const _ _⟩
  have hidAr : idAr ≫ fixedSourceArrowsTarget x = SSet.const x := by
    rw [← LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_target,
      Equiv.apply_symm_apply, SSet.comp_const]
  let idE : (Δ[0] : SSet.{u}) ⟶ E.left := pullback.lift idAr j (hidAr.trans hx.symm)
  let idA : (Δ[0] : SSet.{u}) ⟶ A := pullback.lift idE (𝟙 _)
    (by change idE ≫ pullback.snd (fixedSourceArrowsTarget x) c = _; simp [idE])
  let identity := SSet.yonedaEquiv idA
  have hidentity : label (π₀.mk identity) = 𝟙 (mk x) := by
    change homMk ((arrowAt (inc ≫ f) hA₀ hA₁ identity).ofEq _ _) = _
    rw [← HomotopyCategory.homMk_id]
    congr 1
    apply SSet.Edge.ext
    change (evaluatedEdge ((inc ≫ f).app _ identity)).edge = _
    have hX : idA ≫ (inc ≫ f) = idAr ≫ fixedSourceArrowsInclusion x := by
      simp [inc, f, idA, idE, ← Category.assoc]
    have hU : idAr ≫ fixedSourceArrowsInclusion x =
        curry (SSet.const x : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ C) := by
      apply uncurry_injective
      rw [uncurry_curry, ← LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_uncurry,
        Equiv.apply_symm_apply]
    rw [← SSet.yonedaEquiv_comp, hX, hU]
    let H : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
    have he (k : Fin 2) : curry H ≫ arrowEndpoint C k = SSet.const x := by
      rw [curry_arrowEndpoint, SSet.comp_const]
    have hId : SSet.yonedaEquiv (curry H) = (curry H).app (op ⦋0⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := by rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    rw [hId]
    exact (arrowAt_edge_curry H (he 0) (he 1) (SSet.yonedaEquiv (𝟙 _))).trans
      (const_simplex_one _ x)
  have surj := ((isIso_iff_bijective (π₀Functor.map (pullback.fst p i))).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ hgeo)).surjective
  obtain ⟨b', hb'⟩ := surj (π₀.mk (inc.app (op ⦋0⦌) identity))
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b'
  let a := (pullback.snd p i).app (op ⦋0⦌) b
  let w := (pullback.fst p i).app (op ⦋0⦌) b
  have hw : p.app (op ⦋0⦌) w = i.app (op ⦋0⦌) a :=
    congrArg (fun g : pullback p i ⟶ simplicialRightCone K ↦ g.app (op ⦋0⦌) b) pullback.condition
  let leg := (rightConeLegEdge (𝟙 (simplicialRightCone K)) a).ofEq
    (by simpa only [Category.comp_id] using hw.symm)
    (by rw [Category.comp_id])
  obtain ⟨z, e, hzp, hep⟩ := exists_edge_lift_of_sourceHorn p
    ((isLeftFibration_iff_leftFibrations _).2 hp 0 0 (by decide)) leg
  let aZ : (Δ[0] : SSet.{u}) ⟶ A := pullback.lift (SSet.const z : Δ[0] ⟶ E.left) (𝟙 (Δ[0] : SSet.{u}))
    (by rw [SSet.const_comp, hzp, Category.id_comp]; exact (point_eq_const j).symm)
  let az := SSet.yonedaEquiv aZ
  have haz : inc.app (op ⦋0⦌) az = z := by
    rw [← SSet.yonedaEquiv_comp]
    simp [inc, aZ, SSet.yonedaEquiv_const]
  have hinc := ((isIso_iff_bijective (π₀Functor.map inc)).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _
      (simplicialGeometricWeakEquivalences_of_isCofinal
        (isCofinal_leftFibration_rightCone_apexInclusion p hp)))).injective
  have hsame : π₀.mk az = π₀.mk identity := by
    apply hinc
    change mapπ₀ inc (π₀.mk az) = mapπ₀ inc (π₀.mk identity)
    rw [mapπ₀_mk, mapπ₀_mk, haz]
    exact (π₀.sound e).symm.trans hb'
  have hid : label (π₀.mk az) = 𝟙 (mk x) := (congrArg label hsame).trans hidentity
  let s := (arrowAt f h₀ h₁ w).ofEq (const_vertex w x)
    (congrArg (fun t ↦ c.app (op ⦋0⦌) t) hw)
  refine ⟨a, s, ?_⟩
  have hnat := arrowAt_naturality f h₀ h₁ e
  -- Identify the edge in the comparison square with the leg of the original cone.
  have htgt : (p ≫ c).app (op ⦋0⦌) z = x := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hzp, ← SSet.yonedaEquiv_comp]
  have hsrc : (p ≫ c).app (op ⦋0⦌) w =
      (i ≫ c).app (op ⦋0⦌) a := congrArg (fun t ↦ c.app (op ⦋0⦌) t) hw
  have heq : (e.map (p ≫ c)).ofEq hsrc htgt = rightConeLegEdge c a := by
    apply SSet.Edge.ext
    rw [rightConeLeg_edge]
    exact congrArg (fun ed ↦ c.app (op ⦋1⦌) ed.edge) hep
  have hArrow : (arrowAt f h₀ h₁ z).ofEq (const_vertex z x) htgt =
      (arrowAt (inc ≫ f) hA₀ hA₁ az).ofEq (const_vertex az x) (const_vertex az x) := by
    apply SSet.Edge.ext
    change (evaluatedEdge (f.app _ z)).edge = (evaluatedEdge (f.app _ (inc.app _ az))).edge
    rw [haz]
  change homMk ((arrowAt (inc ≫ f) hA₀ hA₁ az).ofEq _ _) = _ at hid
  rw [← hArrow] at hid
  have hSquare {x₀ x₁ y₀ y₁ y₀' : C _⦋0⦌}
      (hx₀ : x₀ = x) (hx₁ : x₁ = x) (hy₀ : y₀ = y₀') (hy₁ : y₁ = x)
      (l : C.Edge x₀ x₁) (r : C.Edge y₀ y₁) (a' : C.Edge x₀ y₀) (b' : C.Edge x₁ y₁)
      (hl : l.ofEq hx₀ hx₁ = SSet.Edge.id x)
      (h : homMk l ≫ homMk b' = homMk a' ≫ homMk r) :
      homMk (a'.ofEq hx₀ hy₀) ≫ homMk (r.ofEq hy₀ hy₁) = homMk (b'.ofEq hx₁ hy₁) := by
    subst x₀ x₁ y₀ y₁
    change l = _ at hl
    simpa only [edge_ofEq_refl, hl, HomotopyCategory.homMk_id, Category.id_comp] using h.symm
  have hh := hSquare (const_vertex w x) (const_vertex z x) hsrc htgt _ _ _ _ (const_edge e x) hnat
  rw [heq] at hh
  exact hh.trans hid


end IdentityFactorization


open DiagramDecomposition PointwiseKanExtension in
/-- A stage is the restriction of the literal Yoneda diagram to its actual
simplicial subset. Its comparison arrow is the leg of the filtered density cone. -/
theorem exists_printedYonedaDensityStageRetract (A : SSet.{u}) [A.Quasicategory]
    (X : (printedPresheaves A) _⦋0⦌) {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hX : IsSmallKappaCompact.{u+1, v, u} (SSet.const X) κ) :
    let K := printedYonedaDensityIndex A X
    let F := smallSimplicialSubsetDiagram K κ
    ∃ (Q : simplicialRightCone (decompositionSSet F) ⟶ printedPresheaves A)
      (S : SmallSimplicialSubsets K κ),
      let c := simplicialRightConeFunctor.map (nerveInclusion F) ≫ Q
      let q := coneMap F S ≫ simplicialRightConeDiagram.app _ ≫ Q
      let a : (nerve (SmallSimplicialSubsets K κ)) _⦋0⦌ := nerveEquiv.symm S
      simplicialRightConeFunctor.map (prefixInclusion F) ≫ Q = printedYonedaDensityCone A X ∧
      IsColimitDiagram c ∧ IsColimitDiagram q ∧
      simplicialRightConeDiagram.app S.val.toSSet ≫ q = S.val.ι ≫ printedYonedaDensityDiagram A X ∧
      SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c) = X ∧
      (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) a =
        SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q) ∧
      ∃ s : (printedPresheaves A).Edge
        (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c))
        ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) a),
        SSet.HomotopyCategory.homMk s ≫ SSet.HomotopyCategory.homMk (rightConeLegEdge c a) = 𝟙 _ := by
  let K := printedYonedaDensityIndex A X
  let F := smallSimplicialSubsetDiagram K κ
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A X
  let : FunctorToTypes.Small.{u} (nerve (SmallSimplicialSubsets K κ)) :=
    small_nerve_smallSimplicialSubsets K κ
  obtain ⟨Q, hQ, hstage, hcol⟩ := exists_printedYonedaDensityStageColimit A X hκ
  let c : simplicialRightCone (nerve (SmallSimplicialSubsets K κ)) ⟶ printedPresheaves A :=
    simplicialRightConeFunctor.map (nerveInclusion F) ≫ Q
  have hpoint {L : SSet.{u+1}} (f : L ⟶ decompositionSSet F) :
      simplicialRightConePoint.app L ≫ simplicialRightConeFunctor.map f =
        simplicialRightConePoint.app (decompositionSSet F) := by
    have hnat := (simplicialRightConePoint.naturality f).symm
    exact hnat.trans (Category.id_comp _)
  have hX' : SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c) = X := by
    have h1 := congrArg ((simplicialRightConePoint.app K) ≫ ·) hQ
    change simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map (prefixInclusion F) ≫ Q =
      simplicialRightConePoint.app K ≫ printedYonedaDensityCone A X at h1
    rw [← Category.assoc, hpoint, printedYonedaDensityCone_apex] at h1
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
      simplicialRightConeFunctor.map (nerveInclusion F) ≫ Q) = _
    rw [← Category.assoc, hpoint, h1, SSet.yonedaEquiv_const]
  obtain ⟨a, s, hs⟩ := exists_factor_identity_of_isSmallKappaCompact
    (isKappaFiltered_smallSimplicialSubsets K hκ) c hcol (hX'.symm ▸ hX)
  let S : SmallSimplicialSubsets K κ := nerveEquiv a
  have ha : nerveEquiv.symm S = a := Equiv.symm_apply_apply _ _
  refine ⟨Q, S, hQ, hcol, hstage S, ?_, hX', ?_, ?_⟩
  · change simplicialRightConeDiagram.app (F.obj S).left ≫ coneMap F S ≫
      simplicialRightConeDiagram.app (decompositionSSet F) ≫ Q = _
    have hbase := congrArg ((simplicialRightConeDiagram.app K) ≫ ·) hQ
    change simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map (prefixInclusion F) ≫ Q = _ at hbase
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
      printedYonedaDensityCone_diagram] at hbase
    simp only [Functor.id_obj, Functor.id_map] at hbase
    rw [← Category.assoc, ← Category.assoc, simplicialRightConeDiagram_coneMap, Category.assoc,
      Category.assoc, hbase]
    rfl
  · have hnat := (simplicialRightConeDiagram.naturality (nerveInclusion F)).symm
    have hu : simplicialRightConeDiagram.app _ ≫ c =
        nerveInclusion F ≫ simplicialRightConeDiagram.app _ ≫ Q := by
      change simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map (nerveInclusion F) ≫ Q = _
      exact (Category.assoc ..).symm.trans ((congrArg (· ≫ Q) hnat).trans (Category.assoc ..))
    change (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm S) =
      SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj S).left ≫ coneMap F S ≫
        simplicialRightConeDiagram.app (decompositionSSet F) ≫ Q)
    rw [hu, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (simplicialRightConeDiagram.app _ ≫ Q).app _ (vertex F S) =
      (simplicialRightConeDiagram.app _ ≫ Q).app _
        ((coneMap F S).app _ (simplicialRightConeVertex _))
    rw [coneMap_vertex]
  · rw [ha]
    exact ⟨s, hs⟩

/-- A colimit of a `κ`-small diagram of literal Yoneda presheaves, together
with a retract of its actual apex in the homotopy category. The diagram has
degreewise size in the original universe of the presheaf values. -/
@[expose] def IsRetractOfSmallPrintedYonedaColimit (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) (κ : Cardinal.{v}) : Prop :=
  ∃ (K : SSet.{u+1}) (_ : FunctorToTypes.Small.{u} K)
    (p : K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) (q : simplicialRightCone K ⟶ printedPresheaves A),
    IsKappaSmall K κ ∧ IsColimitDiagram q ∧
      simplicialRightConeDiagram.app K ≫ q = p ≫ printedYonedaEmbedding A ∧
      Nonempty (Retract (SSet.HomotopyCategory.mk X)
        (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q))))

set_option backward.isDefEq.respectTransparency false in
open DiagramDecomposition PointwiseKanExtension in
/-- **HTT Proposition 5.3.4.17.** Compact presheaves are exactly the retracts
of colimits of κ-small diagrams of literal representables. -/
theorem isSmallKappaCompact_printedPresheaf_iff (A : SSet.{u}) [A.Quasicategory]
    (X : (printedPresheaves A) _⦋0⦌) {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsSmallKappaCompact.{u+1,v,u} (SSet.const X) κ ↔
      IsRetractOfSmallPrintedYonedaColimit A X κ := by
  constructor
  · intro hX
    obtain ⟨Q, S, _, _, hq, hbase, hx, hy, s, hs⟩ := exists_printedYonedaDensityStageRetract A X hκ hX
    let K := printedYonedaDensityIndex A X
    let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A X
    let p := S.val.ι ≫ linkProjection (printedYonedaEmbedding A)
      (SSet.const X : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A)
    refine ⟨S.val.toSSet, (fun d ↦ small_of_injective (f := fun x : S.val.toSSet.obj d ↦
      (x.val : K.obj d)) Subtype.val_injective), p, _, S.property, hq, ?_, ?_⟩
    · simpa only [p, Category.assoc] using hbase
    · let r := rightConeLegEdge (simplicialRightConeFunctor.map
          (nerveInclusion (smallSimplicialSubsetDiagram K κ)) ≫ Q) (nerveEquiv.symm S)
      have step {x y x' y' : (printedPresheaves A) _⦋0⦌} (ex : x = x') (ey : y = y')
          (a : (printedPresheaves A).Edge x y) (b : (printedPresheaves A).Edge y x)
          (h : SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk b = 𝟙 _) :
          Nonempty (Retract (SSet.HomotopyCategory.mk x') (SSet.HomotopyCategory.mk y')) := by
        subst x' y'
        exact ⟨⟨_, _, h⟩⟩
      exact step hx hy s r hs
  · rintro ⟨K, hSmall, p, q, hK, hq, hp, ⟨r⟩⟩
    let : FunctorToTypes.Small.{u} K := hSmall
    have hVert (a : K _⦋0⦌) :
        IsSmallKappaCompact.{u+1,v,u}
          ((SSet.const a : (Δ[0] : SSet.{u+1}) ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ q) κ := by
      rw [hp, ← Category.assoc, SSet.const_comp, SSet.const_comp]
      exact isSmallKappaCompact_printedYonedaVertex ((p.app (op ⦋0⦌) a).down) κ
    have compactApex : IsSmallKappaCompact.{u+1,v,u} (simplicialRightConePoint.app K ≫ q) κ :=
      @isSmallKappaCompact_colimitConePoint.{u+1,v,u} K (printedPresheaves A) inferInstance κ hκ
        (hasSmallKappaFilteredColimits_printedPresheaves A κ) hK q hq hVert
    have hY : IsSmallKappaCompact.{u+1,v,u}
        (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q))) κ :=
      point_eq_const (simplicialRightConePoint.app K ≫ q) ▸ compactApex
    exact @isSmallKappaCompact_of_retract.{u+1,v,u} (printedPresheaves A) inferInstance X
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) κ r hY

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.4.17**, with the diagram in the original small
quasicategory. The lift in the cone's domain places that very diagram in
the ambient universe of the printed presheaf quasicategory. -/
theorem isSmallKappaCompact_printedPresheaf_iff_exists_small_diagram (A : SSet.{u})
    [A.Quasicategory] (X : (printedPresheaves A) _⦋0⦌) {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    IsSmallKappaCompact.{u+1, v, u} (SSet.const X) κ ↔
      ∃ (K : SSet.{u}) (p : K ⟶ A)
        (q : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ printedPresheaves A),
        IsKappaSmall K κ ∧ IsColimitDiagram q ∧
          simplicialRightConeDiagram.app _ ≫ q =
            (SSet.uliftFunctor.{u+1,u}).map p ≫ printedYonedaEmbedding A ∧
          Nonempty (Retract (SSet.HomotopyCategory.mk X)
            (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q)))) := by
  rw [isSmallKappaCompact_printedPresheaf_iff A X hκ]
  constructor
  · rintro ⟨K, hSmall, p, q, hK, hq, hp, r⟩
    let : FunctorToTypes.Small.{u} K := hSmall
    let L := SSet.uliftFunctor.{u+1, u}
    let e := simplicialShrinkLiftIso K
    let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u+1}
    let p' := ff.preimage (e.hom ≫ p)
    let q' := simplicialRightConeFunctor.map e.hom ≫ q
    refine ⟨FunctorToTypes.shrink.{u} K, p', q',
      (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff _ _).1 (hK.of_mono e.hom),
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) q).1 hq, ?_, ?_⟩
    · have hm : L.map p' = e.hom ≫ p := ff.map_preimage _
      rw [hm, Category.assoc, ← hp, ← Category.assoc]
      exact (Category.assoc ..).symm.trans
        (congrArg (· ≫ q) (simplicialRightConeDiagram.naturality e.hom).symm)
    · have hq' : simplicialRightConePoint.app _ ≫ q' = simplicialRightConePoint.app K ≫ q := by
        change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map e.hom ≫ q = _
        rw [← Category.assoc]
        exact congrArg (· ≫ q)
          ((simplicialRightConePoint.naturality e.hom).symm.trans (Category.id_comp _))
      rw [hq']
      exact r
  · rintro ⟨K, p, q, hK, hq, hp, r⟩
    exact ⟨_, (fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u+1} _))), _, q,
      (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff _ _).2 hK, hq, hp, r⟩

end

end HigherToposTheory
