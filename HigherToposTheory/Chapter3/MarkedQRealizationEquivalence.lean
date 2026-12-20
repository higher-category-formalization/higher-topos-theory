module

public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import HigherToposTheory.Chapter4.FatJoinGeneral
import LeanFormalizations.Quasicategories.StandardFatPointJoinEquivalence
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter3.MarkedMappingPushouts
import HigherToposTheory.Chapter3.MarkedMappingFunctoriality
import HigherToposTheory.Chapter3.SharpMappingFibration
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import HigherToposTheory.Chapter1.CoherentTriangleHom
public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
public import HigherToposTheory.Chapter2.PointBaseStraightening
import HigherToposTheory.Chapter1.CoherentPosetHom
import LeanFormalizations.Quasicategories.RightMappingCoherentWeightIso

/-!
# The Cartesian equivalence from marked Q-realization

[HTT Proposition 3.2.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=195)
(April 9, 2017, printed p. 177). The source is the value of the original marked
straightening over the point. The isomorphism of relative cones identifies its
underlying simplicial set with Q-realization, and the long edge of each joined
marked triangle projects to the edge that indexed it.

The initial-segment deformation of each subdivision quotient has constant
vertex tracks. The categorical simplex criterion extends the resulting
equivalence to all simplicial sets. To incorporate markings, present each
marked object as a pushout that attaches its marked edges. The two sharp
mapping spaces form a pullback over the restriction along the common marking
inclusion. This restriction is a Kan fibration, so pulling back the unmarked
comparison gives the required homotopy equivalence of sharp mapping spaces.
-/

universe u

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories hiding rightMappingRealization rightMappingCoherentWeightIso
open scoped Simplicial


namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
open SubdivisionCollapseQuotient in
private theorem deformation_vertex (n : ℕ) (v : (SubdivisionCollapseQuotient.obj.{u} n) _⦋0⦌) :
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ deformation n =
      fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const v := by
  refine Quotient.inductionOn v fun x ↦ ?_
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  let D := op ⦋d⦌
  apply ConcreteCategory.hom_ext
  rintro ⟨z, t⟩
  change (mk n).app D (enlarge ((SimplexCategory.sd.obj ⦋n⦌).map
    (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op x) t) =
    (mk n).app D ((SimplexCategory.sd.obj ⦋n⦌).map
    (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op x)
  apply mk_eq_iff.mpr
  let s : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.obj 0
  refine ⟨(subdivisionMaximum n s).down, fun j ↦ ?_⟩
  let m := subdivisionMaximum n s
  let tj := (stdSimplex.objEquiv t).toOrderHom j
  change m ∈ (enlargeSet s tj).finset ∧ m ∈ s.finset ∧
    ∀ k : Fin (n + 1), m.down < k →
      (ULift.up k ∈ (enlargeSet s tj).finset ↔ ULift.up k ∈ s.finset)
  have hs : m ∈ s.finset := s.finset.max'_mem s.nonempty
  by_cases ht : tj = 0
  · simp [enlargeSet, ht, hs]
  · simp only [enlargeSet, ht, ↓reduceIte]
    refine ⟨?_, hs, fun k hk ↦ iff_of_false ?_ ?_⟩
    · exact (PartialOrder.NonemptyFiniteChains.le_iff _ _).mp (le_initialSegment_maximum s) hs
    · intro h
      change ULift.up k ∈ Finset.univ.filter (· ≤ m) at h
      exact (not_le_of_gt hk) ((Finset.mem_filter.mp h).2)
    · intro h
      exact (not_le_of_gt hk) (s.finset.le_max' _ h)

set_option backward.isDefEq.respectTransparency false in
open SubdivisionCollapseQuotient in
private theorem categoricalEquivalences_subdivisionQuotientProjection (n : ℕ) :
    categoricalEquivalences (subdivisionQuotientProjection.{u}.app ⦋n⦌) := by
  let A := SubdivisionCollapseQuotient.obj.{u} n
  let H : (Δ[1] : SSet.{u}) ⊗ A ⟶ A := (β_ _ _).hom ≫ deformation n
  have flipTwice : (β_ A (Δ[1] : SSet.{u})).hom ≫ (β_ (Δ[1] : SSet.{u}) A).hom = 𝟙 _ :=
    SymmetricCategory.symmetry A (Δ[1] : SSet.{u})
  have h0 : leftCylinderEndpoint 0 A ≫ H = 𝟙 A := by
    dsimp only [H]
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact deformation_zero n
  have h1 : leftCylinderEndpoint 1 A ≫ H =
      subdivisionQuotientProjection.app ⦋n⦌ ≫ sectionMap n := by
    dsimp only [H]
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact deformation_one n
  have hv (v : A _⦋0⦌) : ((Δ[1] : SSet.{u}) ◁ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A)) ≫ H =
      snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const v := by
    dsimp only [H]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, deformation_vertex,
      CartesianMonoidalCategory.braiding_hom_fst_assoc]
  apply (categoricalEquivalences_op_iff _).1
  refine (categoricalEquivalences_of_vertex_constant_deformation
    (p := SSet.opFunctor.map (subdivisionQuotientProjection.app ⦋n⦌))
    (s := SSet.opFunctor.map (sectionMap n)) ?_
    ((cylinderReverse A).hom ≫ SSet.opFunctor.map H) ?_ ?_ ?_).1
  · rw [← Functor.map_comp, sectionMap_projection]
    exact SSet.opFunctor.map_id _
  · change leftCylinderEndpoint 0 A.op ≫ ((cylinderReverse A).hom ≫ SSet.opFunctor.map H) = _
    rw [← Category.assoc, cylinderReverse_hom_endpoint, ← Functor.map_comp]
    change SSet.opFunctor.map (leftCylinderEndpoint 1 A ≫ H) = _
    rw [h1, Functor.map_comp]
  · change leftCylinderEndpoint 1 A.op ≫ ((cylinderReverse A).hom ≫ SSet.opFunctor.map H) = _
    rw [← Category.assoc, cylinderReverse_hom_endpoint, ← Functor.map_comp]
    change SSet.opFunctor.map (leftCylinderEndpoint 0 A ≫ H) = _
    rw [h0]
    exact SSet.opFunctor.map_id _
  · intro v
    let w : A _⦋0⦌ := SSet.opObjEquiv v
    let a : (Δ[0] : SSet.{u}) ⟶ A := SSet.const w
    let e := (stdSimplex.opIso.{u} ⦋0⦌).inv
    have h : e ≫ SSet.opFunctor.map a = SSet.const v := by
      dsimp only [a, w]
      rw [op_const, Equiv.symm_apply_apply, comp_const]
    rw [← h, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc
      ((Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map a), cylinderReverse_hom_natural,
      Category.assoc _ (SSet.opFunctor.map ((Δ[1] : SSet.{u}) ◁ a)),
      ← Functor.map_comp, hv w, Functor.map_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual maximum projection is a categorical equivalence on every simplicial set. -/
theorem coherentRightMappingProjection_categoricalEquivalence (X : SSet.{u}) :
    categoricalEquivalences (coherentRightMappingProjection.app X) := by
  let : rightMappingRealization.{u}.IsLeftAdjoint := coherentRightMappingAdjunction.isLeftAdjoint
  let : PreservesColimitsOfShape ℕ rightMappingRealization.{u} :=
    coherentRightMappingAdjunction.leftAdjoint_preservesColimits.1
  let : rightMappingRealization.{u}.PreservesMonomorphisms :=
    preservesMonomorphisms_rightMappingRealization coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves
  refine categoricalEquivalences_app_of_stdSimplex coherentRightMappingProjection
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) ?_ ?_ X
  · intro E hE
    let : IsIso (coherentRightMappingProjection.app E) :=
      ⟨⟨hE.to _, (hE.isInitialObj rightMappingRealization).hom_ext _ _, hE.hom_ext _ _⟩⟩
    exact MorphismProperty.of_isIso _ _
  · intro n
    let e := LeanFormalizations.Quasicategories.rightMappingCoherentWeightIso
      coherentRealizationObjectsIso coherentRealizationStdSimplexIso coherentRightMapping_preserves
    let i := e.inv.app ⦋n⦌ ≫
      (rightMappingRealizationStdSimplexIso coherentRealization coherentRealizationObjectsIso).inv.app ⦋n⦌
    have h : i ≫ coherentRightMappingProjection.app (Δ[n] : SSet.{u}) =
        subdivisionQuotientProjection.app ⦋n⦌ := by
      let w := rightMappingCoherentWeightProjection coherentRealizationObjectsIso
        coherentRealizationStdSimplexIso coherentRightMapping_preserves
      have hw := simplicialWeightRealizationProjection_simplex w ⦋n⦌
      have hw' : (rightMappingRealizationStdSimplexIso coherentRealization
          coherentRealizationObjectsIso).inv.app ⦋n⦌ ≫
          coherentRightMappingProjection.app (Δ[n] : SSet.{u}) = w.app ⦋n⦌ := by
        rw [coherentRightMappingProjection_eq]
        exact hw
      change (e.inv.app ⦋n⦌ ≫ _) ≫ _ = _
      erw [Category.assoc, hw']
      dsimp only [w, rightMappingCoherentWeightProjection, NatTrans.comp_app]
      change e.inv.app ⦋n⦌ ≫
        e.hom.app ⦋n⦌ ≫ subdivisionQuotientProjection.app ⦋n⦌ = _
      exact Iso.inv_hom_id_app_assoc e _ _
    exact categoricalEquivalences.of_precomp i _ (MorphismProperty.of_isIso SSet.categoricalEquivalences i)
      (by rw [h]; exact categoricalEquivalences_subdivisionQuotientProjection n)

end
end HigherToposTheory

public section

open CategoryTheory Limits SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen


namespace HigherToposTheory.MarkedSSet
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem sharpMapOverPrecomp_comp_aux {S : SSet.{u}} {A B C : MarkedSSetOver S}
    (f : A ⟶ B) (g : B ⟶ C) (Z : MarkedSSetOver S) :
    sharpMapOverPrecomp (f ≫ g) Z = sharpMapOverPrecomp g Z ≫ sharpMapOverPrecomp f Z := by
  apply (cancel_mono (sharpMapOver A Z).ι).mp
  rw [sharpMapOverPrecomp_ι, Category.assoc, sharpMapOverPrecomp_ι,
    ← Category.assoc, sharpMapOverPrecomp_ι, Category.assoc]
  exact congrArg ((sharpMapOver C Z).ι ≫ ·)
    (congrArg Hom.hom (markedMapOverPrecomp_comp f g Z))

set_option backward.isDefEq.respectTransparency false in
private theorem absoluteCartesianEquivalences_attach {A C B D U V : MarkedSSet.{u}}
    {j : A ⟶ C} {a : A ⟶ B} {b : A ⟶ D} {i : B ⟶ U} {i' : D ⟶ V}
    {k : C ⟶ U} {k' : C ⟶ V} {g : B ⟶ D} {f : U ⟶ V}
    (hu : IsPushout a j i k) (hv : IsPushout b j i' k')
    (h₁ : i ≫ f = g ≫ i') (h₂ : k ≫ f = k') (h₃ : a ≫ g = b)
    (hj : cofibrations j) (hg : absoluteCartesianEquivalences g) :
    absoluteCartesianEquivalences f := by
  let F := overPointFunctor.{u}
  let : F.IsEquivalence := (show (Over.equivalenceOfIsTerminal isTerminalSharpPoint).inverse.IsEquivalence
    from inferInstance)
  have hu' := hu.map F
  have hv' := hv.map F
  change IsCartesianEquivalence (F.map f)
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Z p hp
  let E := MarkedSSetOver.mk (natural p hp) p
  let L := fun M : MarkedSSet.{u} ↦ (sharpMapOver (F.obj M) E : SSet.{u})
  have kan (M : MarkedSSet.{u}) : (L M).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural (F.obj M) hp).1
  let : (L B).KanComplex := kan B
  let : (L D).KanComplex := kan D
  let : (L U).KanComplex := kan U
  let : (L V).KanComplex := kan V
  let t {M N : MarkedSSet.{u}} (s : M ⟶ N) : L N ⟶ L M := sharpMapOverPrecomp (F.map s) E
  have comp {M N P : MarkedSSet.{u}} (s : M ⟶ N) (r : N ⟶ P) :
      t (s ≫ r) = t r ≫ t s := by
    dsimp only [t]
    rw [F.map_comp, sharpMapOverPrecomp_comp_aux]
  have hs : IsPullback (t i') (t f) (t g) (t i) := by
    apply IsPullback.of_bot _ _ (isPullback_sharpMapOverPrecomp_of_isPushout hu' E)
    · change IsPullback (t i') (t f ≫ t k) (t g ≫ t a) (t j)
      rw [← comp, h₂, ← comp, h₃]
      exact isPullback_sharpMapOverPrecomp_of_isPushout hv' E
    · rw [← comp, ← comp, h₁]
  let : Fibration (t j) := fibration_sharpMapOverPrecomp_natural (F.map j) hj hp
  let : Fibration (t i) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback
        ((isPullback_sharpMapOverPrecomp_of_isPushout hu' E).flip)
        ((SSet.modelCategoryQuillen.fibration_iff (t j)).1 inferInstance))
  have hg' : HasSimplicialHomotopyInverse (t g) :=
    (isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 hg p hp
  have hpb := hasSimplicialHomotopyInverse_pullback_snd_of_fibration (t g) (t i) hg'
  let : Fibration (pullback.fst (t g) (t i)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback (t g) (t i)).flip
        ((SSet.modelCategoryQuillen.fibration_iff (t i)).1 inferInstance))
  let : (pullback (t g) (t i)).KanComplex :=
    isFibrant_of_fibration (pullback.fst (t g) (t i))
  exact hasSimplicialHomotopyInverse_of_iso_square _ (t f) hs.isoPullback.inv (𝟙 _) (by
    rw [Category.comp_id]
    exact (Iso.inv_hom_id_assoc hs.isoPullback _).symm.trans
      (congrArg (hs.isoPullback.inv ≫ ·) hs.isoPullback_hom_snd)) hpb

set_option backward.isDefEq.respectTransparency false in
/-- A categorical equivalence of underlying simplicial sets is a Cartesian equivalence
when a single family of edges generates both markings and the map matches the family. -/
theorem absoluteCartesianEquivalences_of_edgeFamilies
    {X Y : MarkedSSet.{u}} (p : X ⟶ Y) (hp : SSet.categoricalEquivalences p.hom)
    {J : Type u} (a : J → ((Δ[1] : SSet.{u}) ⟶ X.obj))
    (ha : ∀ j, a j ∈ X.marked)
    (hx : ∀ e ∈ X.marked, (∃ j, a j = e) ∨ ∃ v, SSet.const v = e)
    (hy : ∀ e ∈ Y.marked, (∃ j, a j ≫ p.hom = e) ∨ ∃ v, SSet.const v = e) :
    absoluteCartesianEquivalences p := by
  let K : J → SSet.{u} := fun _ ↦ Δ[1]
  let A := ∐ K
  let E : Set ((Δ[1] : SSet.{u}) ⟶ A) := Set.range (fun i : J ↦ Sigma.ι K i)
  let a' := Sigma.desc a
  let toMarked (M : MarkedSSet.{u}) : flat.obj M.obj ⟶ M :=
    (flatHomEquiv M.obj M).symm (𝟙 _)
  let j := toMarked (ofEdges A E)
  let k : ofEdges A E ⟶ X := ofEdgesLift E X a' (by
    rintro _ ⟨i, rfl⟩
    rw [Sigma.ι_comp_desc]
    exact ha i)
  have hk (i : J) : Sigma.ι K i ≫ k.hom = a i := Sigma.ι_comp_desc a i
  have add (M : MarkedSSet.{u}) (l : ofEdges A E ⟶ M)
      (hl : ∀ e ∈ M.marked, (∃ i, Sigma.ι K i ≫ l.hom = e) ∨ ∃ v, SSet.const v = e) :
      IsPushout (flat.map l.hom) j (toMarked M) l := by
    let : IsIso j.hom := inferInstanceAs (IsIso (𝟙 A))
    let : IsIso (toMarked M).hom := inferInstanceAs (IsIso (𝟙 M.obj))
    refine isPushout_of_isPushout_hom (IsPushout.of_vert_isIso ⟨?_⟩) ?_
    · change l.hom ≫ 𝟙 _ = 𝟙 _ ≫ l.hom
      simp
    · intro e he
      obtain ⟨i, hi⟩ | ⟨v, hv⟩ := hl e he
      · exact Or.inr (Or.inl ⟨Sigma.ι K i, Or.inl ⟨i, rfl⟩, hi⟩)
      · exact Or.inr (Or.inr ⟨v, hv⟩)
  have hX := add X k (by simpa only [hk] using hx)
  have hY := add Y (k ≫ p) (by simpa only [comp_hom, ← Category.assoc, hk] using hy)
  -- The second underlying attaching map is the composite with the comparison.
  exact absoluteCartesianEquivalences_attach hX hY (g := flat.map p.hom) (f := p)
    (by apply hom_ext; change 𝟙 _ ≫ p.hom = p.hom ≫ 𝟙 _; simp)
    rfl (by rw [← flat.map_comp]; rfl) ((cofibrations_iff _).2 (inferInstanceAs (Mono (𝟙 A))))
    (absoluteCartesianEquivalences_flat_map _ hp)

end
end HigherToposTheory.MarkedSSet

open CategoryTheory Limits Opposite SSet EnrichedCategory
open LeanFormalizations.Quasicategories hiding rightMappingRealization rightMappingCoherentWeightIso
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial


public section

namespace HigherToposTheory

noncomputable section

local notation "R" => coherentRealization
local notation "V" => coherentRealizationObjectsIso
local notation "E" => coherentRealizationStdSimplexIso

private abbrev ordTriangleEdge :
    (Δ[1] : SSet.{u}) ⟶ (MixedPathQuotient.pt (0 : Fin 2) ⟶[SSet.{u}] MixedPathQuotient.tip 1) :=
  thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
    (z := triangleOrdinalVertex 2) (by decide) (by decide)

/-- The long triangle edge in the actual weight for the standard edge. -/
def qWeightEdge : (Δ[1] : SSet.{u}) ⟶ (rightMappingCoherentWeight R V).obj ⦋1⦌ :=
  ordTriangleEdge ≫ homMap (RightMappingWeightPushout.coneLeg E 1)
    (CoherentWeight.coneLeg_obj_pt V E (0 : Fin 2)) (CoherentWeight.coneLeg_obj_tip V E 1)

set_option backward.isDefEq.respectTransparency false in
private theorem ordTriangleEdge_projection :
    ordTriangleEdge.{u} ≫ MixedPathQuotient.chain (0 : Fin 2) ≫
      subdivisionLastVertex.app ⦋1⦌ = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp]
  apply stdSimplex.ext
  intro i
  let σ := (MixedPathQuotient.chain (0 : Fin 2)).app (op ⦋1⦌) (SSet.yonedaEquiv ordTriangleEdge.{u})
  change ((subdivisionLastVertex.app ⦋1⦌).app (op ⦋1⦌) σ) i =
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) i
  have hId : (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) i = i := rfl
  rw [hId, subdivisionLastVertex_apply]
  let z : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2)) := σ.obj i
  have hm : subdivisionMaximum 1 z = ULift.up i := by
    apply (Finset.max'_eq_iff z.finset z.nonempty _).mpr
    have hs (k : Fin 2) : ULift.up k ∈ (σ.obj i).finset ↔ k ≤ i := by
      rw [show σ.obj i = MixedPathQuotient.pathPrefix ((SSet.yonedaEquiv
        ordTriangleEdge.{u}).obj i) from rfl, MixedPathQuotient.mem_prefix]
      dsimp only [ordTriangleEdge, thickeningTriangleEdge]
      erw [Equiv.apply_symm_apply]
      fin_cases i <;> fin_cases k <;>
        simp [ComposableArrows.mk₁, thickeningEndpointPath, SimplicialThickening.comp_I]
    exact ⟨(hs i).2 le_rfl, fun k hk ↦ (hs k.down).1 hk⟩
  exact congrArg ULift.down hm

set_option backward.isDefEq.respectTransparency false in
/-- The projection from the actual weight sends the joined long edge to the original edge. -/
theorem qWeightEdge_projection :
    qWeightEdge.{u} ≫ (rightMappingCoherentWeightProjection V E coherentRightMapping_preserves).app
      ⦋1⦌ = 𝟙 _ := by
  rw [qWeightEdge, Category.assoc, rightMappingCoherentWeightProjection_mixed]
  exact ordTriangleEdge_projection

open SubdivisionCollapseQuotient in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_subdivisionProjection_of_le_one (n : ℕ) (hn : n ≤ 1) :
    IsIso (subdivisionQuotientProjection.{u}.app ⦋n⦌) := by
  refine ⟨⟨sectionMap n, ?_, sectionMap_projection n⟩⟩
  apply (cancel_epi (mk n)).mp
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  let y := (lastVertexSection n).app (op ⦋d⦌) ((subdivisionLastVertex.app ⦋n⦌).app (op ⦋d⦌) x)
  change (mk n).app (op ⦋d⦌) y = (mk n).app (op ⦋d⦌) x
  refine mk_eq_iff.mpr ⟨(subdivisionMaximum n (x.obj 0)).down, fun j ↦ ?_⟩
  let a : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.obj 0
  let b : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.obj j
  let m := subdivisionMaximum n a
  let m' := subdivisionMaximum n b
  have hle : m ≤ m' := (subdivisionMaximum n).monotone (x.map (homOfLE (Fin.zero_le j))).le
  change m ∈ (initialSegment n m').finset ∧ m ∈ (x.obj j).finset ∧ ∀ k : Fin (n + 1),
    m.down < k → (ULift.up k ∈ (initialSegment n m').finset ↔ ULift.up k ∈ (x.obj j).finset)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
    (PartialOrder.NonemptyFiniteChains.le_iff _ _).mp (x.map (homOfLE (Fin.zero_le j))).le
      (a.finset.max'_mem a.nonempty), fun k hk ↦ ?_⟩
  have ht : ∀ l : Fin (n + 1), l ≤ k := by
    intro l
    have hm := m.down.isLt
    have hl := l.isLt
    change l.val ≤ k.val
    change m.down.val < k.val at hk
    omega
  constructor
  · intro h
    have hh := (Finset.mem_filter.mp h).2
    have he : ULift.up k = m' := le_antisymm hh (ht m'.down)
    rw [he]
    exact b.finset.max'_mem b.nonempty
  · intro h
    exact (PartialOrder.NonemptyFiniteChains.le_iff _ _).mp (le_initialSegment_maximum b) h

/-- The actual Q maximum projection is an isomorphism on the point and the edge. -/
theorem isIso_coherentRightMappingProjection_of_le_one (n : ℕ) (hn : n ≤ 1) :
    IsIso (coherentRightMappingProjection.{u}.app (Δ[n] : SSet.{u})) := by
  let w := rightMappingCoherentWeightProjection V E coherentRightMapping_preserves
  let i := (rightMappingRealizationStdSimplexIso R V).inv.app ⦋n⦌
  have hi : i ≫ coherentRightMappingProjection.app (Δ[n] : SSet.{u}) = w.app ⦋n⦌ := by
    dsimp only [i]
    rw [coherentRightMappingProjection_eq]
    exact simplicialWeightRealizationProjection_simplex w ⦋n⦌
  have : IsIso (subdivisionQuotientProjection.{u}.app ⦋n⦌) := isIso_subdivisionProjection_of_le_one n hn
  have : IsIso (w.app ⦋n⦌) := by
    dsimp only [w, rightMappingCoherentWeightProjection, NatTrans.comp_app]
    infer_instance
  have : IsIso (i ≫ coherentRightMappingProjection.app (Δ[n] : SSet.{u})) := hi.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left i _

end
end HigherToposTheory

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory EnrichedCategory
open LeanFormalizations.Quasicategories
  (rightMappingCone rightMappingConeSource rightMappingConeTarget rightMappingConeMap
    rightMappingCone_inl_map rightMappingConeSource_map rightMappingConeTarget_map)
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial CategoryTheory.Prod


public section

namespace HigherToposTheory

noncomputable section

/-- The standard point used as the base of marked straightening. -/
abbrev straighteningBasePoint : SSet.{u} := Δ[0]
/-- The terminal structure map of the underlying simplicial set. -/
abbrev straighteningToPoint (X : SSet.{u}) : X ⟶ straighteningBasePoint := stdSimplex.isTerminalObj₀.from X
/-- The identity functor of the realized standard point. -/
abbrev straighteningPointIdentity : coherentRealization.obj straighteningBasePoint ⟶ coherentRealization.obj straighteningBasePoint := 𝟙 _

/-- The unique object of the realized standard point. -/
abbrev straighteningPointObject : coherentRealization.obj straighteningBasePoint := vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv (𝟙 straighteningBasePoint))

private theorem pointObject_unique (x : coherentRealization.obj straighteningBasePoint) : x = straighteningPointObject := by
  apply (coherentRealizationObjectsIso.app straighteningBasePoint).toEquiv.injective
  apply stdSimplex.objEquiv.injective
  exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pointHom_subsingleton (x y : coherentRealization.obj straighteningBasePoint) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((x ⟶[SSet.{u}] y).obj d) := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋0⦌
  let : IsIso (e.hom.map x y) := EndpointChain.homMap_isIso e x y
  refine ⟨fun a b ↦ (ConcreteCategory.bijective_of_isIso ((e.hom.map x y).app d)).1 ?_⟩
  let tx : SimplicialThickening (ULift.{u} (Fin 1)) := e.hom.obj x
  let ty : SimplicialThickening (ULift.{u} (Fin 1)) := e.hom.obj y
  let : Quiver.IsThin (tx ⟶ ty) := inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path tx.as ty.as))
  let a' : ComposableArrows (tx ⟶ ty) d.unop.len := (e.hom.map x y).app d a
  let b' : ComposableArrows (tx ⟶ ty) d.unop.len := (e.hom.map x y).app d b
  change a' = b'
  refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  ·
    apply SimplicialThickening.Path.ext
    ext t
    have ht : t = tx.as := ULift.ext (Subsingleton.elim (α := Fin 1) _ _)
    subst t
    exact iff_of_true (a'.obj j).left (b'.obj j).left

private theorem pointHom_map_unique (x y : coherentRealization.obj straighteningBasePoint) (g h : (Δ[1] : SSet.{u}) ⟶
    (x ⟶[SSet.{u}] y)) : g = h := by
  apply SSet.yonedaEquiv.injective
  exact (pointHom_subsingleton x y _).elim _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pointObject_map {X : SSet.{u}} (g : straighteningBasePoint ⟶ X) :
    (coherentRealization.map g).obj straighteningPointObject = vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv g) := by
  rw [straighteningPointObject, vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]

private abbrev pointConeLeg (X : SSet.{u}) :
    coherentRealization.obj (simplicialJoin X straighteningBasePoint) ⟶ coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity :=
  pushout.inl (coherentRealization.map (simplicialJoinInl X straighteningBasePoint)) (coherentRealization.map (straighteningToPoint X) ≫ straighteningPointIdentity)

set_option backward.isDefEq.respectTransparency false in
private def pointConeIso (X : SSet.{u}) :
    coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ≅ coherentRealization.obj (rightMappingCone X) := by
  let : coherentRealization.{u}.IsLeftAdjoint := coherentRealizationAdjunction.isLeftAdjoint
  exact pushout.congrHom rfl (Category.comp_id _) ≪≫
    PreservesPushout.iso coherentRealization (simplicialJoinInl X straighteningBasePoint) (straighteningToPoint X)

set_option backward.isDefEq.respectTransparency false in
private theorem pointConeIso_leg (X : SSet.{u}) :
    pointConeLeg X ≫ (pointConeIso X).hom =
      coherentRealization.map (pushout.inl (simplicialJoinInl X straighteningBasePoint) (straighteningToPoint X)) := by
  simp [pointConeIso, pointConeLeg]

set_option backward.isDefEq.respectTransparency false in
private theorem pointConeIso_base (X : SSet.{u}) :
    coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity ≫ (pointConeIso X).hom =
      coherentRealization.map (rightMappingConeSource X) := by
  simp [pointConeIso, coherentRelativeConeBase]
  rfl

private theorem pointConeIso_source (X : SSet.{u}) :
    (pointConeIso X).hom.obj ((coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity).obj straighteningPointObject) =
      vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X) := by
  change ((coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity) ≫ (pointConeIso X).hom).obj straighteningPointObject = _
  rw [pointConeIso_base, pointObject_map]

set_option backward.isDefEq.respectTransparency false in
private theorem pointConeIso_target (X : SSet.{u}) :
    (pointConeIso X).hom.obj (coherentRelativeConeApex (straighteningToPoint X) straighteningPointIdentity) = vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X) := by
  change (pointConeLeg X ≫ (pointConeIso X).hom).obj (coherentConeVertex X) = _
  rw [pointConeIso_leg, vertex_map, ← SSet.yonedaEquiv_comp]
  rfl

/-- Evaluation of the actual marked straightening at the unique point of its base. -/
@[expose] def markedPointStraightening (M : MarkedSSet.{u}) : MarkedSSet.{u} :=
  (coherentMarkedStraightening M (straighteningToPoint M.obj) straighteningPointIdentity).value straighteningPointObject

/-- The underlying simplicial set of point-base straightening. -/
abbrev markedPointStraighteningUnderlying (X : SSet.{u}) := (markedPointStraightening (MarkedSSet.flat.obj X)).obj

set_option backward.isDefEq.respectTransparency false in
/-- The underlying value of marked point-base straightening is the Book's collapsed-cone Hom. -/
def markedPointStraighteningUnderlyingIso (X : SSet.{u}) :
    markedPointStraighteningUnderlying X ≅ pointBaseStraightening X := by
  let F := pointConeIso X
  let : IsIso (F.hom.map ((coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity).obj straighteningPointObject)
      (coherentRelativeConeApex (straighteningToPoint X) straighteningPointIdentity)) := EndpointChain.homMap_isIso F ((coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity).obj straighteningPointObject)
    (coherentRelativeConeApex (straighteningToPoint X) straighteningPointIdentity)
  let f := homMap F.hom (pointConeIso_source X) (pointConeIso_target X)
  have : IsIso f := by
    change IsIso (F.hom.map ((coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity).obj straighteningPointObject)
      (coherentRelativeConeApex (straighteningToPoint X) straighteningPointIdentity) ≫ eqToHom _)
    infer_instance
  exact asIso f

/-- The original joined long edge evaluated at the unique object of the point base. -/
def liftJoinedEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ markedPointStraighteningUnderlying X :=
  straighteningJoinedEdge (straighteningToPoint X) straighteningPointIdentity e ≫ eqToHom
    (congrArg (coherentStraighteningPresheaf (straighteningToPoint X) straighteningPointIdentity).value
      (pointObject_unique (straighteningEdgeLabel (straighteningToPoint X) straighteningPointIdentity e)))

set_option backward.isDefEq.respectTransparency false in
/-- Over the point the translated marks are precisely the joined edges of marked input edges. -/
theorem markedPointStraightening_mem_iff (M : MarkedSSet.{u})
    (a : (Δ[1] : SSet.{u}) ⟶ (markedPointStraightening M).obj) :
    a ∈ (markedPointStraightening M).marked ↔ ∃ e ∈ M.marked, liftJoinedEdge e = a := by
  change a ∈ straighteningTranslatedEdges M (straighteningToPoint M.obj) straighteningPointIdentity straighteningPointObject ↔ _
  constructor
  · rintro ⟨e, he, g, rfl⟩
    refine ⟨e, he, ?_⟩
    let F := coherentStraighteningPresheaf (straighteningToPoint M.obj) straighteningPointIdentity
    let g₀ := toUnit (Δ[1] : SSet.{u}) ≫ eId SSet.{u} straighteningPointObject
    have h := pointObject_unique (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e)
    have hcast := F.translateSimplex_cast h g₀
      (straighteningJoinedEdge (straighteningToPoint M.obj) straighteningPointIdentity e)
    have hg : g₀ ≫ eqToHom (congrArg (fun y : coherentRealization.obj straighteningBasePoint ↦
        straighteningPointObject ⟶[SSet.{u}] y) h.symm) = g :=
      pointHom_map_unique _ _ _ _
    erw [hg] at hcast
    exact (SimplicialPresheaf.translateSimplex_identity (F := F) (liftJoinedEdge e)).symm.trans hcast
  · rintro ⟨e, he, rfl⟩
    let F := coherentStraighteningPresheaf (straighteningToPoint M.obj) straighteningPointIdentity
    have h := pointObject_unique (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e)
    let g₀ := toUnit (Δ[1] : SSet.{u}) ≫ eId SSet.{u} straighteningPointObject
    exact ⟨e, he, _, (SimplicialPresheaf.translateSimplex_identity (F := F)
      (liftJoinedEdge e)).symm.trans (F.translateSimplex_cast h g₀
        (straighteningJoinedEdge (straighteningToPoint M.obj) straighteningPointIdentity e))⟩


open LeanFormalizations.Quasicategories
  (rightMappingRealizationStdSimplexIso rightMappingCoherentWeightProjection
    rightMappingRealizationProjection_generator)
open LeanFormalizations.Quasicategories (CoherentWeight.coneLeg_obj_pt CoherentWeight.coneLeg_obj_tip)
open LeanFormalizations.Quasicategories.RightMappingWeightPushout (coneLeg)

local notation "R" => coherentRealization
local notation "V" => coherentRealizationObjectsIso
local notation "E" => coherentRealizationStdSimplexIso
local notation "P₀" => straighteningBasePoint
local notation "φ₀" => straighteningPointIdentity
local notation "b₀" => straighteningPointObject
local notation "p₀" => straighteningToPoint

/-- Identify the underlying marked point-base straightening with the actual Q-realization. -/
def pointQIso (X : SSet.{u}) : markedPointStraighteningUnderlying X ≅ rightMappingRealization.obj X :=
  markedPointStraighteningUnderlyingIso X ≪≫ (pointBaseStraighteningIso X).symm

/-- The Q-realized edge obtained from the long Hom of the joined triangle. -/
def markedPointQEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ rightMappingRealization.obj X :=
  qWeightEdge ≫ (rightMappingRealizationStdSimplexIso R V).inv.app ⦋1⦌ ≫
    rightMappingRealization.map e

set_option backward.isDefEq.respectTransparency false in
private theorem markedPointQEdge_projection {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    markedPointQEdge e ≫ coherentRightMappingProjection.app X = e := by
  rw [markedPointQEdge, Category.assoc, Category.assoc, coherentRightMappingProjection_eq,
    rightMappingRealizationProjection_generator, ← Category.assoc, qWeightEdge_projection,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem joinTriangle_inv_eq :
    (simplicialJoinStdIso.{u} 1 0).inv = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv := by
  let i := simplicialJoinStdIso.{u} 1 0
  let j := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
  let f : (Δ[2] : SSet.{u}) ⟶ Δ[2] := i.inv ≫ j.hom
  obtain ⟨a, ha⟩ := SSet.stdSimplex.{u}.map_surjective f
  let : IsIso (SSet.stdSimplex.map a) := ha.symm ▸ (inferInstance : IsIso f)
  let : IsIso a := isIso_of_reflects_iso a SSet.stdSimplex
  have hid : f = 𝟙 _ := ha.symm.trans
    ((congrArg SSet.stdSimplex.{u}.map (SimplexCategory.eq_id_of_isIso a)).trans (SSet.stdSimplex.map_id _))
  apply (cancel_mono j.hom).mp
  exact hid.trans j.inv_hom_id.symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointJoinedTriangle_coneLeg {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (E).inv.app ⦋2⦌ ≫ straighteningJoinedSimplex (p₀ X) φ₀ e ≫ (pointConeIso X).hom =
      coneLeg E 1 ≫ (R).map (rightMappingConeMap e) := by
  rw [straighteningJoinedSimplex, Category.assoc, pointConeIso_leg, coneLeg]
  simp only [Category.assoc, ← (R).map_comp, rightMappingCone_inl_map, joinTriangle_inv_eq]
  rfl

private theorem pointQIso_hom_comparison (X : SSet.{u}) :
    (pointQIso X).hom ≫ pointBaseStraighteningComparison X =
      (markedPointStraighteningUnderlyingIso X).hom := by
  rw [pointQIso, Iso.trans_hom, Iso.symm_hom, ← pointBaseStraighteningIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

open LeanFormalizations.Quasicategories
  (rightMappingSpaceConeEquiv rightMappingSpaceConeEquiv_pre rightMappingCone)

private theorem coneMap_source {X Y : SSet.{u}} (f : X ⟶ Y) :
    (rightMappingConeMap f).app (op ⦋0⦌) (pointBaseSource X) = pointBaseSource Y := by
  rw [pointBaseSource, ← SSet.yonedaEquiv_comp, rightMappingConeSource_map]

private theorem coneMap_target {X Y : SSet.{u}} (f : X ⟶ Y) :
    (rightMappingConeMap f).app (op ⦋0⦌) (pointBaseTarget X) = pointBaseTarget Y := by
  rw [pointBaseTarget, ← SSet.yonedaEquiv_comp, rightMappingConeTarget_map]

set_option backward.isDefEq.respectTransparency false in
private theorem pointBaseMap_eq {X Y : SSet.{u}} (f : X ⟶ Y) :
    pointBaseStraighteningMap f =
      realizedHomMap R V (rightMappingConeMap f) (coneMap_source f) (coneMap_target f) := by
  let := isIso_pointBaseStraighteningComparison X
  apply (cancel_epi (pointBaseStraighteningComparison X)).mp
  rw [← pointBaseStraighteningComparison_naturality]
  let s := pointBaseSource Y
  let t := pointBaseTarget Y
  let β := rightMappingSpaceConeEquiv Y s t
  let α := rightMappingSpaceConeEquiv X s t
  let b := β.symm ⟨𝟙 _, ⟨by
    apply SSet.yonedaEquiv.injective
    rw [Category.comp_id, SSet.yonedaEquiv_const], by
    apply SSet.yonedaEquiv.injective
    rw [Category.comp_id, SSet.yonedaEquiv_const]⟩⟩
  let a := α.symm ⟨rightMappingConeMap f, ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact coneMap_source f, by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact coneMap_target f⟩⟩
  have h : a = f ≫ b := by
    apply α.injective
    apply Subtype.ext
    change (α (α.symm _)).val = (α (f ≫ b)).val
    rw [Equiv.apply_symm_apply, rightMappingSpaceConeEquiv_pre]
    change rightMappingConeMap f = rightMappingConeMap f ≫ (β (β.symm _)).val
    rw [Equiv.apply_symm_apply, Category.comp_id]
  let c := LeanFormalizations.Quasicategories.rightMappingComparison R V s t
  have hb : rightMappingRealization.map b ≫ c = pointBaseStraighteningComparison Y :=
    (pointBaseComparison_post (𝟙 (rightMappingCone Y)) (x := s) (y := t) rfl rfl).trans
      ((congrArg (pointBaseStraighteningComparison Y ≫ ·) (realizedHomMap_id R V rfl rfl rfl)).trans
        (Category.comp_id _))
  have ha := pointBaseComparison_post (rightMappingConeMap f) (coneMap_source f) (coneMap_target f)
  change rightMappingRealization.map a ≫ _ = _ at ha
  rw [h, rightMappingRealization.map_comp, Category.assoc, hb] at ha
  exact ha

set_option backward.isDefEq.respectTransparency false in
private theorem liftJoinedEdge_markedPointQEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    liftJoinedEdge e ≫ (pointQIso X).hom = markedPointQEdge e := by
  let := isIso_pointBaseStraighteningComparison X
  apply (cancel_mono (pointBaseStraighteningComparison X)).mp
  simp only [Category.assoc, pointQIso_hom_comparison, markedPointQEdge,
    pointBaseStraighteningComparison_generator]
  let F := straighteningJoinedSimplex (p₀ X) φ₀ e
  let G := (pointConeIso X).hom
  let K := coneLeg E 1
  let L := (R).map (rightMappingConeMap e)
  let h₀ := straighteningJoinedEdge_obj_source (p₀ X) φ₀ e
  let h₂ := straighteningJoinedEdge_obj_target (p₀ X) φ₀ e
  let h := pointObject_unique (straighteningEdgeLabel (p₀ X) φ₀ e)
  have hF : F.obj (coherentTriangleVertex 0) =
      (coherentRelativeConeBase (p₀ X) φ₀).obj b₀ :=
    h₀.trans (congrArg (coherentRelativeConeBase (p₀ X) φ₀).obj h)
  have he : liftJoinedEdge e = coherentTriangleHomEdge ≫ homMap F hF h₂ := by
    rw [liftJoinedEdge, straighteningJoinedEdge_eq]
    simp only [homMap, Category.assoc, eqToHom_trans]
    rfl
  rw [he]
  change (coherentTriangleHomEdge ≫ homMap F hF h₂) ≫
      homMap G (pointConeIso_source X) (pointConeIso_target X) =
    (ordTriangleEdge ≫ homMap K (CoherentWeight.coneLeg_obj_pt V E (0 : Fin 2))
      (CoherentWeight.coneLeg_obj_tip V E 1)) ≫ pointBaseStraighteningMap e
  let θ := (E).inv.app ⦋2⦌
  have ht : coherentTriangleHomEdge.{u} = ordTriangleEdge ≫ homMap θ rfl rfl := by
    rw [coherentTriangleHomEdge, homMap, eqToHom_refl, Category.comp_id]
    rfl
  rw [ht]
  simp only [Category.assoc]
  apply congrArg (ordTriangleEdge ≫ ·)
  have hs : (θ ≫ F).obj (MixedPathQuotient.pt (0 : Fin 2)) =
      (coherentRelativeConeBase (p₀ X) φ₀).obj b₀ := hF
  have ht' : (θ ≫ F).obj (MixedPathQuotient.tip 1) = coherentRelativeConeApex (p₀ X) φ₀ := h₂
  have hs' : ((θ ≫ F) ≫ G).obj (MixedPathQuotient.pt (0 : Fin 2)) =
      vertex R V (pointBaseSource X) := (congrArg G.obj hs).trans (pointConeIso_source X)
  have ht'' : ((θ ≫ F) ≫ G).obj (MixedPathQuotient.tip 1) =
      vertex R V (pointBaseTarget X) := (congrArg G.obj ht').trans (pointConeIso_target X)
  let hKs := CoherentWeight.coneLeg_obj_pt V E (0 : Fin 2)
  let hKt := CoherentWeight.coneLeg_obj_tip V E 1
  let hLs := (vertex_map R V (rightMappingConeMap e) (pointBaseSource (Δ[1] : SSet.{u}))).trans
    (congrArg (vertex R V) (coneMap_source e))
  let hLt := (vertex_map R V (rightMappingConeMap e) (pointBaseTarget (Δ[1] : SSet.{u}))).trans
    (congrArg (vertex R V) (coneMap_target e))
  have hKLs : (K ≫ L).obj (MixedPathQuotient.pt (0 : Fin 2)) =
      vertex R V (pointBaseSource X) := (congrArg L.obj hKs).trans hLs
  have hKLt : (K ≫ L).obj (MixedPathQuotient.tip 1) =
      vertex R V (pointBaseTarget X) := (congrArg L.obj hKt).trans hLt
  rw [← Category.assoc (homMap θ rfl rfl), homMap_comp rfl rfl rfl hF h₂ hs ht']
  have hleft := homMap_comp (F := θ ≫ F) (G := G) rfl hs ht'
    (pointConeIso_source X) (pointConeIso_target X) hs' ht''
  have hright := homMap_comp (F := K) (G := L) rfl hKs hKt hLs hLt hKLs hKLt
  have heq : (θ ≫ F) ≫ G = K ≫ L :=
    (Category.assoc _ _ _).trans (pointJoinedTriangle_coneLeg e)
  rw [pointBaseMap_eq]
  exact hleft.trans ((homMap_congr_functor heq hs' ht'' hKLs hKLt).trans hright.symm)

set_option backward.isDefEq.respectTransparency false in
/-- In the actual Q-realization, the marked edges are the long-Hom images of the marked input edges. -/
theorem pointQIso_mem_marked_iff (M : MarkedSSet.{u})
    (a : (Δ[1] : SSet.{u}) ⟶ rightMappingRealization.obj M.obj) :
    a ≫ (pointQIso M.obj).inv ∈ (markedPointStraightening M).marked ↔
      ∃ e ∈ M.marked, markedPointQEdge e = a := by
  rw [markedPointStraightening_mem_iff]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, by rw [← liftJoinedEdge_markedPointQEdge, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, by rw [← liftJoinedEdge_markedPointQEdge, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftJoinedEdge_maximum {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    liftJoinedEdge e ≫ ((pointQIso X).hom ≫ coherentRightMappingProjection.app X) = e := by
  rw [← Category.assoc, liftJoinedEdge_markedPointQEdge, markedPointQEdge_projection]

/-- The original maximum projection on the actual marked point-base straightening. -/
@[expose] def markedPointStraighteningComparison (M : MarkedSSet.{u}) :
    markedPointStraightening M ⟶ M where
  hom := (pointQIso M.obj).hom ≫ coherentRightMappingProjection.app M.obj
  map_mem {a} ha := by
    obtain ⟨e, he, rfl⟩ := (markedPointStraightening_mem_iff M a).1 ha
    exact (liftJoinedEdge_maximum e).symm ▸ he

/-- Forgetting the marking gives the original maximum projection through the point-base isomorphism. -/
theorem markedPointStraighteningComparison_hom (M : MarkedSSet.{u}) :
    (markedPointStraighteningComparison M).hom =
      (pointQIso M.obj).hom ≫ coherentRightMappingProjection.app M.obj := rfl

/-- The natural comparison sends the original joined mark to its indexing edge. -/
theorem liftJoinedEdge_comparison (M : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ M.obj) :
    liftJoinedEdge e ≫ (markedPointStraighteningComparison M).hom = e :=
  liftJoinedEdge_maximum e

set_option backward.isDefEq.respectTransparency false in
private theorem pointConeIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : f ≫ p₀ Y = p₀ X) :
    coherentRelativeConeMap f hf φ₀ ≫ (pointConeIso Y).hom =
      (pointConeIso X).hom ≫ (R).map (rightMappingConeMap f) := by
  apply pushout.hom_ext
  · rw [← Category.assoc, coherentRelativeConeMap_coneLeg, Category.assoc, pointConeIso_leg,
      ← Category.assoc, pointConeIso_leg, ← (R).map_comp, ← (R).map_comp]
    exact congrArg (R).map (rightMappingCone_inl_map f).symm
  · rw [← Category.assoc, coherentRelativeConeMap_base, pointConeIso_base,
      ← Category.assoc, pointConeIso_base, ← (R).map_comp, rightMappingConeSource_map]

private def pointUnderlyingMap {X Y : SSet.{u}} (f : X ⟶ Y) : markedPointStraighteningUnderlying X ⟶ markedPointStraighteningUnderlying Y :=
  SimplicialPresheafDiagram.component ((coherentStraighteningFunctor φ₀).map
    (Over.homMk f (stdSimplex.isTerminalObj₀.hom_ext _ _) : Over.mk (p₀ X) ⟶ Over.mk (p₀ Y))) b₀

set_option backward.isDefEq.respectTransparency false in
private theorem pointUnderlyingIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    pointUnderlyingMap f ≫ (markedPointStraighteningUnderlyingIso Y).hom =
      (markedPointStraighteningUnderlyingIso X).hom ≫ pointBaseStraighteningMap f := by
  let hf : f ≫ p₀ Y = p₀ X := stdSimplex.isTerminalObj₀.hom_ext _ _
  let m := coherentRelativeConeMap f hf φ₀
  let G := (pointConeIso X).hom
  let H := (pointConeIso Y).hom
  let L := (R).map (rightMappingConeMap f)
  have hs : m.obj ((coherentRelativeConeBase (p₀ X) φ₀).obj b₀) =
      (coherentRelativeConeBase (p₀ Y) φ₀).obj b₀ :=
    congrArg (fun k : (R).obj P₀ ⟶ coherentRelativeCone (p₀ Y) φ₀ ↦ k.obj b₀)
      (coherentRelativeConeMap_base f hf φ₀)
  have ht := coherentRelativeConeMap_apex φ₀ f hf
  have hLs := (vertex_map R V (rightMappingConeMap f) (pointBaseSource X)).trans
    (congrArg (vertex R V) (coneMap_source f))
  have hLt := (vertex_map R V (rightMappingConeMap f) (pointBaseTarget X)).trans
    (congrArg (vertex R V) (coneMap_target f))
  have h₁s : (m ≫ H).obj ((coherentRelativeConeBase (p₀ X) φ₀).obj b₀) =
      vertex R V (pointBaseSource Y) := (congrArg H.obj hs).trans (pointConeIso_source Y)
  have h₁t : (m ≫ H).obj (coherentRelativeConeApex (p₀ X) φ₀) =
      vertex R V (pointBaseTarget Y) := (congrArg H.obj ht).trans (pointConeIso_target Y)
  have h₂s : (G ≫ L).obj ((coherentRelativeConeBase (p₀ X) φ₀).obj b₀) =
      vertex R V (pointBaseSource Y) := (congrArg L.obj (pointConeIso_source X)).trans hLs
  have h₂t : (G ≫ L).obj (coherentRelativeConeApex (p₀ X) φ₀) =
      vertex R V (pointBaseTarget Y) := (congrArg L.obj (pointConeIso_target X)).trans hLt
  rw [pointUnderlyingMap, coherentStraighteningFunctor_map_component, pointBaseMap_eq]
  have hleft := homMap_comp (F := m) (G := H) rfl hs ht
    (pointConeIso_source Y) (pointConeIso_target Y) h₁s h₁t
  have hright := homMap_comp (F := G) (G := L) rfl
    (pointConeIso_source X) (pointConeIso_target X) hLs hLt h₂s h₂t
  exact hleft.trans ((homMap_congr_functor (pointConeIso_naturality f hf)
    h₁s h₁t h₂s h₂t).trans hright.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem pointQIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    pointUnderlyingMap f ≫ (pointQIso Y).hom =
      (pointQIso X).hom ≫ rightMappingRealization.map f := by
  let := isIso_pointBaseStraighteningComparison Y
  apply (cancel_mono (pointBaseStraighteningComparison Y)).mp
  simp only [Category.assoc, pointQIso_hom_comparison, pointBaseStraighteningComparison_naturality]
  rw [← Category.assoc (pointQIso X).hom, pointQIso_hom_comparison]
  exact pointUnderlyingIso_naturality f

set_option backward.isDefEq.respectTransparency false in
private theorem pointUnderlyingMap_joinedEdge {X Y : SSet.{u}} (f : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    liftJoinedEdge e ≫ pointUnderlyingMap f = liftJoinedEdge (e ≫ f) := by
  apply (cancel_mono (pointQIso Y).hom).mp
  rw [Category.assoc, pointQIso_naturality, ← Category.assoc, liftJoinedEdge_markedPointQEdge,
    liftJoinedEdge_markedPointQEdge]
  simp only [markedPointQEdge, Category.assoc, rightMappingRealization.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Point-base marked straightening on maps uses the original relative-cone maps. -/
def markedPointStraighteningFunctor : MarkedSSet.{u} ⥤ MarkedSSet.{u} where
  obj := markedPointStraightening
  map f := ⟨pointUnderlyingMap f.hom, by
    intro a ha
    obtain ⟨e, he, rfl⟩ := (markedPointStraightening_mem_iff _ a).1 ha
    refine (markedPointStraightening_mem_iff _ _).2 ⟨e ≫ f.hom, f.map_mem he, ?_⟩
    exact (pointUnderlyingMap_joinedEdge f.hom e).symm⟩
  map_id M := by
    apply MarkedSSet.hom_ext
    change pointUnderlyingMap (𝟙 M.obj) = 𝟙 _
    apply (cancel_mono (pointQIso M.obj).hom).mp
    rw [pointQIso_naturality, rightMappingRealization.map_id, Category.comp_id, Category.id_comp]
  map_comp {M N P} f g := by
    apply MarkedSSet.hom_ext
    change pointUnderlyingMap (f.hom ≫ g.hom) =
      pointUnderlyingMap f.hom ≫ pointUnderlyingMap g.hom
    apply (cancel_mono (pointQIso P.obj).hom).mp
    rw [pointQIso_naturality, Category.assoc, pointQIso_naturality, ← Category.assoc,
      pointQIso_naturality, rightMappingRealization.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The maximum projections give a natural map out of actual marked straightening over the point. -/
def markedPointStraighteningComparisonNat :
    markedPointStraighteningFunctor.{u} ⟶ 𝟭 MarkedSSet.{u} where
  app := markedPointStraighteningComparison
  naturality M N f := by
    apply MarkedSSet.hom_ext
    have hn := pointQIso_naturality f.hom
    have hπ := coherentRightMappingProjection.naturality f.hom
    change rightMappingRealization.map f.hom ≫ coherentRightMappingProjection.app N.obj =
      coherentRightMappingProjection.app M.obj ≫ f.hom at hπ
    change pointUnderlyingMap f.hom ≫
      ((pointQIso N.obj).hom ≫ coherentRightMappingProjection.app N.obj) =
      ((pointQIso M.obj).hom ≫ coherentRightMappingProjection.app M.obj) ≫ f.hom
    rw [← Category.assoc, hn, Category.assoc, hπ, Category.assoc]

/-- HTT Proposition 3.2.1.14. The actual natural map from point-base marked straightening
to any marked simplicial set is a Cartesian equivalence. -/
theorem markedPointStraighteningComparison_cartesianEquivalence (M : MarkedSSet.{u}) :
    MarkedSSet.absoluteCartesianEquivalences (markedPointStraighteningComparison M) := by
  refine MarkedSSet.absoluteCartesianEquivalences_of_edgeFamilies
    (markedPointStraighteningComparison M) ?_
    (fun j : {e : (Δ[1] : SSet.{u}) ⟶ M.obj // e ∈ M.marked} ↦ liftJoinedEdge j.1) ?_ ?_ ?_
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (MorphismProperty.of_isIso SSet.categoricalEquivalences (pointQIso M.obj).hom)
      (coherentRightMappingProjection_categoricalEquivalence M.obj)
  · intro j
    exact (markedPointStraightening_mem_iff M _).2 ⟨j.1, j.2, rfl⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := (markedPointStraightening_mem_iff M a).1 ha
    exact Or.inl ⟨⟨e, he⟩, rfl⟩
  · intro e he
    exact Or.inl ⟨⟨e, he⟩, liftJoinedEdge_comparison M e⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is an isomorphism on a point or an edge with either marking. -/
theorem isIso_markedPointStraighteningComparison_of_le_one
    (M : MarkedSSet.{u}) (n : ℕ) (hn : n ≤ 1) (e : M.obj ≅ Δ[n]) :
    IsIso (markedPointStraighteningComparison M) := by
  let p := markedPointStraighteningComparison M
  have h : coherentRightMappingProjection.app M.obj ≫ e.hom =
      rightMappingRealization.map e.hom ≫ coherentRightMappingProjection.app (Δ[n] : SSet.{u}) :=
    (coherentRightMappingProjection.naturality e.hom).symm
  let : IsIso (coherentRightMappingProjection.app (Δ[n] : SSet.{u})) :=
    isIso_coherentRightMappingProjection_of_le_one n hn
  have : IsIso (coherentRightMappingProjection.app M.obj ≫ e.hom) := h.symm ▸ inferInstance
  let : IsIso (coherentRightMappingProjection.app M.obj) :=
    IsIso.of_isIso_comp_right _ e.hom
  let : IsIso p.hom := inferInstanceAs (IsIso ((pointQIso M.obj).hom ≫
    coherentRightMappingProjection.app M.obj))
  let i : M ⟶ markedPointStraightening M := ⟨inv p.hom, by
    intro a ha
    have eq : a ≫ inv p.hom = liftJoinedEdge a := by
      apply (cancel_mono p.hom).mp
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact (liftJoinedEdge_comparison M a).symm
    rw [eq]
    exact (markedPointStraightening_mem_iff M _).2 ⟨a, ha, rfl⟩⟩
  exact ⟨⟨i, MarkedSSet.hom_ext (IsIso.hom_inv_id p.hom),
    MarkedSSet.hom_ext (IsIso.inv_hom_id p.hom)⟩⟩

end
end HigherToposTheory
