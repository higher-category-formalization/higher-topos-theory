module

public import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
public import HigherToposTheory.Chapter5.DirectedPosetCover
import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
import HigherToposTheory.Chapter4.DiagramDecompositionCellVertices
import LeanFormalizations.Quasicategories.PosetNerveSubsets
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Coherent stage colimits of a directed poset cover

In the cover step of [HTT Proposition 5.4.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444)
(April 2017, printed p. 426), a diagram on a poset nerve has given colimits on the
nerves of the covering subposets. Proposition 4.2.3.4 extends these cones to one
diagram on the decomposition. The cover supplies both simplex-lift hypotheses
of Proposition 4.2.3.8, so Corollary 4.2.3.10 compares cocones via the two
restrictions of that extension.
-/

@[expose] public section

open CategoryTheory MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.DirectedPosetCover

open DiagramDecomposition
open LeanFormalizations.Quasicategories
  (exists_lift_nerveSubset nerveSubsetInclusion nerveSubsetInclusion_app_obj)

variable {J A : Type u} [PartialOrder J] [PartialOrder A] (U : J →o Set A)

/-- The literal stage nerves and transition maps, as a diagram over the covered nerve. -/
abbrev nerveStages : J ⥤ Over (nerve A) where
  obj j := Over.mk (nerveMap (inclusion U j))
  map f := Over.homMk (nerveMap (transition U f)) rfl
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

private theorem nerveStages_hom_eq_nerveSubsetInclusion (j : J) :
    ((nerveStages U).obj j).hom = nerveSubsetInclusion (U j) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact ComposableArrows.ext (fun i ↦ (nerveSubsetInclusion_app_obj (U j) s i).symm)
    (fun _ _ ↦ Subsingleton.elim _ _)

instance (j : J) : Mono ((nerveStages U).obj j).hom := by
  exact Eq.mpr (congrArg Mono (nerveStages_hom_eq_nerveSubsetInclusion U j))
    (inferInstanceAs (Mono (nerveSubsetInclusion (U j))))

private def stageRanges : J →o (nerve A).Subcomplex where
  toFun j := SSet.Subcomplex.range ((nerveStages U).obj j).hom
  monotone' i j hij := by
    rintro d _ ⟨s, rfl⟩
    exact ⟨((nerveStages U).map (homOfLE hij)).left.app d s, rfl⟩

private theorem iSup_stageRanges [IsDirectedOrder J] (hcover : ∀ a : A, ∃ j, a ∈ U j) :
    (⨆ j, stageRanges U j) = ⊤ := by
  refine top_unique fun ⟨d⟩ s _ ↦ ?_
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  let vertices (i : Fin (d.len + 1)) := s.obj i
  choose j hj using fun i ↦ hcover (vertices i)
  let : Nonempty J := ⟨j 0⟩
  obtain ⟨k, hk⟩ := Finite.exists_le j
  have hv (i : Fin (d.len + 1)) : vertices i ∈ U k := U.monotone (hk i) (hj i)
  let f : SSet.stdSimplex.obj d ⟶ nerve A := SSet.yonedaEquiv.symm s
  obtain ⟨g, hg⟩ := exists_lift_nerveSubset (U k) f fun x ↦ by
    rw [SSet.yonedaEquiv_symm_app]
    exact hv ((SSet.stdSimplex.objEquiv x).toOrderHom 0)
  exact ⟨k, SSet.yonedaEquiv g, by
    have h := congrArg SSet.yonedaEquiv hg
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rwa [nerveStages_hom_eq_nerveSubsetInclusion]⟩

private def liftToContainingStages {n : ℕ} (σ : (nerve A) _⦋n⦌) :
    SimplexLiftCategory (nerveStages U) σ ⥤ ContainingStages (stageRanges U) σ where
  obj x := ⟨x.obj, x.val.val, x.val.property⟩
  map f := homOfLE (leOfHom f.hom)

private theorem isEquivalence_liftToContainingStages {n : ℕ} (σ : (nerve A) _⦋n⦌) :
    (liftToContainingStages U σ).IsEquivalence where
  faithful := ⟨fun _ ↦ Functor.Elements.hom_ext (Subsingleton.elim _ _)⟩
  full := ⟨by
    intro x y f
    have hxy : x.obj ≤ y.obj := leOfHom f
    let g : x.obj ⟶ y.obj := homOfLE hxy
    refine ⟨Functor.Elements.homMk g ?_, Subsingleton.elim _ _⟩
    apply Subtype.ext
    apply (mono_iff_injective (((nerveStages U).obj y.obj).hom.app (op ⦋n⦌))).1 inferInstance
    exact ((simplexLiftFunctor (nerveStages U) σ).map g x.val).property.trans y.val.property.symm⟩
  essSurj := ⟨by
    rintro ⟨j, s, hs⟩
    exact ⟨(simplexLiftFunctor (nerveStages U) σ).elementsMk j ⟨s, hs⟩, ⟨Iso.refl _⟩⟩⟩

/-- The nerve of the category of lifts to the literal stage nerves is weakly contractible. -/
theorem isWeaklyContractible_nerve_simplexLiftCategory_nerveStages
    [IsDirectedOrder J] (hcover : ∀ a : A, ∃ j, a ∈ U j) {n : ℕ} (σ : (nerve A) _⦋n⦌) :
    IsWeaklyContractible (nerve (SimplexLiftCategory (nerveStages U) σ)) := by
  let e := liftToContainingStages U σ
  let : e.IsEquivalence := isEquivalence_liftToContainingStages U σ
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence e)).2
    ((isWeaklyContractible_nerve_simplexLiftCategory_iff_containingStages _ σ).1
      (isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram _
        (iSup_stageRanges U hcover) σ))

/-- The actual inclusion of degenerate lifts is an equivalence, since each stage embeds
in the covered nerve. -/
theorem isEquivalence_degenerateLift_nerveStages {n : ℕ} {σ : (nerve A) _⦋n⦌}
    (hσ : σ ∈ (nerve A).degenerate n) : (degenerateLift (nerveStages U) σ).ι.IsEquivalence where
  essSurj := ⟨fun x ↦ by
    have hx : degenerateLift (nerveStages U) σ x := by
      change x.val.val ∈ ((nerveStages U).obj x.obj).left.degenerate n
      by_contra h
      exact ((SSet.nonDegenerate_iff_of_mono ((nerveStages U).obj x.obj).hom _).2 h)
        (x.val.property.symm ▸ hσ)
    exact ⟨⟨x, hx⟩, ⟨Iso.refl _⟩⟩⟩

noncomputable section

variable {C : SSet.{u}}

/-- Restriction of the extension to the indexing nerve gives the coherent diagram
of stage colimits. -/
abbrev coherentStageDiagram (q : decompositionSSet (nerveStages U) ⟶ C) : nerve J ⟶ C :=
  nerveInclusion (nerveStages U) ≫ q

/-- At each stage the coherent diagram takes the apex of the restricted cone. -/
theorem coherentStageDiagram_vertex (q : decompositionSSet (nerveStages U) ⟶ C) (j : J) :
    (coherentStageDiagram U q).app (op ⦋0⦌) (ComposableArrows.mk₀ j) =
      (coneMap (nerveStages U) j ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex (nerve (U j))) := by
  exact congrArg (fun x ↦ q.app (op ⦋0⦌) x) (coneMap_vertex (nerveStages U) j).symm

/-- The join cell over a transition, with the literal source stage as its base. -/
abbrev stageTransitionCell (q : decompositionSSet (nerveStages U) ⟶ C) {i j : J} (f : i ⟶ j) :
    simplicialJoin (nerve (U i)) Δ[1] ⟶ C :=
  concreteJoinComparison _ _ ≫ cellMap (nerveStages U) (ComposableArrows.mk₁ f) ≫ q

set_option backward.isDefEq.respectTransparency false in
/-- The base of the transition cell is the original diagram on the source stage. -/
theorem stageTransitionCell_inl (q : decompositionSSet (nerveStages U) ⟶ C) {i j : J} (f : i ⟶ j) :
    simplicialJoinInl (nerve (U i)) Δ[1] ≫ stageTransitionCell U q f =
      nerveMap (inclusion U i) ≫ prefixInclusion (nerveStages U) ≫ q := by
  simp only [stageTransitionCell, ← Category.assoc, simplicialJoinInl_concreteJoinComparison]
  exact congrArg (fun g ↦ g ≫ q) (concreteJoinInl_cellMap (nerveStages U) (ComposableArrows.mk₁ f))

set_option backward.isDefEq.respectTransparency false in
/-- The suffix of the transition cell is the image of the indexing arrow under the coherent
diagram. -/
theorem stageTransitionCell_inr (q : decompositionSSet (nerveStages U) ⟶ C) {i j : J} (f : i ⟶ j) :
    simplicialJoinInr (nerve (U i)) Δ[1] ≫ stageTransitionCell U q f =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve J) _⦋1⦌) ≫
        coherentStageDiagram U q := by
  simp only [stageTransitionCell, ← Category.assoc, simplicialJoinInr_concreteJoinComparison]
  exact congrArg (fun g ↦ g ≫ q) (concreteJoinInr_cellMap (nerveStages U) (ComposableArrows.mk₁ f))

set_option backward.isDefEq.respectTransparency false in
/-- The first cone of a transition cell is the chosen cone at its source. -/
theorem stageTransitionCell_source (q : decompositionSSet (nerveStages U) ⟶ C) {i j : J} (f : i ⟶ j) :
    simplicialJoinBifunctor.map (𝟙 (nerve (U i)) ×ₘ
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ stageTransitionCell U q f =
      coneMap (nerveStages U) i ≫ q := by
  have h := cellMap_vertex (nerveStages U) (ComposableArrows.mk₁ f) 0
  have hid : simplicialJoinBifunctor.map (𝟙 (nerve (U i)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      𝟙 (simplicialRightCone (nerve (U i))) := simplicialJoinBifunctor.map_id (nerve (U i), Δ[0])
  rw [chainMap_self] at h
  change _ = simplicialJoinBifunctor.map (𝟙 (nerve (U i)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    coneMap (nerveStages U) i at h
  have h' : simplicialJoinBifunctor.map (𝟙 (nerve (U i)) ×ₘ
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫
        concreteJoinComparison _ _ ≫ cellMap (nerveStages U) (ComposableArrows.mk₁ f) =
      coneMap (nerveStages U) i :=
    h.trans ((congrArg (fun g ↦ g ≫ coneMap (nerveStages U) i) hid).trans (Category.id_comp _))
  exact (Category.assoc _ _ q).symm.trans (congrArg (fun g ↦ g ≫ q) h')

set_option backward.isDefEq.respectTransparency false in
/-- The last cone of a transition cell is the target cone restricted along the original
stage inclusion. -/
theorem stageTransitionCell_target (q : decompositionSSet (nerveStages U) ⟶ C) {i j : J} (f : i ⟶ j) :
    simplicialJoinBifunctor.map (𝟙 (nerve (U i)) ×ₘ
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ stageTransitionCell U q f =
      simplicialRightConeFunctor.map (nerveMap (transition U f)) ≫ (coneMap (nerveStages U) j ≫ q) := by
  have h : simplicialJoinBifunctor.map (𝟙 (nerve (U i)) ×ₘ
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫
        concreteJoinComparison _ _ ≫ cellMap (nerveStages U) (ComposableArrows.mk₁ f) =
      simplicialRightConeFunctor.map (nerveMap (transition U f)) ≫ coneMap (nerveStages U) j :=
    cellMap_vertex (nerveStages U) (ComposableArrows.mk₁ f) 1
  exact (Category.assoc _ _ q).symm.trans
    ((congrArg (fun g ↦ g ≫ q) h).trans (Category.assoc _ _ q))

/-- The cover step of HTT Proposition 5.4.2.9. Given the colimit cones of the literal
restrictions and an original colimit cocone, the common decomposition extends the
original diagram and all stage cones. The two strict restrictions are trivial Kan
fibrations over the same base. The given original colimit cocone lifts exactly
along the prefix restriction, and the nerve restriction of that very lift is a
colimit of the coherent stage diagram at the same apex. -/
theorem exists_coherentStageColimitComparison [IsDirectedOrder J] [C.Quasicategory]
    (hcover : ∀ a : A, ∃ j, a ∈ U j) (p : nerve A ⟶ C)
    (cI : ∀ j, simplicialRightCone (nerve (U j)) ⟶ C)
    (hI : ∀ j, simplicialRightConeDiagram.app (nerve (U j)) ≫ cI j =
      nerveMap (inclusion U j) ≫ p)
    (hcI : ∀ j, IsColimitDiagram (cI j))
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) :
    ∃ (q : decompositionSSet (nerveStages U) ⟶ C)
      (hp : prefixInclusion (nerveStages U) ≫ q = p),
      (∀ j, coneMap (nerveStages U) j ≫ q = cI j) ∧
      let r := prefixUndercategoryRestriction (nerveStages U) p q hp
      let s := nerveUndercategoryRestriction (nerveStages U) q
      trivialKanFibrations r ∧ trivialKanFibrations s ∧
        r ≫ simplicialUndercategoryProjection p =
          s ≫ simplicialUndercategoryProjection (coherentStageDiagram U q) ∧
        ∃ d : (simplicialUndercategory q) _⦋0⦌,
          r.app (op ⦋0⦌) d = c ∧ IsInfinityColimit q d ∧
            IsInfinityColimit (coherentStageDiagram U q) (s.app (op ⦋0⦌) d) := by
  let F := nerveStages U
  obtain ⟨q, hp, hq⟩ := exists_decomposition_extension F p cI hI hcI
  have hqI (j : J) : IsColimitDiagram (coneMap F j ≫ q) := hq j ▸ hcI j
  have hnd (n : ℕ) (σ : (nerve A) _⦋n⦌) (_ : σ ∈ (nerve A).nonDegenerate n) :
      IsWeaklyContractible (nerve (SimplexLiftCategory F σ)) :=
    isWeaklyContractible_nerve_simplexLiftCategory_nerveStages U hcover σ
  have hdeg (n : ℕ) (σ : (nerve A) _⦋n⦌) (hσ : σ ∈ (nerve A).degenerate n) :
      simplicialGeometricWeakEquivalences (nerveMap (degenerateLift F σ).ι) := by
    let : (degenerateLift F σ).ι.IsEquivalence := isEquivalence_degenerateLift_nerveStages U hσ
    exact simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _
  obtain ⟨hr, hs⟩ := trivialKanFibrations_colimitComparison_of_simplexLiftConditions F p q hp hqI
    hnd hdeg
  refine ⟨q, hp, hq, hr, hs, ?_, ?_⟩
  · rw [prefixUndercategoryRestriction_projection, nerveUndercategoryRestriction_projection]
  · let r := prefixUndercategoryRestriction F p q hp
    have hrlp : (monomorphisms SSet.{u}).rlp r := by rwa [SSet.rlp_monomorphisms]
    obtain ⟨t, _, ht, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
    let d := t.app (op ⦋0⦌) c
    have hd : r.app (op ⦋0⦌) d = c := congrArg (fun g ↦ g.app (op ⦋0⦌) c) ht
    obtain ⟨hPrefix, hNerve⟩ := isHInitial_colimitComparison_iff F p q hp hqI
      (isRightAnodyne_nerveInclusion F hnd hdeg) d
    have hdInit := hPrefix.2 (hd.symm ▸ (isInfinityColimit_iff_isHInitial p c).1 hc)
    exact ⟨d, hd, (isInfinityColimit_iff_isHInitial q d).2 hdInit,
      (isInfinityColimit_iff_isHInitial _ _).2 (hNerve.1 hdInit)⟩

end

end HigherToposTheory.DirectedPosetCover
