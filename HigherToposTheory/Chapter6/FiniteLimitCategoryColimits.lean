module

public import HigherToposTheory.Chapter6.CatInfinityLexCocone
public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction

/-!
# The cocone constructed in HTT Lemma 6.3.4.4

Start with the original diagram in Cat∞ˡᵉˣ and its supplied ambient
Cat∞ colimit cocone. Complete the ambient apex at the finite limiting
cones carried along its legs, then transport the cocone along the
completion functor. The resulting simplicial cocone extends the original
diagram exactly.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

variable {J : SSet.{u+1}}

abbrev coconeApex (c : simplicialRightCone J ⟶ catInfinity.{u}) : SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c))

abbrev coconeStage (c : simplicialRightCone J ⟶ catInfinity.{u})
    (j : J _⦋0⦌) : SmallQuasicategory.{u} :=
  CatEdge.edgeSource (coconeLeg c (SSet.yonedaEquiv.symm j))

/-- Read the functor of the actual mixed cocone edge in Cat∞. -/
def coconeLegFunctor (c : simplicialRightCone J ⟶ catInfinity.{u}) (j : J _⦋0⦌) :
    (coconeStage c j).val ⟶ (coconeApex c).val :=
  catInfinity.edgeEquiv _ _ ⟨coconeLeg c (SSet.yonedaEquiv.symm j), rfl, by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ (0 : Fin 2) ≫ coconeLeg c (SSet.yonedaEquiv.symm j))) = _
    rw [coconeLeg_target]⟩

theorem coconeLeg_eq_edgeEquiv (c : simplicialRightCone J ⟶ catInfinity.{u}) (j : J _⦋0⦌) :
    coconeLeg c (SSet.yonedaEquiv.symm j) =
      ((catInfinity.edgeEquiv (coconeStage c j) (coconeApex c)).symm (coconeLegFunctor c j)).val := by
  change _ = ((catInfinity.edgeEquiv _ _).symm ((catInfinity.edgeEquiv _ _) _)).val
  rw [Equiv.symm_apply_apply]

/-- A supplied ambient Cat∞ colimit cocone on the original diagram. -/
structure AmbientColimit (p : J ⟶ (catInfinityLex.{u} : SSet.{u+1})) where
  cocone : simplicialRightCone J ⟶ catInfinity.{u}
  diagram : simplicialRightConeDiagram.app J ≫ cocone = p ≫ catInfinityLex.{u}.ι
  isColimit : IsColimitDiagram cocone

private theorem stage_hasFiniteLimits {p : J ⟶ (catInfinityLex.{u} : SSet.{u+1})}
    (c : AmbientColimit p) (j : J _⦋0⦌) :
    AdmitsFiniteColimits (coconeStage c.cocone j).val.op := by
  have h := ((factorsThrough_catInfinityLex_iff _).1 ⟨p, rfl⟩).1
    (SSet.yonedaEquiv.symm j)
  change AdmitsFiniteColimits (catInfinity.vertexEquiv (SSet.yonedaEquiv
    (stdSimplex.δ (1 : Fin 2) ≫ coconeLeg c.cocone (SSet.yonedaEquiv.symm j)))).val.op
  rw [coconeLeg_source, c.diagram]
  exact h

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Starting from the actual ambient colimit, the dual finite completion with
relations gives an actual extension in Cat∞ˡᵉˣ. The accompanying restriction
is categorical equivalence onto the precise stagewise full subcategory. -/
theorem exists_completedCocone (hCompletion : HasFiniteLimitCompletionsWithRelations.{u})
    [Small.{u} (J _⦋0⦌)] {p : J ⟶ (catInfinityLex.{u} : SSet.{u+1})}
    (c : AmbientColimit p) :
    ∃ (D : SmallQuasicategory.{u}) (F : (coconeApex c.cocone).val ⟶ D.val)
      (_ : AdmitsFiniteColimits D.val.op)
      (hLegs : ∀ j, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ F))
      (q : simplicialRightCone J ⟶ (catInfinityLex.{u} : SSet.{u+1})),
      simplicialRightConeDiagram.app J ≫ q = p ∧
      (simplicialRightConePoint.app J ≫ q ≫ catInfinityLex.{u}.ι) =
        SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm D) ∧
      (∃ t : simplicialJoin J (Δ[1] : SSet.{u+1}) ⟶ catInfinity.{u},
        joinIntervalConeInclusion J 0 ≫ t = c.cocone ∧
        joinIntervalConeInclusion J 1 ≫ t = q ≫ catInfinityLex.{u}.ι ∧
        simplicialJoinInr J Δ[1] ≫ t =
          ((catInfinity.edgeEquiv (coconeApex c.cocone) D).symm F).val) ∧
      ∀ (E : SSet.{u}) [E.Quasicategory] (_ : AdmitsFiniteColimits E.op),
        categoricalEquivalences
          (restrictFunctors (E := E) F (P := PreservesFiniteLimitDiagrams)
            (Q := fun G ↦ ∀ j, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ G))
            (fun G hG j ↦ (Category.assoc (coconeLegFunctor c.cocone j) F G) ▸ (hLegs j).comp hG)) := by
  let s : (J _⦋0⦌) ≃ Shrink.{u} (J _⦋0⦌) := equivShrink _
  let A i := (coconeStage c.cocone (s.symm i)).val
  let C := coconeApex c.cocone
  let : C.val.Quasicategory := C.property
  let : ∀ i, (A i).Quasicategory := fun i ↦ (coconeStage c.cocone (s.symm i)).property
  obtain ⟨D₀, hDq, F, hD, hStages, hRestrict⟩ := exists_completion_of_colimitLegs hCompletion
    (fun i ↦ coconeLegFunctor c.cocone (s.symm i)) (fun i ↦ stage_hasFiniteLimits c (s.symm i))
  let D : SmallQuasicategory.{u} := ⟨D₀, hDq⟩
  have hLegs (j : J _⦋0⦌) : PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ F) := by
    exact (congrArg (fun k ↦ PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone k ≫ F))
      (s.symm_apply_apply j)).mp (hStages (s j))
  let e := ((catInfinity.edgeEquiv C D).symm F).val
  have he : stdSimplex.δ (1 : Fin 2) ≫ e = simplicialRightConePoint.app J ≫ c.cocone := by
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.injective
    exact CatEdge.edgeSource_edgeEquiv_symm (A := C) (B := D) F
  obtain ⟨t, ht, htApex⟩ := exists_coconeInterval c.cocone e he
  let d := joinIntervalConeInclusion J 1 ≫ t
  have hd : simplicialRightConeDiagram.app J ≫ d = p ≫ catInfinityLex.{u}.ι := by
    calc
      _ = simplicialJoinInl J Δ[1] ≫ t := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ t) (joinIntervalConeInclusion_base J 1))
      _ = simplicialRightConeDiagram.app J ≫ (joinIntervalConeInclusion J 0 ≫ t) :=
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t) (joinIntervalConeInclusion_base J 0))).symm
      _ = _ := ht ▸ c.diagram
  have hdApex : simplicialRightConePoint.app J ≫ d = stdSimplex.δ (0 : Fin 2) ≫ e := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr J Δ[0] ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 J ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ t = _
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc]
    exact congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) htApex
  have hPoint : coconeApex d = D := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ d)) = D
    rw [hdApex]
    exact CatEdge.edgeTarget_edgeEquiv_symm (A := C) (B := D) F
  obtain ⟨q, hq, hqI⟩ := exists_catInfinityLexCocone p d hd
    (congrArg (fun X : SmallQuasicategory.{u} ↦ AdmitsFiniteColimits X.val.op) hPoint |>.mpr hD) (fun j ↦ by
      let k := SSet.yonedaEquiv j
      have hj : SSet.yonedaEquiv.symm k = j := Equiv.symm_apply_apply _ _
      obtain ⟨σ, hf, hg, hh⟩ := exists_coconeLegTriangle t j
      rw [ht, ← hj, coconeLeg_eq_edgeEquiv] at hf
      rw [htApex] at hg
      obtain ⟨H, hH, hNat⟩ := CatEdge.exists_triangleLongFunctor σ _ _ hf hg
      have hh' : coconeLeg d j = ((catInfinity.edgeEquiv _ _).symm H).val := hh.symm.trans hH
      rw [hh', CatEdge.edgeFunctor_edgeEquiv_iff (fun f ↦ PreservesFiniteLimitDiagrams f)]
      let : D.val.Quasicategory := D.property
      exact (hLegs k).of_areHomotopic hNat.symm)
  refine ⟨D, F, hD, hLegs, q, hq, ?_, ⟨t, ht, hqI.symm, htApex⟩, fun E _ hE ↦ ?_⟩
  · rw [hqI]
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hPoint
  · have hQ : (fun G : C.val ⟶ E ↦
        ∀ i, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone (s.symm i) ≫ G)) =
        (fun G ↦ ∀ j, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ G)) := by
      funext G
      apply propext
      constructor
      · intro h j
        exact (congrArg (fun k ↦ PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone k ≫ G))
          (s.symm_apply_apply j)).mp (h (s j))
      · exact fun h i ↦ h (s.symm i)
    have transport (Q : (C.val ⟶ E) → Prop)
        (hEq : (fun G ↦ ∀ i, PreservesFiniteLimitDiagrams
          (coconeLegFunctor c.cocone (s.symm i) ≫ G)) = Q)
        (hR : ∀ G, PreservesFiniteLimitDiagrams G → Q (F ≫ G)) :
        categoricalEquivalences (restrictFunctors F hR) := by
      subst Q
      exact hRestrict E hE
    exact transport _ hQ _

end
end HigherToposTheory.FiniteLimitColimit
