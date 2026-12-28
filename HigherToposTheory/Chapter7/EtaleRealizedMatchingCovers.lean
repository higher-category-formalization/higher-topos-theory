module

public import HigherToposTheory.Chapter7.EtaleCoproductSheafification
public import HigherToposTheory.Chapter7.ConnectedAffineHypercoverRefinement
public import HigherToposTheory.Chapter1.BisimplicialMatchingLimits
import all HigherToposTheory.Chapter1.BisimplicialMatchingLimits

/-!
# Classical matching covers of realized split étale hypercovers

The comparison that presents each realized level after sheafification is already
bijective on connected test charts. On such a chart an actual matching section
therefore gives an original presheaf boundary. The original strict local lift
then covers the given point of the actual matching scheme. This is the
source-cover direction of the classical restriction comparison.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.EtaleSchemeComponents

open SmallEtaleLimitSite HypercoverFiniteRefinement StrictLocalLifting
open BisimplicialReedy (R FaceIndex boundaryEval boundaryFace)
open LeanFormalizations.Quasicategories

universe u

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false in
/-- On a connected test chart, the actual coproduct section is already in a unique original
representable summand. This is the same map as the sheafification comparison. -/
theorem coproductRestriction_bijective_on_connected (A : FormalCoproduct.{u} (Site X))
    (T : Site X) (hT : ConnectedSpace ((inclusion X).obj T).left) :
    Function.Bijective ((coproductRestriction X A).app (op T)) := by
  let := hT
  let ff := Functor.FullyFaithful.ofFullyFaithful (inclusion X)
  let E := (chartSections A T).trans <|
    (Equiv.sigmaCongrRight (fun _ ↦ ff.homEquiv)).trans
      (etaleSummandHomEquiv (T := (inclusion X).obj T) (realizationCharts X A))
  have h : ⇑((coproductRestriction X A).app (op T)) = ⇑E := by
    funext x
    obtain ⟨⟨i, f⟩, rfl⟩ := (chartSections A T).symm.surjective x
    rw [coproductRestriction_chart]
    change _ = etaleSummandHomEquiv (realizationCharts X A)
      ((Equiv.sigmaCongrRight (fun _ ↦ ff.homEquiv)) ((chartSections A T) ((chartSections A T).symm ⟨i, f⟩)))
    rw [Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply, etaleSummandHomEquiv_apply]
    rfl
  exact h ▸ E.bijective

private abbrev V (a : SplitEtaleIndex X) := (splitSchemeDiagram X).obj a

private abbrev formal (a : SplitEtaleIndex X) :=
  (formalStages (topology X) (⊤_ (Site X))).obj a

/-- The actual coproduct comparison in all original simplicial degrees. -/
def splitLevelsToRealized (a : SplitEtaleIndex X) :
    levels a.obj.left ⟶ (splitSchemeDiagram X).obj a ⋙ restrictedEtaleYoneda X :=
  ((formalStagesYonedaIso (topology X) (⊤_ (Site X))).app a).inv ≫
    { app := fun n ↦ coproductRestriction X ((formal X a).obj n)
      naturality := fun {_ _} f ↦ coproductRestriction_naturality X ((formal X a).map f) }

private abbrev sections (a : SplitEtaleIndex X) (T : Site X) : SSet.{u} :=
  V X a ⋙ restrictedEtaleYoneda X ⋙ (evaluation _ _).obj (op T)

private def sectionsComparison (a : SplitEtaleIndex X) (T : Site X) :
    a.obj.left.obj (op T) ⟶ sections X a T :=
  Functor.whiskerRight (splitLevelsToRealized X a) ((evaluation _ _).obj (op T))

set_option backward.isDefEq.respectTransparency false in
private theorem sectionsComparison_isIso (a : SplitEtaleIndex X) (T : Site X)
    (hT : ConnectedSpace ((inclusion X).obj T).left) :
    IsIso (sectionsComparison X a T) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro n
  let e := ((formalStagesYonedaIso (topology X) (⊤_ (Site X))).app a).app n
  have h := (coproductRestriction_bijective_on_connected X ((formal X a).obj n) T hT).comp
    (ConcreteCategory.bijective_of_isIso (e.inv.app (op T)))
  apply (isIso_iff_bijective _).2
  exact h

private abbrev MatchingCone (a : SplitEtaleIndex X) (n : ℕ) :=
  LimitCone (R.matchingDiagram (V X a) (op ⦋n⦌))

private abbrev matchingArrow {a : SplitEtaleIndex X} {n : ℕ} (M : MatchingCone X a n) :=
  M.isLimit.lift (R.matchingCone (V X a) (op ⦋n⦌))

private def classBoundary {a : SplitEtaleIndex X} {n : ℕ} (M : MatchingCone X a n)
    {T : Site X} (s : (inclusion X).obj T ⟶ M.cone.pt) :
    (∂Δ[n] : SSet.{u}) ⟶ sections X a T :=
  BisimplicialReedy.glueBoundary (s := fun i ↦ s ≫ M.cone.π.app i) (by
    intro i j g
    change (s ≫ M.cone.π.app i) ≫ (V X a).map g.hom.right = s ≫ M.cone.π.app j
    exact (Category.assoc _ _ _).trans (congrArg (s ≫ ·) (M.cone.w g)))

private theorem boundaryEval_classBoundary {a : SplitEtaleIndex X} {n : ℕ} (M : MatchingCone X a n)
    {T : Site X} (s : (inclusion X).obj T ⟶ M.cone.pt) (i : FaceIndex n) :
    boundaryEval (classBoundary X M s) i = s ≫ M.cone.π.app i :=
  BisimplicialReedy.glueBoundary_eval _ i

private theorem coveringSieve_hits_point {T : Site X} {S : Sieve T}
    (hS : S ∈ topology X T) (t : ((inclusion X).obj T).left) :
    ∃ (W : Site X) (g : W ⟶ T), S g ∧ t ∈ Set.range ((inclusion X).map g).left := by
  obtain ⟨I, U, g, rfl⟩ := S.exists_eq_ofArrows
  have hs := (mem_topology_iff X _).1 hS
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff] at hs
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs.symm ▸ Set.mem_univ t)
  exact ⟨U i, g i, Sieve.ofArrows_mk _ _ i, hi⟩

set_option backward.isDefEq.respectTransparency false in
private theorem original_boundary_lifts (a : SplitEtaleIndex X) (T : Site X) (n : ℕ)
    (β : (∂Δ[n] : SSet.{u}) ⟶ a.obj.left.obj (op T)) :
    ∃ S ∈ topology X T, ∀ ⦃W : Site X⦄ (g : W ⟶ T), S g →
      ∃ l : Δ[n] ⟶ a.obj.left.obj (op W), (SSet.boundary n).ι ≫ l = β ≫ a.obj.left.map g.op := by
  let b : (Δ[n] : SSet.{u}) ⟶ (representableSSet (⊤_ (Site X))).obj (op T) :=
    SSet.yonedaEquiv.symm (terminal.from T)
  have hb : β ≫ a.obj.hom.app (op T) = (SSet.boundary n).ι ≫ b := by
    ext m x
    exact terminalIsTerminal.hom_ext _ _
  obtain ⟨S, hS, hs⟩ := (locallyLift_iff_exists _ _ _).1
    (a.property.1.1 n) T β b hb
  refine ⟨S, hS, fun W g hg ↦ ?_⟩
  obtain ⟨l, hl, _⟩ := hs g hg
  exact ⟨l, hl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each actual matching map of a realized original split étale hypercover is surjective.
The matching cone may be any chosen limit of the original proper-face diagram. -/
theorem realizedSplitMatching_surjective [IsLocallyNoetherian X] (a : SplitEtaleIndex X)
    (n : ℕ) (M : LimitCone (R.matchingDiagram ((splitSchemeDiagram X).obj a) (op ⦋n⦌))) :
    Function.Surjective (M.isLimit.lift (R.matchingCone ((splitSchemeDiagram X).obj a) (op ⦋n⦌))).left := by
  intro z
  obtain ⟨A, t, hT, x, hx⟩ := exists_connectedAffine_site_chart M.cone.pt z
  let T := (affineInclusion X).obj A
  let : IsIso (sectionsComparison X a T) := sectionsComparison_isIso X a T hT.2
  let β := classBoundary X M (T := T) t ≫ inv (sectionsComparison X a T)
  have hβ : β ≫ sectionsComparison X a T = classBoundary X M (T := T) t := by
    simp [β]
  obtain ⟨S, hS, hl⟩ := original_boundary_lifts X a T n β
  obtain ⟨W, g, hg, y, hy⟩ := coveringSieve_hits_point X hS x
  obtain ⟨l, hℓ⟩ := hl g hg
  let k := SSet.yonedaEquiv (l ≫ sectionsComparison X a W)
  have hk : k ≫ matchingArrow X M = (inclusion X).map g ≫ t := by
    apply M.isLimit.hom_ext
    intro i
    have hπ : matchingArrow X M ≫ M.cone.π.app i = (V X a).map i.obj.hom :=
      M.isLimit.fac (R.matchingCone (V X a) (op ⦋n⦌)) i
    rw [Category.assoc, hπ, Category.assoc]
    have hlface := congrArg (fun f ↦ boundaryEval f i)
      (congrArg (· ≫ sectionsComparison X a W) hℓ)
    have htf := congrArg (fun f ↦ boundaryEval f i) hβ
    have hnat := ConcreteCategory.congr_hom
      (((splitLevelsToRealized X a).app i.obj.right).naturality g.op) (boundaryEval β i)
    change k ≫ (V X a).map i.obj.hom = (inclusion X).map g ≫ t ≫ M.cone.π.app i
    rw [← boundaryEval_classBoundary X M t]
    change (sections X a W).map i.obj.hom k = _
    have he : (sections X a W).map i.obj.hom k =
        boundaryEval (((SSet.boundary n).ι ≫ l) ≫ sectionsComparison X a W) i := by
      rw [Category.assoc, show l ≫ sectionsComparison X a W = SSet.yonedaEquiv.symm k from
        (Equiv.symm_apply_apply _ _).symm]
      change _ = (SSet.yonedaEquiv.symm k).app i.obj.right (boundaryFace i).val
      rw [SSet.yonedaEquiv_symm_app]
      rfl
    rw [he, hlface, ← htf]
    change ((sectionsComparison X a W).app i.obj.right)
        ((a.obj.left.map g.op).app i.obj.right (boundaryEval β i)) =
      (inclusion X).map g ≫ (sectionsComparison X a T).app i.obj.right (boundaryEval β i)
    exact hnat
  refine ⟨k.left y, ?_⟩
  have h' := congrArg (fun f : (inclusion X).obj W ⟶ M.cone.pt ↦ f.left y) hk
  change (matchingArrow X M).left (k.left y) = z
  exact h'.trans (by change t.left (((inclusion X).map g).left y) = z; rw [hy, hx])

/-- The original matching map of a realized split hypercover is a covering singleton
in the actual small étale topology. -/
theorem realizedSplitMatching_cover [IsLocallyNoetherian X] (a : SplitEtaleIndex X)
    (n : ℕ) (M : LimitCone (R.matchingDiagram ((splitSchemeDiagram X).obj a) (op ⦋n⦌))) :
    Sieve.generate (Presieve.singleton (M.isLimit.lift
      (R.matchingCone ((splitSchemeDiagram X).obj a) (op ⦋n⦌)))) ∈
        X.smallEtaleTopology M.cone.pt := by
  let p : ((splitSchemeDiagram X).obj a).obj (op ⦋n⦌) ⟶ M.cone.pt :=
    M.isLimit.lift (R.matchingCone ((splitSchemeDiagram X).obj a) (op ⦋n⦌))
  have he : Sieve.ofArrows (fun _ : PUnit.{1} ↦ ((splitSchemeDiagram X).obj a).obj (op ⦋n⦌))
      (fun _ ↦ p) = Sieve.generate (Presieve.singleton p) := by
    exact congrArg Sieve.generate (Presieve.ofArrows_pUnit.{0} p)
  change Sieve.generate (Presieve.singleton p) ∈ X.smallEtaleTopology M.cone.pt
  rw [← he]
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun _ : PUnit.{1} ↦ p)).2
  rw [Set.iUnion_const, Set.range_eq_univ]
  exact realizedSplitMatching_surjective X a n M

private def etaleIdentityTerminal : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  (((terminalIsTerminal (C := Site X)).isTerminalObj (inclusion X) _).ofIso (terminalIso X))

/-- The canonical augmentation of the realized degree-zero scheme to the identity
étale scheme. -/
def realizedSplitAugmentationZero (a : SplitEtaleIndex X) :
    ((splitSchemeDiagram X).obj a).obj (op ⦋0⦌) ⟶ Scheme.Etale.mk (𝟙 X) :=
  (etaleIdentityTerminal X).from _

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero the same matching comparison gives the actual covering augmentation. -/
theorem realizedSplitAugmentationZero_surjective [IsLocallyNoetherian X] (a : SplitEtaleIndex X) :
    Function.Surjective (realizedSplitAugmentationZero X a).left := by
  let : IsEmpty (FaceIndex 0) := ⟨fun i ↦ by
    have hi := (boundaryFace.{u} i).property
    simp only [SSet.boundary_zero, Subfunctor.bot_obj, Set.mem_empty_iff_false] at hi⟩
  let c : Cone (R.matchingDiagram (V X a) (op ⦋0⦌)) :=
    { pt := Scheme.Etale.mk (𝟙 X)
      π :=
        { app := fun i ↦ isEmptyElim i
          naturality := fun {i} {_} _ ↦ False.elim (isEmptyElim i) } }
  let h := etaleIdentityTerminal X
  let hc := (isLimitEquivIsTerminalOfIsEmpty _ c).symm h
  have he : hc.lift (R.matchingCone (V X a) (op ⦋0⦌)) = realizedSplitAugmentationZero X a :=
    h.hom_ext _ _
  have hs := realizedSplitMatching_surjective X a 0 ⟨c, hc⟩
  change Function.Surjective (hc.lift (R.matchingCone (V X a) (op ⦋0⦌))).left at hs
  rwa [he] at hs

end HigherToposTheory.EtaleSchemeComponents
