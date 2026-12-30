import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.LocalMorphismClasses
import HigherToposTheory.Chapter6.LocalMorphismClasses.Compatibility
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
# Examples of local and non-local morphism classes

Positive and negative witnesses for HTT Definition 6.1.3.8 on both the colimit-descent interface
(`LocalMorphismClasses.IsLocalMorphismClass`) and the mounted root interface
(`HigherToposTheory.IsLocalMorphismClass`) in `spaces.{0}`:

* Positive: `equivalenceArrows spaces.{0}` is local under both interfaces, descends along effective
  epimorphisms (via HTT Proposition 6.2.3.14), and contains `id_*`; `Set.univ` in `spaces.{0}` is
  local under both interfaces (via HTT Lemma 6.1.3.14 and the `6.1.3.7(3)` equivalence) and strictly
  larger than `equivalenceArrows`; and the intersection of local classes is local.
* Negative: the class `isoOrInitialSourceArrows` of morphisms in `spaces.{0}` that are either
  equivalences or have initial source is nonempty, contains all equivalences/identities, and is
  pullback-stable (`IsPullbackStableArrowClass`), yet is NOT local under either interface (failing
  on the binary coproduct of `id_* : * → *` and `! : ∅ → *`).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory
open HigherToposTheory.LocalMorphismClasses
  (equivalenceArrows isPullbackStableArrowClass_equivalenceArrows
    isLocalMorphismClass_equivalenceArrows isLocalMorphismClass_univ_spaces
    isColimitDiagram_arrow_iff isCartesianTransformation_of_discreteNerve
    coneRadialEdge δ_zero_coneRadialEdge δ_one_coneRadialEdge)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The class of morphisms in `X` that are either equivalences or have initial source. -/
def isoOrInitialSourceArrows (X : SSet.{u}) [X.Quasicategory] : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  { f | f ∈ equivalenceArrows X ∨
      LeanFormalizations.Quasicategories.IsInitial X
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) }

private theorem const_mem_equivalenceArrows {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ equivalenceArrows X := by
  have hId : IsIso (HomotopyCategory.homMk (Edge.id x)) := by
    rw [HomotopyCategory.homMk_id]; infer_instance
  exact isIso_homMk_of_edge_eq (Edge.id x) (Edge.mk' (SSet.yonedaEquiv (SSet.const x)))
    (by
      change X.σ 0 x = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map f.op x)
        (by ext i; fin_cases i <;> rfl)) hId

private theorem point_comp_arrowEndpoint_zero {X : SSet.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    v ≫ arrowEndpoint X 0 =
      stdSimplex.δ (1 : Fin 2) ≫ arrowVertexEquiv X (SSet.yonedaEquiv v) := by
  let w : 𝟙_ SSet.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv v)
  have hv : v = CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ w := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv v = (SSet.unitHomEquiv _) w
    exact (Equiv.apply_symm_apply (SSet.unitHomEquiv _) _).symm
  have hw : w = MonoidalClosed.curry ((ρ_ (Δ[1] : SSet.{u})).hom ≫
      arrowVertexEquiv X (SSet.yonedaEquiv v)) := by
    change w = MonoidalClosed.curry ((ρ_ (Δ[1] : SSet.{u})).hom ≫
      (ρ_ (Δ[1] : SSet.{u})).inv ≫ MonoidalClosed.uncurry w)
    rw [Iso.hom_inv_id_assoc, MonoidalClosed.curry_uncurry]
  rw [hv, Category.assoc, hw, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.obj₀Equiv.injective
  rfl

private theorem onePoint_not_initial :
    ¬ LeanFormalizations.Quasicategories.IsInitial spaces.{0}
        (spaces.ofKan (discreteKan Unit)) := by
  intro h
  have hEmpty := (isInitial_spaces_iff_isEmpty (spaces.ofKan (discreteKan Unit))).1 h
  rw [spaces.vertexEquiv_ofKan] at hEmpty
  exact hEmpty.false ()

private theorem exists_initial_spaces :
    ∃ e : spaces.{0} _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial spaces.{0} e := by
  have hEmptySmall : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦ by
    have : IsEmpty ((⊥_ SSet.{1}).obj d) :=
      ⟨fun x ↦ (Limits.initialIsInitial.to (nerve (Discrete PEmpty.{2}))).app d x
        |>.obj 0 |>.as.elim⟩
    infer_instance
  obtain ⟨q, _, hcol⟩ := @exists_colimitDiagram_spaces.{0} (⊥_ SSet.{1}) hEmptySmall (initial.to _)
  exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{1})) q).1 hcol⟩

private theorem isInitial_of_edge_to_isInitial_spaces {x y : spaces.{0} _⦋0⦌}
    (f : (Δ[1] : SSet.{1}) ⟶ spaces.{0})
    (hSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) = x)
    (hTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = y)
    (hy : LeanFormalizations.Quasicategories.IsInitial spaces.{0} y) :
    LeanFormalizations.Quasicategories.IsInitial spaces.{0} x := by
  have hEmptySmall : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦ by
    have : IsEmpty ((⊥_ SSet.{1}).obj d) :=
      ⟨fun z ↦ (Limits.initialIsInitial.to (nerve (Discrete PEmpty.{2}))).app d z
        |>.obj 0 |>.as.elim⟩
    infer_instance
  have hU0 : HasUniversalColimitsOfShape (⊥_ SSet.{1}) spaces.{0} :=
    @spaces_hasSmallUniversalColimits_original.{0} (⊥_ SSet.{1}) hEmptySmall
  have h0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    rw [← hSrc, SSet.yonedaEquiv_comp]
    congr 1; exact stdSimplex.obj₀Equiv.injective rfl
  have h1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    rw [← hTgt, SSet.yonedaEquiv_comp]
    congr 1; exact stdSimplex.obj₀Equiv.injective rfl
  rw [← h0]
  exact isInitial_of_edge_to_isInitial hU0 f (h1.symm ▸ hy)

private theorem not_equivalence_of_initial_to_onePoint {e : spaces.{0} _⦋0⦌}
    (he : LeanFormalizations.Quasicategories.IsInitial spaces.{0} e)
    (uArrow : (Δ[1] : SSet.{1}) ⟶ spaces.{0})
    (huSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ uArrow) = e)
    (huTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ uArrow) =
      spaces.ofKan (discreteKan Unit)) :
    uArrow ∉ equivalenceArrows spaces.{0} := by
  intro hEq
  obtain ⟨invS⟩ :=
    (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv uArrow))).1 hEq
  let w := invS.inv
  exact onePoint_not_initial (isInitial_of_edge_to_isInitial_spaces (SSet.yonedaEquiv.symm w.edge)
    (by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact w.src_eq.trans (by rw [← huTgt, stdSimplex.yonedaEquiv_δ_comp]))
    (by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact w.tgt_eq.trans (by rw [← huSrc, stdSimplex.yonedaEquiv_δ_comp]))
    he)

/-- `isoOrInitialSourceArrows spaces.{0}` is pullback-stable (`IsPullbackStableArrowClass`). -/
theorem isPullbackStableArrowClass_isoOrInitialSourceArrows_spaces :
    IsPullbackStableArrowClass (isoOrInitialSourceArrows spaces.{0}) := by
  intro F hCart hMem
  rcases hMem with hEq | hInit
  · exact Or.inl (isPullbackStableArrowClass_equivalenceArrows spaces.{0} F hCart hEq)
  · refine Or.inr ?_
    have hSrc0 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (F ≫ arrowEndpoint spaces.{0} 0)) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F))) := by
      rw [← Category.assoc, point_comp_arrowEndpoint_zero]
    have hTgt0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (F ≫ arrowEndpoint spaces.{0} 0)) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F))) := by
      rw [← Category.assoc, point_comp_arrowEndpoint_zero]
    exact isInitial_of_edge_to_isInitial_spaces (F ≫ arrowEndpoint spaces.{0} 0) hSrc0 hTgt0 hInit

/-- `isoOrInitialSourceArrows spaces.{0}` is NOT local (it fails binary coproduct descent on
`id_* : * → *` and `! : ∅ → *`). -/
theorem not_isLocalMorphismClass_isoOrInitialSourceArrows_spaces :
    ¬ LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (isoOrInitialSourceArrows spaces.{0}) := by
  intro hLoc
  obtain ⟨e, heInit⟩ := exists_initial_spaces
  let t : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Unit)
  obtain ⟨u, huSrc, huTgt⟩ := heInit.exists_hom t
  let uArrow : (Δ[1] : SSet.{1}) ⟶ spaces.{0} := SSet.yonedaEquiv.symm u
  have huSrc' : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ uArrow) = e := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huSrc
  have huTgt' : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ uArrow) = t := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huTgt
  -- Build the binary discrete diagram `{false ↦ id_t, true ↦ u}` in `Fun(Δ¹, spaces.{0})`.
  let fam : ULift.{1} Bool → ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌ := fun b ↦
    match b.down with
    | false => (arrowVertexEquiv spaces.{0}).symm (SSet.const t)
    | true => (arrowVertexEquiv spaces.{0}).symm uArrow
  let p : nerve (Discrete (ULift.{1} Bool)) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
    discreteDiagram fam
  have : Small.{0} (ULift.{1} Bool) := small_of_injective (f := ULift.down) ULift.down_injective
  obtain ⟨α, hαBase, hαColim⟩ :
      ∃ α : simplicialRightCone (nerve (Discrete (ULift.{1} Bool))) ⟶
          (ihom (Δ[1] : SSet.{1})).obj spaces.{0},
        simplicialRightConeDiagram.app (nerve (Discrete (ULift.{1} Bool))) ≫ α = p ∧
          IsColimitDiagram α :=
    exists_colimitDiagram_functorSpaces p
  have hColimSpaces : PresheafAmbient.AdmitsSmallColimits.{0} spaces.{0} :=
    fun {_} _ q ↦ exists_colimitDiagram_spaces q
  obtain ⟨h₀, h₁⟩ := (isColimitDiagram_arrow_iff hColimSpaces α).1 hαColim
  have hMem : ∀ k : (nerve (Discrete (ULift.{1} Bool))) _⦋0⦌,
      arrowVertexEquiv spaces.{0} ((simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) k) ∈
        isoOrInitialSourceArrows spaces.{0} := fun k ↦ by
    rw [hαBase]
    obtain ⟨⟨⟨b⟩⟩, rfl⟩ := nerveVertex_surjective k
    have hp : p.app (op ⦋0⦌) (nerveVertex ⟨⟨b⟩⟩) = fam ⟨b⟩ :=
      discreteDiagram_app_zero fam ⟨b⟩
    change arrowVertexEquiv spaces.{0} (p.app (op ⦋0⦌) (nerveVertex ⟨⟨b⟩⟩)) ∈ _
    rw [hp]
    cases b
    · left
      change arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm (SSet.const t)) ∈ _
      rw [Equiv.apply_symm_apply]
      exact const_mem_equivalenceArrows t
    · right
      change LeanFormalizations.Quasicategories.IsInitial spaces.{0}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm uArrow)))
      rw [Equiv.apply_symm_apply, huSrc']
      exact heInit
  obtain ⟨hCart, hApex⟩ := hLoc.2 (nerve (Discrete (ULift.{1} Bool))) α h₀ h₁
    (isCartesianTransformation_of_discreteNerve _) hMem
  rcases hApex with hApexEq | hApexInit
  · -- If the coproduct arrow is an equivalence, pulling back along the `true` inclusion makes
    -- `u : e → t` an equivalence, forcing `t` to be initial.
    let radTrue := coneRadialEdge (nerve (Discrete (ULift.{1} Bool))) (nerveVertex ⟨⟨true⟩⟩) ≫ α
    have hRadCart : IsCartesianEdge (arrowEndpoint spaces.{0} 1) radTrue :=
      (isCartesianTransformation_iff_cartesianEdges α).1 hCart _
    have hRadTgt : arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ radTrue)) =
        arrowVertexEquiv spaces.{0} (α.app (op ⦋0⦌) (simplicialRightConeVertex _)) := by
      congr 1; dsimp only [radTrue]
      rw [← Category.assoc, δ_zero_coneRadialEdge, SSet.yonedaEquiv_comp]; rfl
    have hRadSrc : arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ radTrue)) =
        uArrow := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ radTrue =
          SSet.yonedaEquiv.symm (fam ⟨true⟩) := by
        dsimp only [radTrue]
        rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
        change SSet.yonedaEquiv.symm (nerveVertex ⟨⟨true⟩⟩) ≫
          simplicialRightConeDiagram.app (nerve (Discrete (ULift.{1} Bool))) ≫ α = _
        rw [hαBase]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact discreteDiagram_app_zero fam ⟨true⟩
      rw [h1, Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply (arrowVertexEquiv spaces.{0}) uArrow
    have huEq : uArrow ∈ equivalenceArrows spaces.{0} := by
      rw [← hRadSrc]
      exact isPullbackStableArrowClass_equivalenceArrows spaces.{0} radTrue
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram radTrue).1 hRadCart)
        (hRadTgt.symm ▸ hApexEq)
    exact not_equivalence_of_initial_to_onePoint heInit uArrow huSrc' huTgt' huEq
  · -- If the coproduct arrow has initial source, the `false` source inclusion `t → source(apex)`
    -- forces `t` to be initial by HTT Lemma 6.1.3.6.
    let radFalse := coneRadialEdge (nerve (Discrete (ULift.{1} Bool))) (nerveVertex ⟨⟨false⟩⟩) ≫ α
    have hEdgeSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ radFalse ≫ arrowEndpoint spaces.{0} 0) = t := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ radFalse =
          SSet.yonedaEquiv.symm (fam ⟨false⟩) := by
        dsimp only [radFalse]
        rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
        change SSet.yonedaEquiv.symm (nerveVertex ⟨⟨false⟩⟩) ≫
          simplicialRightConeDiagram.app (nerve (Discrete (ULift.{1} Bool))) ≫ α = _
        rw [hαBase]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact discreteDiagram_app_zero fam ⟨false⟩
      rw [← Category.assoc, h1, point_comp_arrowEndpoint_zero, Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm (SSet.const t))) = t
      rw [Equiv.apply_symm_apply, SSet.comp_const, SSet.yonedaEquiv_const]
    have hEdgeTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ radFalse ≫ arrowEndpoint spaces.{0} 0) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          arrowVertexEquiv spaces.{0} (α.app (op ⦋0⦌) (simplicialRightConeVertex _))) := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ radFalse =
          SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) (simplicialRightConeVertex _)) := by
        dsimp only [radFalse]
        rw [← Category.assoc, δ_zero_coneRadialEdge]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rw [← Category.assoc, h1, point_comp_arrowEndpoint_zero, Equiv.apply_symm_apply]
    exact onePoint_not_initial (isInitial_of_edge_to_isInitial_spaces
      (radFalse ≫ arrowEndpoint spaces.{0} 0) hEdgeSrc hEdgeTgt hApexInit)

/-- Combined positive and negative witnesses for HTT Definition 6.1.3.8 in `spaces.{0}`,
verified on the same concrete classes across both `LocalMorphismClasses.IsLocalMorphismClass` and
the mounted root `HigherToposTheory.IsLocalMorphismClass`:
1. `equivalenceArrows spaces.{0}` is local under both interfaces, descends along effective
   epimorphisms (via HTT Proposition 6.2.3.14), and contains `id_*`.
2. `Set.univ` in `spaces.{0}` is local under both interfaces (from HTT Lemma 6.1.3.14) and strictly
   larger than `equivalenceArrows spaces.{0}` (contains a non-equivalence `∅ → *`).
3. The intersection of two local classes is local.
4. `isoOrInitialSourceArrows spaces.{0}` contains all equivalences and is pullback-stable, yet
   fails to be local under both interfaces. -/
example :
    LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) ∧
    HigherToposTheory.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) ∧
    DescendsAlongEffectiveEpimorphisms (equivalenceArrows spaces.{0}) ∧
    (SSet.const (spaces.ofKan (discreteKan Unit)) : (Δ[1] : SSet.{1}) ⟶ spaces.{0}) ∈
      equivalenceArrows spaces.{0} ∧
    LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) ∧
    HigherToposTheory.IsLocalMorphismClass.{1, 0} (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) ∧
    (∃ f : (Δ[1] : SSet.{1}) ⟶ spaces.{0}, f ∉ equivalenceArrows spaces.{0}) ∧
    LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
      (equivalenceArrows spaces.{0} ∩ (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}))) ∧
    (equivalenceArrows spaces.{0} ⊆ isoOrInitialSourceArrows spaces.{0}) ∧
    IsPullbackStableArrowClass (isoOrInitialSourceArrows spaces.{0}) ∧
    ¬ LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (isoOrInitialSourceArrows spaces.{0}) ∧
    ¬ HigherToposTheory.IsLocalMorphismClass.{1, 0} (isoOrInitialSourceArrows spaces.{0}) := by
  have hTopos : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}
  have hEqLoc : LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) :=
    isLocalMorphismClass_equivalenceArrows spaces.{0}
  have hEqRoot : HigherToposTheory.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) :=
    (hTopos.rootIsLocalMorphismClass_iff_localMorphismClasses _).2 hEqLoc
  have hEqCoprod : LocalMorphismClasses.IsStableUnderSmallCoproducts.{1, 0} (equivalenceArrows spaces.{0}) :=
    (LocalMorphismClasses.isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts
      hTopos.admitsSmallColimits _).1 hEqRoot.2.1
  have hEqDesc : DescendsAlongEffectiveEpimorphisms (equivalenceArrows spaces.{0}) :=
    (hTopos.localMorphismClasses_isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms
      hEqLoc.1 hEqCoprod).1 hEqLoc
  have hUnivLoc : LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
      (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) :=
    isLocalMorphismClass_univ_spaces.{0}
  have hUnivRoot : HigherToposTheory.IsLocalMorphismClass.{1, 0}
      (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) :=
    (hTopos.rootIsLocalMorphismClass_iff_localMorphismClasses _).2 hUnivLoc
  have hNotRoot : ¬ HigherToposTheory.IsLocalMorphismClass.{1, 0}
      (isoOrInitialSourceArrows spaces.{0}) := fun h ↦
    not_isLocalMorphismClass_isoOrInitialSourceArrows_spaces
      ((hTopos.rootIsLocalMorphismClass_iff_localMorphismClasses _).1 h)
  refine ⟨hEqLoc, hEqRoot, hEqDesc, const_mem_equivalenceArrows _,
    hUnivLoc, hUnivRoot, ?_,
    hEqLoc.inter hUnivLoc,
    fun _ h ↦ Or.inl h,
    isPullbackStableArrowClass_isoOrInitialSourceArrows_spaces,
    not_isLocalMorphismClass_isoOrInitialSourceArrows_spaces,
    hNotRoot⟩
  obtain ⟨e, he⟩ := exists_initial_spaces
  obtain ⟨u, huSrc, huTgt⟩ := he.exists_hom (spaces.ofKan (discreteKan Unit))
  exact ⟨SSet.yonedaEquiv.symm u, not_equivalence_of_initial_to_onePoint he (SSet.yonedaEquiv.symm u)
    (by rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huSrc)
    (by rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huTgt)⟩

end

end HigherToposTheory.Examples
