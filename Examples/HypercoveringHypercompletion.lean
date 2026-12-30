module

import HigherToposTheory.Chapter6.HypercoveringHypercompletion
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Examples and negative controls for HTT Lemma 6.5.3.4

Concrete witnesses and negative controls for
`HigherToposTheory.Chapter6.HypercoveringHypercompletion`:

1. **Non-hypercomplete reflection witness (`exists_nonFinal_const_hypercovering_via_hypercompletion`)**:
   in a slice `E = Shv(PseudoSphere)_{/G}` of the genuinely non-hypercomplete `∞`-topos of sheaves
   on the infinite pseudosphere (`hypercompletion Shv ≠ ⊤`), there exists a non-final object `u`
   (`¬ IsFinal E u`) whose image under any hypercompletion reflector `L_E : E ⟶ E^` becomes final
   in `E^` (while `L_E` is not a categorical equivalence). Consequently `SSet.const u ≫ L_E` is a
   hypercovering of `E^`, and the reverse direction (`.2`) of
   `IsInfinityTopos.isHypercovering_hypercompletion_iff` deduces `IsHypercovering (SSet.const u)`
   in `E` despite `¬ IsFinal E u`.
2. **Non-constant Čech hypercovering and non-hypercovering discrimination in `spaces.{0}`
   (`hypercovering_hypercompletion_spaces_witnesses`)**:
   for the `∞`-topos `spaces.{0}` and any hypercompletion reflector `L`, the non-constant Čech
   nerve `V.forget` of `twoToOne : discreteKan Bool ⟶ discreteKan PUnit` (whose degree-`0` object
   is not final) satisfies both directions of `isHypercovering_hypercompletion_iff`, whereas the
   constant simplicial object at the empty space fails `IsHypercovering` both before and after
   composing with `L`.
3. **Negative control dropping `ReflectsIsoOnMonomorphisms`
   (`not_reflects_hypercovering_terminalProjection`)**:
   the projection `F : spaces.{0} ⟶ Δ[0]` is left exact and preserves colimits of all simplicial
   objects (hence preserves hypercoverings forward by `IsHypercovering.postcomp`), yet maps the
   non-hypercovering constant simplicial object at `emptySpace` to a hypercovering of `Δ[0]` (and
   hence fails `ReflectsIsoOnMonomorphisms F` by
   `ReflectsIsoOnMonomorphisms.isHypercovering_postcomp_iff`).
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.HypercoveringHypercompletion

noncomputable section

/-! ### 1. Reflection from the hypercompletion of a non-hypercomplete `∞`-topos -/

private abbrev Shv : SSet.{1} :=
  (sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0} : SSet.{1})

private theorem isInfinityTopos_shv : IsInfinityTopos.{0, 1} Shv :=
  isInfinityTopos_sheavesOfSpace _

private theorem exists_nonIso_infinityConnective_edge_shv :
    ∃ (F G : Shv _⦋0⦌) (e : Edge F G),
      IsNConnective ⊤ e ∧ G ∈ (hypercompletion Shv).obj (op ⦋0⦌) ∧ ¬ IsIso (homMk e) := by
  let : Shv.Quasicategory := fullSubcategory_quasicategory _
  by_contra! h
  refine hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0} (le_antisymm le_top ?_)
  intro d z _ v
  obtain ⟨G, e, he, hG⟩ :=
    isInfinityTopos_shv.exists_isNConnective_top_mem_hypercompletion (Shv.map v.op z)
  have hIso : IsIso (homMk e) := h _ G e he hG
  exact (mem_fullSubcategory_obj_zero _ _).1 (mem_hypercompletion_of_iso (asIso (homMk e)).symm hG)

private theorem isFinal_overcategoryVertex_iff_isIso {X : SSet.{1}} [X.Quasicategory]
    {a x : X _⦋0⦌} (e : Edge a x) :
    IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X))
      (overcategoryVertex e) ↔ IsIso (homMk e) := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X)
  rw [← isTruncatedObject_neg_two_iff_isFinal,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory, isTruncatedMorphism_neg_two_iff_isIso]

private theorem isNConnective_ofEq_aux {X : SSet.{1}} [X.Quasicategory]
    {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b') (e : Edge a b) :
    IsNConnective ⊤ (e.ofEq ha hb) → IsNConnective ⊤ e := by
  subst ha hb
  rw [show e.ofEq rfl rfl = e from Edge.ext rfl]
  exact id

/-- **Witness 1 (genuinely non-hypercomplete reflection via HTT Lemma 6.5.3.4)**:
in a slice `E = Shv(PseudoSphere)_{/G}` of sheaves on the infinite pseudosphere, there exist an
`∞`-topos structure `hE : IsInfinityTopos.{0, 1} E`, a hypercompletion reflector
`L_E : E ⟶ fullSubcategory E (hypercompleteObjects E)` that is *not* a categorical equivalence, and
a *non-final* object `u : E _⦋0⦌` (`¬ IsFinal E u`) whose image `L_E(u)` is final in `E^`, so that
`SSet.const u ≫ L_E` is a hypercovering of `E^` and the reverse direction of
`IsInfinityTopos.isHypercovering_hypercompletion_iff` yields `IsHypercovering (SSet.const u)` in
`E`. -/
theorem exists_nonFinal_const_hypercovering_via_hypercompletion :
    ∃ (E : SSet.{1}) (_ : E.Quasicategory) (_ : IsInfinityTopos.{0, 1} E)
      (L_E : E ⟶ (fullSubcategory E (hypercompleteObjects E) : SSet.{1}))
      (_ : IsQuasicategoryLeftAdjoint L_E (fullSubcategory E (hypercompleteObjects E)).ι)
      (u : E _⦋0⦌),
      ¬ SimplicialMap.IsCategoricalEquivalence L_E ∧
      ¬ IsFinal E u ∧
      IsFinal (fullSubcategory E (hypercompleteObjects E) : SSet.{1}) (L_E.app (op ⦋0⦌) u) ∧
      IsHypercovering ((SSet.const u : SimplicialObjectIn E) ≫ L_E) ∧
      IsHypercovering (SSet.const u : SimplicialObjectIn E) := by
  let : Shv.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨F, G, e, heConn, -, hNotIso⟩ := exists_nonIso_infinityConnective_edge_shv
  let pG : (Δ[0] : SSet.{1}) ⟶ Shv := SSet.const G
  let E : SSet.{1} := simplicialOvercategory pG
  let : E.Quasicategory := quasicategory_simplicialOvercategory pG
  have hE : IsInfinityTopos.{0, 1} E := isInfinityTopos_simplicialOvercategory isInfinityTopos_shv G
  let Ehat : SSet.{1} := (fullSubcategory E (hypercompleteObjects E) : SSet.{1})
  let : Ehat.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L_E, hLE⟩ := hE.isReflectiveSubcategory_hypercompleteObjects
  have hAcc := hE.isAccessibleLeftExactLocalization_hypercompleteObjects hLE
  let u : E _⦋0⦌ := overcategoryVertex e
  let t : E _⦋0⦌ := overcategoryVertex (Edge.id G)
  have ht : IsFinal E t :=
    (isFinal_overcategoryVertex_iff_isIso (Edge.id G)).2
      (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  have huNotFinal : ¬ IsFinal E u := fun huF ↦
    hNotIso ((isFinal_overcategoryVertex_iff_isIso e).1 huF)
  obtain ⟨g, h₁, h₀⟩ := ht.exists_hom u
  let s : Edge u t := Edge.mk g h₁ h₀
  have hsConn : IsNConnective ⊤ s := by
    apply (isNConnective_iff_map_sliceProjection pG
      isInfinityTopos_shv.connectivityAmbient.exists_isInfinityColimit s ⊤).2
    let s' : Edge F G :=
      (s.map (simplicialOvercategoryProjection pG)).ofEq
        (simplicialOvercategoryProjection_overcategoryVertex e)
        (simplicialOvercategoryProjection_overcategoryVertex (Edge.id G))
    have htri := sliceSourceHom_comp_homMk (f := e) (g := Edge.id G) (homMk s)
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id,
      sliceSourceHom_homMk (e' := s') rfl] at htri
    have hs'Conn : IsNConnective ⊤ s' :=
      (isNConnective_iff_of_commSq (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, htri]) ⊤).2 heConn
    exact isNConnective_ofEq_aux _ _ _ hs'Conn
  have hsIsoL : IsIso (homMk (s.map L_E)) :=
    (hAcc.isIso_homMk_map_iff_isNConnective_top hE s).2 hsConn
  have hsNotIso : ¬ IsIso (homMk s) := by
    intro hsIso
    have huFinal : IsFinal E u :=
      (isTruncatedObject_neg_two_iff_isFinal u).1
        ((isTruncatedObject_iff_of_iso (asIso (homMk s)) (-2)).2
          ((isTruncatedObject_neg_two_iff_isFinal t).2 ht))
    exact huNotFinal huFinal
  have hNotCatEq : ¬ SimplicialMap.IsCategoricalEquivalence L_E := by
    intro hEq
    let : (mapHomotopyCategory L_E).IsEquivalence := hEq.isEquivalence_mapHomotopyCategory
    have : IsIso ((mapHomotopyCategory L_E).map (homMk s)) := hsIsoL
    exact hsNotIso (isIso_of_fully_faithful (mapHomotopyCategory L_E) (homMk s))
  have htLFinal : IsFinal Ehat (L_E.app (op ⦋0⦌) t) := hAcc.leftExact.isFinal_image ht
  have huLFinal : IsFinal Ehat (L_E.app (op ⦋0⦌) u) :=
    (isTruncatedObject_neg_two_iff_isFinal (L_E.app (op ⦋0⦌) u)).1
      ((isTruncatedObject_iff_of_iso (asIso (homMk (s.map L_E))) (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal (L_E.app (op ⦋0⦌) t)).2 htLFinal))
  have hHypL : IsHypercovering ((SSet.const u : SimplicialObjectIn E) ≫ L_E) := by
    rw [SSet.const_comp]
    exact (isEffectiveHypercovering_const_of_isFinal huLFinal).isHypercovering
  -- Deduce `IsHypercovering (SSet.const u)` in `E` via the reverse direction of HTT Lemma 6.5.3.4!
  have hHypU : IsHypercovering (SSet.const u : SimplicialObjectIn E) :=
    (hE.isHypercovering_hypercompletion_iff hLE (SSet.const u)).2 hHypL
  exact ⟨E, inferInstance, hE, L_E, hLE, u, hNotCatEq, huNotFinal, huLFinal, hHypL, hHypU⟩

/-! ### 2. Non-constant Čech hypercovering and non-hypercovering discrimination in `spaces.{0}` -/

private abbrev ptSpace : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{1})
private abbrev emptySpace : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{1})
private abbrev boolSpace : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)

private def twoToOne : (discreteKan Bool).obj ⟶ (discreteKan PUnit.{1}).obj :=
  (discreteKanFunctor.map (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))).hom

private def emptyToOne : (discreteKan PEmpty.{1}).obj ⟶ (discreteKan PUnit.{1}).obj :=
  (discreteKanFunctor.map (TypeCat.ofHom (fun x : PEmpty.{1} ↦ (x.elim : PUnit.{1})))).hom

private theorem not_isIso_twoToOne : ¬ IsIso (homMk (spacesEdge twoToOne)) := by
  intro hIso
  have hBij := (isIso_iff_bijective _).1 (spacesπ₀.map_isIso (homMk (spacesEdge twoToOne)))
  have hEq : (spacesπ₀.map (homMk (spacesEdge twoToOne)))
        (SSet.π₀.mk (X := (discreteKan Bool).obj) false) =
      (spacesπ₀.map (homMk (spacesEdge twoToOne)))
        (SSet.π₀.mk (X := (discreteKan Bool).obj) true) := by
    rw [spacesπ₀_map_spacesEdge]
    rfl
  exact Bool.false_ne_true (congrArg (π₀DiscreteKanEquiv Bool) (hBij.1 hEq))

private theorem yonedaEquiv_const_degree {X : SSet.{1}} (x : X _⦋0⦌) (n : ℕ) :
    SSet.yonedaEquiv (SimplicialObjectIn.degree (SSet.const x : SimplicialObjectIn X) n) = x := by
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, X.map_id]
  rfl

private theorem not_isHypercovering_const_empty :
    ¬ IsHypercovering (SSet.const emptySpace : SimplicialObjectIn spaces.{0}) := by
  intro hU
  let e : Edge (SSet.yonedaEquiv
        (SimplicialObjectIn.degree (SSet.const emptySpace : SimplicialObjectIn spaces.{0}) 0))
      ptSpace :=
    (spacesEdge emptyToOne).ofEq (yonedaEquiv_const_degree emptySpace 0).symm rfl
  have hEpi : IsEffectiveEpimorphism e :=
    hU.isEffectiveEpimorphism_to_isFinal (isFinal_ofKan_discreteKan PUnit.{1}) e
  have hEpi0 : IsEffectiveEpimorphism (spacesEdge emptyToOne) := by
    have hAux : ∀ {a : spaces.{0} _⦋0⦌} (ha : emptySpace = a),
        IsEffectiveEpimorphism ((spacesEdge emptyToOne).ofEq ha rfl) →
          IsEffectiveEpimorphism (spacesEdge emptyToOne) := by
      rintro _ rfl h
      exact h
    exact hAux (yonedaEquiv_const_degree emptySpace 0).symm hEpi
  obtain ⟨x, -⟩ := (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ emptyToOne).1 hEpi0
    (SSet.π₀.mk PUnit.unit)
  induction x with
  | mk v => exact v.elim

/-- **Witness 2 (non-constant Čech hypercovering + non-hypercovering discrimination)**:
for any hypercompletion reflector `L` on `spaces.{0}`, the non-constant Čech nerve `V.forget` of
`twoToOne : discreteKan Bool ⟶ discreteKan PUnit` (whose degree-`0` object `boolSpace` is not final)
satisfies `IsHypercovering (V.forget ≫ L)` via `isHypercovering_hypercompletion_iff`, while
`SSet.const emptySpace` satisfies `¬ IsHypercovering (SSet.const emptySpace ≫ L)`. -/
theorem hypercovering_hypercompletion_spaces_witnesses
    {L : spaces.{0} ⟶ (fullSubcategory spaces.{0} (hypercompleteObjects spaces.{0}) : SSet.{1})}
    (hL : IsQuasicategoryLeftAdjoint L
      (fullSubcategory spaces.{0} (hypercompleteObjects spaces.{0})).ι) :
    (∃ V : AugmentedSimplicialObjectIn spaces.{0},
      IsCechNerveOf V (spacesEdge twoToOne) ∧
      ¬ IsFinal spaces.{0} (SSet.yonedaEquiv (V.forget.degree 0)) ∧
      IsHypercovering (V.forget ≫ L) ∧
      IsHypercovering V.forget) ∧
    ¬ IsHypercovering ((SSet.const emptySpace : SimplicialObjectIn spaces.{0}) ≫ L) := by
  have hTopos : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces
  constructor
  · obtain ⟨V, hV⟩ := exists_isCechNerveOf_spaces (spacesEdge twoToOne)
    have hEpi : IsEffectiveEpimorphism (spacesEdge twoToOne) :=
      (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ twoToOne).2 fun c ↦ by
        induction c with
        | mk v => cases v; exact ⟨SSet.π₀.mk false, rfl⟩
    have hHyp : IsHypercovering V.forget :=
      (isEffectiveHypercovering_of_isCechNerveOf_isFinal
        (isFinal_ofKan_discreteKan PUnit.{1}) hEpi hV).isHypercovering
    have hNotFinal0 : ¬ IsFinal spaces.{0} (SSet.yonedaEquiv (V.forget.degree 0)) := by
      rw [hV.degree_zero]
      intro hFinalBool
      obtain ⟨hTermBool⟩ := ((isTruncatedObject_neg_two_iff_isHFinal boolSpace).1
        ((isTruncatedObject_neg_two_iff_isFinal boolSpace).2 hFinalBool)).isTerminal_homotopyCategory
      obtain ⟨hTermPt⟩ := ((isTruncatedObject_neg_two_iff_isHFinal ptSpace).1
        ((isTruncatedObject_neg_two_iff_isFinal ptSpace).2
          (isFinal_ofKan_discreteKan PUnit.{1}))).isTerminal_homotopyCategory
      have : IsIso (homMk (spacesEdge twoToOne)) :=
        ⟨hTermBool.from _, hTermBool.hom_ext _ _, hTermPt.hom_ext _ _⟩
      exact not_isIso_twoToOne this
    have hHypL : IsHypercovering (V.forget ≫ L) :=
      (hTopos.isHypercovering_hypercompletion_iff hL V.forget).1 hHyp
    exact ⟨V, hV, hNotFinal0, hHypL,
      (hTopos.isHypercovering_hypercompletion_iff hL V.forget).2 hHypL⟩
  · intro hEmptyL
    exact not_isHypercovering_const_empty
      ((hTopos.isHypercovering_hypercompletion_iff hL (SSet.const emptySpace)).2 hEmptyL)

/-! ### 3. Negative control: dropping `ReflectsIsoOnMonomorphisms` breaks reflection -/

private theorem isColimitDiagram_of_isTerminal_target {K D : SSet.{1}} (hD : IsTerminal D)
    (c : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ D) : IsColimitDiagram c := by
  have hTriv : trivialKanFibrations (𝟙 D) := fun _ _ _ _ ↦ inferInstance
  exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hD (𝟙 D) c).1
    (isRelativeColimitDiagram_of_trivialKanFibrations hTriv c)

private theorem isLimitDiagram_stdSimplexZero {K : SSet.{1}}
    (q : simplicialLeftCone K ⟶ (Δ[0] : SSet.{1})) : IsLimitDiagram q := by
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  exact isColimitDiagram_of_isTerminal_target
    (stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso.{1} ⦋0⦌).symm) _

/-- **Negative control (necessity of `ReflectsIsoOnMonomorphisms` / cotopologicality)**:
the projection `F : spaces.{0} ⟶ Δ[0]` is left exact and preserves colimits of simplicial objects
(hence preserves all hypercoverings forward via `IsHypercovering.postcomp`), yet maps the
non-hypercovering constant simplicial object at `emptySpace` to a hypercovering of `Δ[0]` (and
consequently fails `ReflectsIsoOnMonomorphisms F` by
`ReflectsIsoOnMonomorphisms.isHypercovering_postcomp_iff`). -/
theorem not_reflects_hypercovering_terminalProjection :
    let F : spaces.{0} ⟶ (Δ[0] : SSet.{1}) := stdSimplex.isTerminalObj₀.from spaces.{0}
    let U : SimplicialObjectIn spaces.{0} := SSet.const emptySpace
    IsLeftExact F ∧
    (∀ q : simplicialJoin (simplexCategoryNerve.{1}).op (Δ[0] : SSet.{1}) ⟶ spaces.{0},
      IsColimitDiagram q → IsColimitDiagram (q ≫ F)) ∧
    (∀ W : SimplicialObjectIn spaces.{0}, IsHypercovering W → IsHypercovering (W ≫ F)) ∧
    IsHypercovering (U ≫ F) ∧
    ¬ IsHypercovering U ∧
    ¬ ReflectsIsoOnMonomorphisms F := by
  intro F U
  have hTopos : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces
  have hLE : IsLeftExact F :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams hTopos.admitsFiniteColimits_op F).2
      fun _ _ q _ ↦ isLimitDiagram_stdSimplexZero (q ≫ F)
  have hColim : ∀ q : simplicialJoin (simplexCategoryNerve.{1}).op (Δ[0] : SSet.{1}) ⟶ spaces.{0},
      IsColimitDiagram q → IsColimitDiagram (q ≫ F) :=
    fun q _ ↦ isColimitDiagram_of_isTerminal_target stdSimplex.isTerminalObj₀ (q ≫ F)
  have hPtFinal : IsFinal (Δ[0] : SSet.{1}) (F.app (op ⦋0⦌) ptSpace) :=
    hLE.isFinal_image (isFinal_ofKan_discreteKan PUnit.{1})
  have hUF : IsHypercovering (U ≫ F) := by
    have hEq : U ≫ F =
        (SSet.const (F.app (op ⦋0⦌) ptSpace) : SimplicialObjectIn (Δ[0] : SSet.{1})) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    exact (isEffectiveHypercovering_const_of_isFinal hPtFinal).isHypercovering
  have hNotReflects : ¬ ReflectsIsoOnMonomorphisms F := by
    intro hRefl
    have hDColim : ∀ p : (simplexCategoryNerve.{1}).op ⟶ (Δ[0] : SSet.{1}),
        ∃ c, IsInfinityColimit p c := by
      intro p
      let cCone : simplicialJoin (simplexCategoryNerve.{1}).op (Δ[0] : SSet.{1}) ⟶ Δ[0] :=
        stdSimplex.isTerminalObj₀.from _
      have hc : simplicialJoinInl _ _ ≫ cCone = p := stdSimplex.isTerminalObj₀.hom_ext _ _
      refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨cCone, hc⟩,
        (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
      rw [Equiv.apply_symm_apply]
      exact isColimitDiagram_of_isTerminal_target stdSimplex.isTerminalObj₀ cCone
    exact not_isHypercovering_const_empty
      ((hRefl.isHypercovering_postcomp_iff hTopos.connectivityAmbient hTopos.admitsCountableLimits
        hDColim hTopos.exists_isCechNerveOf hLE hColim U).1 hUF)
  exact ⟨hLE, hColim, fun _ hW ↦ hW.postcomp hLE hColim, hUF,
    not_isHypercovering_const_empty, hNotReflects⟩

end

end HigherToposTheory.Examples.HypercoveringHypercompletion
