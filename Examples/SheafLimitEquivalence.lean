module

import HigherToposTheory.Chapter7.SheafLimitEquivalence
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.Topology.DiscreteQuotient

/-!
# Examples and Negative Controls for HTT Remarks 7.3.3.2 and 7.3.3.3

Concrete witnesses and negative controls exercising
`HigherToposTheory/Chapter7/SheafLimitEquivalence.lean`:

1. **Positive witness for HTT Remark 7.3.3.2 on discrete `Bool` with values in `nerve (Fin 2)`**:
   - The constant presheaf at the terminal object `1 : Fin 2` is a sheaf (`IsSheaf`), satisfies the
     literal Definition 7.3.3.1 colimit-in-`Cᵒᵖ` condition (`isSheaf_iff_isColimitDiagram_op`), and
     satisfies the chosen-limit comparison criterion (`isSheaf_iff_comparisonMap_isEquivalence` and
     `isSheaf_iff_exists_limit_and_comparison`).
2. **Negative control for HTT Remark 7.3.3.2 on discrete `Bool` with values in `nerve (Fin 2)`**:
   - The contravariant presheaf `nonSheafPresheaf` sending `⊥, {true}, {false} ↦ 1` and `⊤ ↦ 0`
     admits an explicit limit cone `q` (constant at `1 : Fin 2`) over the nontrivial covering sieve
     `boolProperOpens = {⊥, {true}, {false}}` of `⊤`, and the unique-up-to-homotopy canonical
     comparison morphism `F(⊤) = 0 ⟶ 1 = lim_{V ∈ S} F(V)` is **not** an equivalence in
     `nerve (Fin 2)`. By `isLimitDiagram_posetCone_iff_isEquivalence_comparison`, `nonSheafPresheaf`
     is not a sheaf.
3. **Positive and negative witnesses for HTT Remark 7.3.3.3 (`Shv(X) = Shv(X; S)`) on discrete `Bool`**:
   - Instantiates `openGrothendieckTopology Bool`, `presheavesOpensIso Homeomorph.ulift`,
     `mem_sheavesOnSite_iff_isSheaf`, `sheavesOnSite_eq_preimage_sheavesOfSpace`,
     `sheavesOnSiteIsoSheavesOfSpaceULift Bool`, and
     `categoricalEquivalences_sheavesOnSiteToSheavesOfSpace Homeomorph.ulift`.
   - **Positive sheaf witness**: the non-constant initial sheaf
     `SiteSheaves.emptyCoverSheaf (openGrothendieckTopology Bool)` (contractible on `∅`, empty on
     nonempty opens) lies in `SiteSheaves.sheavesOnSite (openGrothendieckTopology Bool)`, and its
     transport along `presheavesOpensIso Homeomorph.ulift` satisfies `IsSheaf` (via
     `mem_sheavesOnSite_iff_isSheaf`).
   - **Negative non-sheaf witness**: the proper-open subterminal presheaf
     `presheaves.ofSieve (infinitySieveOfLowerSet boolProperOpens ...)` (contractible on proper opens
     `⊥, {true}, {false}`, empty on `⊤`) fails `SiteSheaves.sheavesOnSite (openGrothendieckTopology Bool)`
     and its transport along `presheavesOpensIso Homeomorph.ulift` fails `IsSheaf`.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial Classical

namespace HigherToposTheory.Examples.SheafLimitEquivalence

noncomputable section

/-! ### Common topological setup on discrete `Bool` -/

/-- The proper open subsets of discrete `Bool`: `⊥`, `{true}`, and `{false}`. -/
private def boolProperOpens : Set (Opens Bool) :=
  Set.ofPred fun V ↦ V ≠ ⊤

private theorem boolProperOpens_isLowerSet : IsLowerSet boolProperOpens := by
  intro U V hVU hU hVtop
  exact hU (top_unique (hVtop ▸ hVU))

private theorem boolProperOpens_isCovering : IsCoveringSieve (⊤ : Opens Bool) boolProperOpens := by
  refine ⟨boolProperOpens_isLowerSet, fun _ _ ↦ le_top, fun b _ ↦ ?_⟩
  let s : Opens Bool := ⟨{b}, isOpen_discrete _⟩
  have hsNe : s ≠ ⊤ := by
    intro h
    have : (!b) ∈ (s : Set Bool) := by rw [h]; trivial
    exact Bool.not_ne_self b this
  exact Set.mem_iUnion₂.2 ⟨s, hsNe, rfl⟩

/-- Every constant cone at `1 : Fin 2` in `nerve (Fin 2)` is a limit diagram (since `1` is the
greatest element of `Fin 2`, hence the GLB of any subset of `{1}`). -/
private theorem isLimitDiagram_constOne (K : SSet.{0}) :
    IsLimitDiagram (SSet.const (nerveVertex (1 : Fin 2)) :
      simplicialLeftCone K ⟶ nerve (Fin 2)) :=
  (isLimitDiagram_nerve_iff (SSet.const (nerveVertex (1 : Fin 2)))).2
    ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun x _ ↦ Fin.le_last x⟩

/-! ### 1. Positive Witness for HTT Remark 7.3.3.2 on `Bool` into `nerve (Fin 2)` -/

/-- Constant presheaf on `Bool` taking value `1 : Fin 2` in `nerve (Fin 2)`. -/
private def constOnePresheaf : nerve (Opens Bool)ᵒᵖ ⟶ nerve (Fin 2) :=
  SSet.const (nerveVertex (1 : Fin 2))

/-- `constOnePresheaf` is a sheaf (`IsSheaf`), hence satisfies both the literal Definition 7.3.3.1
colimit-in-`Cᵒᵖ` condition (`isSheaf_iff_isColimitDiagram_op`) and the Remark 7.3.3.2 chosen-limit
comparison criteria (`isSheaf_iff_comparisonMap_isEquivalence` and
`isSheaf_iff_exists_limit_and_comparison`). -/
private theorem isSheaf_constOnePresheaf : IsSheaf constOnePresheaf := by
  intro U S _
  have hEq : posetCone (· ∈ S) U ≫ constOnePresheaf =
      SSet.const (nerveVertex (1 : Fin 2)) := SSet.comp_const _ _
  rw [hEq]
  exact isLimitDiagram_constOne _

example :
    (∀ (U : Opens Bool) (S : Set (Opens Bool)), IsCoveringSieve U S →
      IsColimitDiagram (posetRightCone (· ∈ S) U ≫ presheafOp constOnePresheaf)) ∧
    (∀ (U : Opens Bool) (S : Set (Opens Bool)), IsCoveringSieve U S →
      ∃ (q : simplicialLeftCone (nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶ nerve (Fin 2))
        (hq : simplicialLeftConeDiagram.app _ ≫ q = sievePresheafDiagram constOnePresheaf U S),
        IsLimitDiagram q ∧
        ∀ (e : (simplicialOvercategory (sievePresheafDiagram constOnePresheaf U S)).Edge
            (coneVertex (posetCone (· ∈ S) U ≫ constOnePresheaf)
              (simplicialLeftConeDiagram_posetCone_comp constOnePresheaf U S))
            (coneVertex q hq)),
          IsIso (HomotopyCategory.homMk
            ((coneComparisonApexEdge e).ofEq
              (limitConeApex_posetCone_comp constOnePresheaf U S) rfl))) :=
  ⟨(isSheaf_iff_isColimitDiagram_op constOnePresheaf).1 isSheaf_constOnePresheaf,
   (isSheaf_iff_exists_limit_and_comparison constOnePresheaf).1 isSheaf_constOnePresheaf⟩

/-! ### 2. Negative Control for HTT Remark 7.3.3.2 on `Bool` into `nerve (Fin 2)` -/

/-- Contravariant functor `(Opens Bool)ᵒᵖ ⥤ Fin 2` sending `⊤ ↦ 0` and every proper open
(`⊥`, `{true}`, `{false}`) to `1`. -/
private def nonSheafFunctor : (Opens Bool)ᵒᵖ ⥤ Fin 2 where
  obj U := if U.unop = ⊤ then (0 : Fin 2) else (1 : Fin 2)
  map {U V} f := homOfLE (by
    have hle : V.unop ≤ U.unop := leOfHom f.unop
    by_cases hU : U.unop = ⊤
    · simp [hU]
    · have hV : V.unop ≠ ⊤ := fun hVt ↦ hU (top_unique (hVt ▸ hle))
      simp [hU, hV])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Nerve of `nonSheafFunctor`. -/
private def nonSheafPresheaf : nerve (Opens Bool)ᵒᵖ ⟶ nerve (Fin 2) :=
  nerveMap nonSheafFunctor

private theorem sievePresheafDiagram_nonSheaf_proper :
    sievePresheafDiagram nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens =
      SSet.const (nerveVertex (1 : Fin 2)) := by
  apply NatTrans.ext
  funext d
  cases d with | op d =>
  cases d with | mk n =>
  apply ConcreteCategory.hom_ext
  intro x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hNe : (x.obj i).unop.1 ≠ ⊤ := (x.obj i).unop.2.2
  have hL : ((sievePresheafDiagram nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens).app
      (op ⦋n⦌) x).obj i = (if (x.obj i).unop.1 = ⊤ then (0 : Fin 2) else 1) := rfl
  have hR : ((SSet.const (nerveVertex (1 : Fin 2))).app (op ⦋n⦌) x).obj i = (1 : Fin 2) := by
    rw [SSet.const_app]; rfl
  rw [hL, hR, ite_eq_right]
  exact fun h ↦ absurd h hNe

/-- Explicit negative control for **HTT Remark 7.3.3.2**: over the nontrivial covering sieve
`boolProperOpens` of `⊤`, the restricted diagram `sievePresheafDiagram nonSheafPresheaf ⊤ boolProperOpens`
has the constant limit cone `q = const 1`, and ANY canonical comparison morphism `e` from
`posetCone ... ≫ nonSheafPresheaf` to `q` has projected apex edge `0 ⟶ 1` which is NOT an
equivalence in `nerve (Fin 2)`. Hence `nonSheafPresheaf` is NOT a sheaf. -/
example :
    (∃ (q : simplicialLeftCone (nerve (posetSubBelow (· ∈ boolProperOpens) (⊤ : Opens Bool))ᵒᵖ) ⟶
          nerve (Fin 2))
      (hq : simplicialLeftConeDiagram.app _ ≫ q =
        sievePresheafDiagram nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens),
      IsLimitDiagram q ∧
      ∀ (e : (simplicialOvercategory
          (sievePresheafDiagram nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens)).Edge
          (coneVertex (posetCone (· ∈ boolProperOpens) (⊤ : Opens Bool) ≫ nonSheafPresheaf)
            (simplicialLeftConeDiagram_posetCone_comp nonSheafPresheaf (⊤ : Opens Bool)
              boolProperOpens))
          (coneVertex q hq)),
        ¬ IsIso (HomotopyCategory.homMk
          ((coneComparisonApexEdge e).ofEq
            (limitConeApex_posetCone_comp nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens)
            rfl))) ∧
    ¬ IsSheaf nonSheafPresheaf := by
  let q : simplicialLeftCone (nerve (posetSubBelow (· ∈ boolProperOpens) (⊤ : Opens Bool))ᵒᵖ) ⟶
      nerve (Fin 2) := SSet.const (nerveVertex (1 : Fin 2))
  have hq : simplicialLeftConeDiagram.app _ ≫ q =
      sievePresheafDiagram nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens :=
    (SSet.comp_const _ _).trans sievePresheafDiagram_nonSheaf_proper.symm
  have hqLim : IsLimitDiagram q := isLimitDiagram_constOne _
  have hNotIso : ∀ (e : (simplicialOvercategory
      (sievePresheafDiagram nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens)).Edge
      (coneVertex (posetCone (· ∈ boolProperOpens) (⊤ : Opens Bool) ≫ nonSheafPresheaf)
        (simplicialLeftConeDiagram_posetCone_comp nonSheafPresheaf (⊤ : Opens Bool)
          boolProperOpens))
      (coneVertex q hq)),
      ¬ IsIso (HomotopyCategory.homMk
        ((coneComparisonApexEdge e).ofEq
          (limitConeApex_posetCone_comp nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens)
          rfl)) := by
    intro e hIso
    let fIso : HomotopyCategory.mk (nonSheafPresheaf.app (op ⦋0⦌) (posetOpVertex (⊤ : Opens Bool))) ⟶
        HomotopyCategory.mk (limitConeApex q) :=
      HomotopyCategory.homMk ((coneComparisonApexEdge e).ofEq
        (limitConeApex_posetCone_comp nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens) rfl)
    let : IsIso fIso := hIso
    let invHom : HomotopyCategory.mk (limitConeApex q) ⟶
        HomotopyCategory.mk (nonSheafPresheaf.app (op ⦋0⦌) (posetOpVertex (⊤ : Opens Bool))) :=
      CategoryTheory.inv fIso
    obtain ⟨g, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom invHom
    have hSrc : g.edge.obj 0 = (1 : Fin 2) := by
      have h1 := congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) g.src_eq
      exact h1
    have hTgt : g.edge.obj 1 = (0 : Fin 2) := by
      have h1 := congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) g.tgt_eq
      exact h1.trans (by change (if (⊤ : Opens Bool) = ⊤ then (0 : Fin 2) else 1) = 0; simp)
    have hle : g.edge.obj 0 ≤ g.edge.obj 1 :=
      leOfHom (g.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    rw [hSrc, hTgt] at hle
    exact absurd hle (by decide)
  refine ⟨⟨q, hq, hqLim, hNotIso⟩, fun hShv ↦ ?_⟩
  obtain ⟨e⟩ := exists_coneComparisonEdge
    (posetCone (· ∈ boolProperOpens) (⊤ : Opens Bool) ≫ nonSheafPresheaf) q
    (simplicialLeftConeDiagram_posetCone_comp nonSheafPresheaf (⊤ : Opens Bool) boolProperOpens)
    hq hqLim
  exact hNotIso e ((isLimitDiagram_posetCone_iff_isEquivalence_comparison nonSheafPresheaf
    (⊤ : Opens Bool) boolProperOpens q hq hqLim e).1
    (hShv (⊤ : Opens Bool) boolProperOpens boolProperOpens_isCovering))

/-! ### 3. Positive and Negative Witnesses for HTT Remark 7.3.3.3 (`Shv(Bool) ≅ Shv(Bool; S)`) -/

/-- Instantiation of the full **HTT Remark 7.3.3.3** identification on discrete `Bool`:
simplicial isomorphism `Shv(Bool) ≅ Shv(ULift Bool; S)` and categorical equivalence. -/
example :
    SiteSheaves.sheavesOnSite (openGrothendieckTopology Bool) =
      (sheavesOfSpace (ULift.{1} Bool) spaces.{0}).preimage
        (presheavesOpensIso Homeomorph.ulift).hom ∧
    SSet.categoricalEquivalences (sheavesOnSiteIsoSheavesOfSpaceULift Bool).hom :=
  ⟨sheavesOnSite_eq_preimage_sheavesOfSpace Homeomorph.ulift,
   categoricalEquivalences_sheavesOnSiteToSheavesOfSpace Homeomorph.ulift⟩

/-- **Positive sheaf witness for HTT Remark 7.3.3.3**: the non-constant initial sheaf
`SiteSheaves.emptyCoverSheaf (openGrothendieckTopology Bool)` (contractible on `∅`, empty on
`{true}`, `{false}`, `⊤`) lies in `Shv(Bool)`, so its transport along `presheavesOpensIso
Homeomorph.ulift` satisfies `IsSheaf` of Definition 7.3.3.1. -/
example :
    let F := (SiteSheaves.emptyCoverSheaf (openGrothendieckTopology Bool)).val
    F ∈ (SiteSheaves.sheavesOnSite (openGrothendieckTopology Bool)).obj (op ⦋0⦌) ∧
    IsSheaf ((functionSpaceVertexEquiv (nerve (Opens (ULift.{1} Bool))ᵒᵖ) spaces.{0}).symm
      ((presheavesOpensIso Homeomorph.ulift).hom.app (op ⦋0⦌) F)) := by
  let F := (SiteSheaves.emptyCoverSheaf (openGrothendieckTopology Bool)).val
  have hMem : F ∈ (SiteSheaves.sheavesOnSite (openGrothendieckTopology Bool)).obj (op ⦋0⦌) :=
    (SiteSheaves.emptyCoverSheaf (openGrothendieckTopology Bool)).property
  exact ⟨hMem, (mem_sheavesOnSite_iff_isSheaf Homeomorph.ulift F).1 hMem⟩

/-- The canonical morphism `emptySpace ⟶ onePointSpace` as a 1-simplex in `spaces.{0}`. -/
private def emptyToPointEdge : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom
    (ObjectProperty.homMk ((Functor.isTerminalConst _ Types.isTerminalPUnit).from
      presheaves.emptySpace.{0}.obj) : presheaves.emptySpace.{0} ⟶ onePointSpace.{0})).edge

private theorem emptyToPointEdge_zero :
    emptyToPointEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      spaces.ofKan presheaves.emptySpace.{0} := by
  change edgeVertex emptyToPointEdge 0 = _
  rw [← edge_δ_one, emptyToPointEdge, Equiv.apply_symm_apply]
  exact (spacesEdgeOfHom _).src_eq

private theorem emptyToPointEdge_one :
    emptyToPointEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      spaces.ofKan onePointSpace.{0} := by
  change edgeVertex emptyToPointEdge 1 = _
  rw [← edge_δ_zero, emptyToPointEdge, Equiv.apply_symm_apply]
  exact (spacesEdgeOfHom _).tgt_eq

/-- Contravariant functor `(Opens (ULift.{1} Bool))ᵒᵖ ⥤ SimplexCategory` (valued in `Fin 2`) sending
`⊤ ↦ 0` and every proper open to `1`, inducing a simplicial map into `Δ[1]`. -/
private def uliftNonSheafToDeltaOne :
    nerve (Opens (ULift.{1} Bool))ᵒᵖ ⟶ (Δ[1] : SSet.{1}) :=
  { app := fun d ↦ ↾fun x ↦ SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦ if (x.obj i).unop = ⊤ then (0 : Fin 2) else (1 : Fin 2),
         fun {i j} hij ↦ by
           have hle : (x.obj j).unop ≤ (x.obj i).unop := leOfHom (x.map (homOfLE hij)).unop
           by_cases hi : (x.obj i).unop = ⊤
           · simp [hi]
           · have hj : (x.obj j).unop ≠ ⊤ := fun hjt ↦ hi (top_unique (hjt ▸ hle))
             simp [hi, hj]⟩)
    naturality := fun d₁ d₂ f ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      ext i
      rfl }

/-- **Negative non-sheaf witness for HTT Remark 7.3.3.3**: the space-valued presheaf sending `⊤` to
`emptySpace` and every proper open of `ULift Bool` to `onePointSpace` fails `IsSheaf` (since its
restriction to the nontrivial cover `boolProperOpens` is constant at `onePointSpace`, so a limit
cone would yield a map `onePointSpace ⟶ emptySpace`), and therefore its image in
`presheaves (nerve (Opens Bool))` does NOT belong to
`SiteSheaves.sheavesOnSite (openGrothendieckTopology Bool)`. -/
example :
    let e : ULift.{1} Bool ≃ₜ Bool := Homeomorph.ulift
    let ΦF : nerve (Opens (ULift.{1} Bool))ᵒᵖ ⟶ spaces.{0} :=
      uliftNonSheafToDeltaOne ≫ emptyToPointEdge
    let F_bad : (presheaves (nerve (Opens Bool))) _⦋0⦌ :=
      (presheavesOpensIso e).inv.app (op ⦋0⦌)
        (functionSpaceVertexEquiv (nerve (Opens (ULift.{1} Bool))ᵒᵖ) spaces.{0} ΦF)
    F_bad ∉ (SiteSheaves.sheavesOnSite (openGrothendieckTopology Bool)).obj (op ⦋0⦌) ∧
    ¬ IsSheaf ΦF := by
  let e : ULift.{1} Bool ≃ₜ Bool := Homeomorph.ulift
  let ΦF : nerve (Opens (ULift.{1} Bool))ᵒᵖ ⟶ spaces.{0} :=
    uliftNonSheafToDeltaOne ≫ emptyToPointEdge
  let F_bad : (presheaves (nerve (Opens Bool))) _⦋0⦌ :=
    (presheavesOpensIso e).inv.app (op ⦋0⦌)
      (functionSpaceVertexEquiv (nerve (Opens (ULift.{1} Bool))ᵒᵖ) spaces.{0} ΦF)
  have hNotSheaf : ¬ IsSheaf ΦF := by
    intro hShv
    let S' : Set (Opens (ULift.{1} Bool)) := e.opensCongr.symm '' boolProperOpens
    let U' : Opens (ULift.{1} Bool) := ⊤
    have hcov' : IsCoveringSieve U' S' := by
      refine ⟨?_, fun _ _ ↦ le_top, fun y _ ↦ ?_⟩
      · intro a b hab ha
        rcases ha with ⟨a', ha', rfl⟩
        refine ⟨e.opensCongr b, boolProperOpens_isLowerSet ?_ ha', e.opensCongr.symm_apply_apply b⟩
        exact e.opensCongr.symm.le_iff_le.1 (by simpa only [OrderIso.symm_apply_apply] using hab)
      · obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.1 (boolProperOpens_isCovering.2.2 (Set.mem_univ (e y)))
        exact Set.mem_iUnion₂.2 ⟨e.opensCongr.symm V, ⟨V, hV, rfl⟩, hyV⟩
    have hLim : IsLimitDiagram (posetCone (· ∈ S') U' ≫ ΦF) := hShv U' S' hcov'
    have hBaseDelta : nerveMap (posetSubBelowIncl (· ∈ S') U') ≫ uliftNonSheafToDeltaOne =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      ext i
      rcases (x.obj i).unop.2.2 with ⟨V, hV, hVeq⟩
      have hNe : (x.obj i).unop.1 ≠ ⊤ := by
        intro hTop
        apply hV
        have h1 : e.opensCongr (x.obj i).unop.1 = ⊤ := by rw [hTop]; exact map_top _
        rw [← hVeq, e.opensCongr.apply_symm_apply] at h1
        exact h1
      change (if (x.obj i).unop.1 = ⊤ then (0 : Fin 2) else 1).val = (1 : Fin 2).val
      simp [hNe]
    have hBaseConst : sievePresheafDiagram ΦF U' S' =
        SSet.const (spaces.ofKan onePointSpace.{0}) := by
      dsimp only [sievePresheafDiagram, ΦF]
      rw [← Category.assoc, hBaseDelta, SSet.const_comp, emptyToPointEdge_one]
    let qPt : simplicialLeftCone (nerve (posetSubBelow (· ∈ S') U')ᵒᵖ) ⟶ spaces.{0} :=
      SSet.const (spaces.ofKan onePointSpace.{0})
    have hqPt : simplicialLeftConeDiagram.app _ ≫ qPt = sievePresheafDiagram ΦF U' S' :=
      (SSet.comp_const _ _).trans hBaseConst.symm
    obtain ⟨edge⟩ := exists_coneComparisonEdge qPt (posetCone (· ∈ S') U' ≫ ΦF) hqPt
      (simplicialLeftConeDiagram_posetCone_comp ΦF U' S') hLim
    let apexEdge := (coneComparisonApexEdge edge).ofEq rfl
      (limitConeApex_posetCone_comp ΦF U' S')
    have hTopVal : ΦF.app (op ⦋0⦌) (posetOpVertex U') = spaces.ofKan presheaves.emptySpace.{0} := by
      have h0 : uliftNonSheafToDeltaOne.app (op ⦋0⦌) (posetOpVertex U') =
          stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        ext i
        change (if U' = ⊤ then (0 : Fin 2) else 1).val = (0 : Fin 2).val
        simp [U']
      change emptyToPointEdge.app (op ⦋0⦌)
        (uliftNonSheafToDeltaOne.app (op ⦋0⦌) (posetOpVertex U')) = _
      rw [h0]
      exact emptyToPointEdge_zero
    let badEdge :
        spaces.{0}.Edge (spaces.ofKan onePointSpace.{0})
          (spaces.ofKan presheaves.emptySpace.{0}) :=
      apexEdge.ofEq rfl hTopVal
    let badMap := spacesHom badEdge
    have hPt : (spaces.vertexEquiv (spaces.ofKan onePointSpace.{0})).obj _⦋0⦌ := PUnit.unit
    have hEmpty : (spaces.vertexEquiv (spaces.ofKan presheaves.emptySpace.{0})).obj _⦋0⦌ :=
      badMap.hom.app (op ⦋0⦌) hPt
    exact PEmpty.elim hEmpty
  have hTransport : (functionSpaceVertexEquiv (nerve (Opens (ULift.{1} Bool))ᵒᵖ) spaces.{0}).symm
      ((presheavesOpensIso e).hom.app (op ⦋0⦌) F_bad) = ΦF := by
    dsimp only [F_bad]
    rw [Iso.inv_hom_id_app_apply, Equiv.symm_apply_apply]
  refine ⟨fun hMem ↦ hNotSheaf ?_, hNotSheaf⟩
  rw [← hTransport]
  exact (mem_sheavesOnSite_iff_isSheaf e F_bad).1 hMem

end

end HigherToposTheory.Examples.SheafLimitEquivalence
