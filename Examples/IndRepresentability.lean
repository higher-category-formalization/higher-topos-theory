module

import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter5.IndRepresentability
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Moving example for Ind-object representability (HTT Remark 5.5.2.8)

Instantiates the localization-free Ind-object representability theorem
`isRepresentable_iff_preservesSmallLimits_via_ind` (and its `printedCovariantYonedaRestriction`
form) on the presentable `∞`-category `C = spaces.{0}` with a homotopically nonconstant
limit-preserving functor `F : spaces.{0}ᵒᵖ ⟶ spaces.{0}` whose values at the empty space `∅`
and the one-point space `*` are distinct (`Map(∅, ∅)` is nonempty while `Map(*, ∅)` is empty).
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (leftFibrations pointUndercategoryIdentity isInitial_pointUndercategoryIdentity
    joinExtensionsProjection joinExtensionsProjection_app_identity
    quasicategory_ulift_iff leftMappingSpace leftMappingSpaceHomEquiv)
open HigherToposTheory HigherToposTheory.IndRepresentability
open scoped Simplicial

namespace HigherToposTheoryExamples.IndRepresentability

noncomputable section

private theorem nonempty_edge_of_undercategory_vertex {C : SSet.{u}} [C.Quasicategory]
    (y : C _⦋0⦌) (e : (simplicialUndercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Nonempty (SSet.Edge y ((simplicialUndercategoryProjection (SSet.const y)).app (op ⦋0⦌) e)) := by
  let i := simplicialUndercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨a, ha₁, ha₀⟩ := (isInitial_pointUndercategoryIdentity y).exists_hom (i.hom.app (op ⦋0⦌) e)
  let E := (SSet.Edge.mk a ha₁ ha₀).map (joinExtensionsProjection (SSet.const y))
  exact ⟨E.ofEq (joinExtensionsProjection_app_identity y) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialUndercategoryIsoShared_projection _) (op ⦋0⦌)) e)⟩

private theorem nonempty_hom_leftMappingSpace_of_edge {D : SSet.{u}} {a b : D _⦋0⦌}
    (e : SSet.Edge a b) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ leftMappingSpace a b) := by
  have h₁ : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge = SSet.const a := by
    rw [← Category.assoc, simplicialJoinStdIso_inl,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h₂ : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge = SSet.const b := by
    rw [← Category.assoc, simplicialJoinStdIso_inr,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
      e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  exact ⟨(leftMappingSpaceHomEquiv _ a b).symm ⟨_, h₁, h₂⟩⟩

private theorem eval_iso_of_areHomotopic {D : SSet.{v + 1}} {F G : D ⟶ spaces.{v}}
    (h : AreHomotopic F G) (y : D _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) y) ≅
      HomotopyCategory.mk (G.app (op ⦋0⦌) y)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨iso⟩ := h
  let ev := mapHomotopyCategory (evalAtVertex (K := D) y spaces.{v})
  have hf : ev.obj (HomotopyCategory.mk (X := (ihom D).obj spaces.{v})
      (SSet.functionSpaceVertexEquiv D spaces.{v} F)) =
      HomotopyCategory.mk (F.app (op ⦋0⦌) y) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv F y)
  have hg : ev.obj (HomotopyCategory.mk (X := (ihom D).obj spaces.{v})
      (SSet.functionSpaceVertexEquiv D spaces.{v} G)) =
      HomotopyCategory.mk (G.app (op ⦋0⦌) y) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv G y)
  exact ⟨eqToIso hf.symm ≪≫ ev.mapIso iso ≪≫ eqToIso hg⟩

private theorem nonempty_edge_of_undercategory_pullback_vertex {C B : SSet.{u}} [C.Quasicategory]
    {a : (Δ[0] : SSet.{u}) ⟶ C} {y : C _⦋0⦌} (ha : a = SSet.const y)
    {G : B ⟶ C} {v : B _⦋0⦌}
    (p : (pullback (simplicialUndercategoryProjection a) G) _⦋0⦌)
    (hp : (pullback.snd (simplicialUndercategoryProjection a) G).app (op ⦋0⦌) p = v) :
    Nonempty (SSet.Edge y (G.app (op ⦋0⦌) v)) := by
  subst ha
  let pt := (pullback.fst (simplicialUndercategoryProjection (SSet.const y)) G).app (op ⦋0⦌) p
  have hproj : (simplicialUndercategoryProjection (SSet.const y)).app (op ⦋0⦌) pt =
      G.app (op ⦋0⦌) v := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (pullback.condition (f := simplicialUndercategoryProjection (SSet.const y)) (g := G))
        (op ⦋0⦌)) p
    exact h.trans (congrArg (G.app (op ⦋0⦌)) hp)
  obtain ⟨e⟩ := nonempty_edge_of_undercategory_vertex y pt
  exact ⟨e.ofEq rfl hproj⟩

private theorem exists_undercategory_pullback_vertex_of_edge {C B : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {y : C _⦋0⦌} (ha : a = SSet.const y)
    {G : B ⟶ C} {v : B _⦋0⦌}
    (e : SSet.Edge y (G.app (op ⦋0⦌) v)) :
    ∃ s : (Δ[0] : SSet.{u}) ⟶ pullback (simplicialUndercategoryProjection a) G,
      s ≫ pullback.snd (simplicialUndercategoryProjection a) G = SSet.const v := by
  subst ha
  obtain ⟨mLM⟩ := nonempty_hom_leftMappingSpace_of_edge e
  let fibMap : (Δ[0] : SSet.{u}) ⟶
      pullback (simplicialUndercategoryProjection (SSet.const y)) (SSet.const (G.app (op ⦋0⦌) v)) :=
    mLM ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace y (G.app (op ⦋0⦌) v)).inv
  have hcond : (fibMap ≫ pullback.fst _ _) ≫ simplicialUndercategoryProjection (SSet.const y) =
      SSet.const v ≫ G := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.const_comp]
    have hterm : fibMap ≫ pullback.snd _ _ = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, Category.id_comp]
  exact ⟨pullback.lift (fibMap ≫ pullback.fst _ _) (SSet.const v) hcond, pullback.lift_snd _ _ _⟩

private theorem nonempty_edge_of_printedCovariant_homotopy_eq
    {F : spaces.{0}.op ⟶ spaces.{0}} {U V : spaces.{0} _⦋0⦌}
    (hRep : AreHomotopic
      ((SSet.uliftFunctor.{2, 1}).map F ≫ spacesValueUniverseLift.{0})
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)))
    (hEq : F.app (op ⦋0⦌) (SSet.opObjEquiv.symm U) = F.app (op ⦋0⦌) (SSet.opObjEquiv.symm V)) :
    Nonempty (spaces.{0}.Edge V U) := by
  let xU : spaces.{0}.op _⦋0⦌ := SSet.opObjEquiv.symm U
  let xV : spaces.{0}.op _⦋0⦌ := SSet.opObjEquiv.symm V
  let _ : spaces.{0}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let _ : ((SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op).Quasicategory :=
    (quasicategory_ulift_iff spaces.{0}.op).2 inferInstance
  let G : (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op ⟶ spaces.{1} :=
    printedCovariantYonedaRestriction xU
  have hSame : ((SSet.uliftFunctor.{2, 1}).map F ≫ spacesValueUniverseLift.{0}).app
      (op ⦋0⦌) (ULift.up xU) =
      ((SSet.uliftFunctor.{2, 1}).map F ≫ spacesValueUniverseLift.{0}).app
      (op ⦋0⦌) (ULift.up xV) := by
    change spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (F.app (op ⦋0⦌) xU)) =
      spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (F.app (op ⦋0⦌) xV))
    exact congrArg (fun z ↦ spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up z)) hEq
  obtain ⟨iU⟩ := eval_iso_of_areHomotopic hRep (ULift.up xU)
  obtain ⟨iV⟩ := eval_iso_of_areHomotopic hRep (ULift.up xV)
  have iUV : HomotopyCategory.mk (G.app (op ⦋0⦌) (ULift.up xU)) ≅
      HomotopyCategory.mk (G.app (op ⦋0⦌) (ULift.up xV)) :=
    iU.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk hSame) ≪≫ iV
  have hZig := printedCovariantYonedaRestriction_pointUnder_zigzag (K := spaces.{0}.op) xU
  have hLF_P : leftFibrations (pullback.snd pointedSpacesProjection.{1} G) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  let u0 : ((SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op) _⦋0⦌ := ULift.up xU
  let v0 : ((SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op) _⦋0⦌ := ULift.up xV
  have hLF_Q : leftFibrations (simplicialUndercategoryProjection
      (SSet.const u0 : (Δ[0] : SSet.{2}) ⟶ (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  obtain ⟨fwd, _⟩ := exists_covariantHEquivalence_of_zigzag hLF_P hZig
  obtain ⟨bwd, _⟩ := exists_covariantHEquivalence_of_zigzag hLF_Q hZig.symm
  -- Step 1: transport the identity vertex in `(spaces.{0}.op↑)_{xU/}` along `bwd` to get an edge
  -- `* → G(xU)`.
  let q0 : (simplicialUndercategory (SSet.const u0 :
      (Δ[0] : SSet.{2}) ⟶ (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op)) _⦋0⦌ :=
    (simplicialUndercategoryIsoShared (SSet.const u0)).inv.app (op ⦋0⦌)
      (pointUndercategoryIdentity u0)
  have hq0_proj : (simplicialUndercategoryProjection (SSet.const u0 :
      (Δ[0] : SSet.{2}) ⟶ (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op)).app (op ⦋0⦌) q0 = u0 := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialUndercategoryIsoShared_projection (SSet.const u0)) (op ⦋0⦌)) q0
    have h2 : (simplicialUndercategoryIsoShared (SSet.const u0)).hom.app (op ⦋0⦌) q0 =
        pointUndercategoryIdentity u0 :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialUndercategoryIsoShared (SSet.const u0)).inv_hom_id (op ⦋0⦌))
        (pointUndercategoryIdentity u0)
    exact h1.symm.trans (by
      change (joinExtensionsProjection (SSet.const u0)).app (op ⦋0⦌)
        ((simplicialUndercategoryIsoShared (SSet.const u0)).hom.app (op ⦋0⦌) q0) = _
      rw [h2]
      exact joinExtensionsProjection_app_identity u0)
  have hp0_snd : (pullback.snd pointedSpacesProjection.{1} G).app (op ⦋0⦌)
      (bwd.left.app (op ⦋0⦌) q0) = u0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app bwd.w (op ⦋0⦌)) q0).trans hq0_proj
  have hconst : onePointSpaceVertex.{1} = SSet.const (spaces.ofKan onePointSpace.{1}) :=
    (spaces.yonedaEquiv_symm_ofKan onePointSpace.{1}).symm
  obtain ⟨eU⟩ := nonempty_edge_of_undercategory_pullback_vertex hconst
    (bwd.left.app (op ⦋0⦌) q0) hp0_snd
  -- Step 2: compose `* → G(xU)` with `iUV : G(xU) ≅ G(xV)` in `h(spaces.{1})`, lift to `P`,
  -- and push along `fwd` to `(spaces.{0}.op↑)_{xU/}`.
  obtain ⟨eV, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk eU ≫ iUV.hom)
  obtain ⟨pV, hpV⟩ := exists_undercategory_pullback_vertex_of_edge hconst (eV.ofEq rfl rfl)
  let qV := (pV ≫ fwd.left).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hqV_proj : (simplicialUndercategoryProjection (SSet.const u0 :
      (Δ[0] : SSet.{2}) ⟶ (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op)).app (op ⦋0⦌) qV = v0 := by
    have h1 : (pV ≫ fwd.left) ≫ simplicialUndercategoryProjection (SSet.const u0) =
        SSet.const v0 := by
      rw [Category.assoc]
      exact (congrArg (pV ≫ ·) fwd.w).trans hpV
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    simpa [qV] using h2
  obtain ⟨eUL⟩ := nonempty_edge_of_undercategory_vertex u0 qV
  have eUL' := eUL.ofEq rfl hqV_proj
  let eOp : SSet.Edge xU xV :=
    SSet.Edge.mk eUL'.edge.down (congrArg ULift.down eUL'.src_eq) (congrArg ULift.down eUL'.tgt_eq)
  exact ⟨SSet.Edge.mk (SSet.opObjEquiv eOp.edge)
    (by simp [δ_opObjEquiv, eOp.tgt_eq, xV])
    (by simp [δ_opObjEquiv, eOp.src_eq, xU])⟩

/-- The presentable `∞`-category `spaces.{0}` is equivalent to `Ind_κ(A)` for a small `κ`-closed
quasicategory `A`. -/
theorem spaces_exists_isKappaClosed_indObjects_equivalence :
    ∃ (κ : Cardinal.{0}) (A : SSet.{0}) (_ : A.Quasicategory),
      IsKappaClosed A κ ∧
      ∃ e : (indObjects A κ : SSet.{1}) ⟶ spaces.{0}, categoricalEquivalences e :=
  exists_isKappaClosed_indObjects_equivalence_of_isPresentable
    (isPresentableQuasicategory_iff_isIndAccessible.2
      isIndAccessible_and_admitsSmallColimits_spaces.{0})

/-- Moving (nonconstant) limit-preserving functor `F : spaces.{0}ᵒᵖ ⟶ spaces.{0}` whose values at
`∅` and `*` are distinct (not even equivalent in `h(spaces.{0})`), witnessing both directions of
`isRepresentable_iff_preservesSmallLimits_via_ind` and
`isRepresentable_printedCovariant_iff_preservesSmallLimits_via_ind`. -/
theorem spaces_moving_representable_via_ind :
    let hS : IsPresentableQuasicategory.{0, 1} spaces.{0} :=
      isPresentableQuasicategory_iff_isIndAccessible.2
        isIndAccessible_and_admitsSmallColimits_spaces.{0}
    let U : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan (PEmpty : Type 0))
    let F : spaces.{0}.op ⟶ spaces.{0} := locallySmallRepresentedFunctor hS.1.1 U
    let xEmpty : spaces.{0}.op _⦋0⦌ := SSet.opObjEquiv.symm U
    let xPt : spaces.{0}.op _⦋0⦌ := SSet.opObjEquiv.symm (spaces.ofKan onePointSpace.{0})
    (F.app (op ⦋0⦌) xEmpty ≠ F.app (op ⦋0⦌) xPt) ∧
      PreservesSmallLimits.{0, 1} F ∧
      (∃ U' : spaces.{0} _⦋0⦌, AreHomotopic F (locallySmallRepresentedFunctor hS.1.1 U')) ∧
      (∃ U' : spaces.{0} _⦋0⦌,
        AreHomotopic ((SSet.uliftFunctor.{2, 1}).map F ≫ spacesValueUniverseLift.{0})
          (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U'))) := by
  intro hS U F xEmpty xPt
  have hLim : PreservesSmallLimits.{0, 1} F :=
    preservesSmallLimits_locallySmallRepresentedFunctor hS.1.1 U
  refine ⟨?_, hLim,
    (isRepresentable_iff_preservesSmallLimits_via_ind hS F).2 hLim,
    (isRepresentable_printedCovariant_iff_preservesSmallLimits_via_ind hS F).2 hLim⟩
  intro hEq
  obtain ⟨eSp⟩ := nonempty_edge_of_printedCovariant_homotopy_eq
    (areHomotopic_locallySmallRepresentedFunctor_printedCovariant hS.1.1 U) hEq
  obtain ⟨vEmpty⟩ := (nonempty_edge_onePointSpace_iff U).1 ⟨eSp⟩
  have hEmptyEq : (spaces.vertexEquiv U).obj _⦋0⦌ = PEmpty := by
    change (spaces.vertexEquiv (spaces.ofKan (discreteKan (PEmpty : Type 0)))).obj _⦋0⦌ = PEmpty
    rw [spaces.vertexEquiv_ofKan]
    rfl
  exact PEmpty.elim (cast hEmptyEq vEmpty)

end

end HigherToposTheoryExamples.IndRepresentability
