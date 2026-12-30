module

import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import all HigherToposTheory.Chapter6.SmallSheavesOnTopos
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

private abbrev L := (LTop.{u} : SSet.{u+2})
private abbrev A := (ihom L.{u}).obj spaces.{u+1}
private abbrev up := SSet.uliftFunctor.{u+3,u+2}
private abbrev D := (opFunctorCompOpFunctorIso.app L.{u})
private abbrev preD : A.{u} ⟶ (ihom L.{u}.op.op).obj spaces.{u+1} := (pre D.hom).app _
private abbrev J := up.map preD.{u} ≫ presheavesValueLift L.{u}.op
private abbrev K := homotopyCategoryULiftUp.{u+3} A.{u} ⋙ mapHomotopyCategory J

private theorem Jff : SimplicialMap.IsFullyFaithful J.{u} := by
  have hp : IsIso preD.{u} := by
    exact ⟨(pre D.inv).app _, by unfold preD; rw [ ← NatTrans.comp_app,
      ← pre_map, Iso.inv_hom_id, pre_id]; rfl, by
      unfold preD
      rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl⟩
  exact (CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (up.map preD.{u}))).comp (isFullyFaithful_presheavesValueLift _)

private theorem Jrep (x : L.{u} _⦋0⦌) (H : A.{u} _⦋0⦌)
    (hH : IsCorepresentedBy ((functionSpaceVertexEquiv _ _).symm H) x) :
    Nonempty (K.obj (mk₀ H) ≅ mk₀ (printedYonedaVertex (opObjEquiv.symm x : L.op _⦋0⦌))) := by
  let F := (functionSpaceVertexEquiv _ _).symm H
  have h : AreHomotopic (up.map F ≫ spacesValueUniverseLift.{u+1})
      (printedCovariantYonedaRestriction x) :=
    hH.trans (areHomotopic_printedYonedaEmbedding_evalAtVertex x)
  rw [printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf] at h
  have hh := h.comp_left (up.map D.hom)
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    Iso.hom_inv_id, up.map_id, Category.id_comp, AreHomotopic,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hh
  erw [← printedYonedaPresheaf_asVertex (opObjEquiv.symm x : L.op _⦋0⦌), ← presheavesValueLift_app_vertex (D := L.op) (D.hom ≫ F),
    ← functionSpaceVertexEquiv_pre] at hh
  dsimp only [F] at hh
  erw [Equiv.apply_symm_apply] at hh
  exact hh

private theorem Jeval (x : L.{u} _⦋0⦌) :
    J ≫ evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm x : L.op _⦋0⦌)) spaces.{u+2} =
      up.map (evalAtVertex x spaces.{u+1}) ≫ spacesValueUniverseLift.{u+1} := by
  unfold J preD
  rw [Category.assoc, presheavesValueLift_evalAtVertex, ← Category.assoc,
    ← Functor.map_comp, pre_comp_evalAtVertex_local]
  rfl

private theorem hoComp {B C E : SSet.{u}} (f : B ⟶ C) (g : C ⟶ E) :
    mapHomotopyCategory f ⋙ mapHomotopyCategory g = mapHomotopyCategory (f ≫ g) := by
  change (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map g).toFunctor = _
  rw [← show (hoFunctor.map (f ≫ g)).toFunctor =
    (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map g).toFunctor by rw [hoFunctor.map_comp]; rfl]
  rfl

private theorem upNat (f : A.{u} ⟶ spaces.{u+1}) :
    homotopyCategoryULiftUp.{u+3} A ⋙ mapHomotopyCategory (up.map f) =
      mapHomotopyCategory f ⋙ homotopyCategoryULiftUp.{u+3} spaces.{u+1} := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    induction x using SSet.HomotopyCategory.rec with
    | mk x => rfl
  · intro x y a
    induction x using SSet.HomotopyCategory.rec with
    | mk x =>
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom a
    simp only [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private def down (s : spaces.{u+1}.HomotopyCategory) :
    (enlarge ⋙ spacesπ₀).obj s ≃ spacesπ₀.obj s := by
  induction s using SSet.HomotopyCategory.rec with
  | mk s => exact (liftComponents s).symm

private theorem downNat {s t : spaces.{u+1}.HomotopyCategory} (f : s ⟶ t)
    (p : (enlarge ⋙ spacesπ₀).obj s) :
    down t ((enlarge ⋙ spacesπ₀).map f p) = spacesπ₀.map f (down s p) := by
  induction s using SSet.HomotopyCategory.rec with
  | mk s =>
  induction t using SSet.HomotopyCategory.rec with
  | mk t =>
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  apply (liftComponents t).injective
  change liftComponents t ((liftComponents t).symm _) = _
  erw [Equiv.apply_symm_apply, spacesπ₀_map_homMk e, liftComponents_map]
  change _ = spacesπ₀.map _ (liftComponents s ((liftComponents s).symm p))
  rw [Equiv.apply_symm_apply]
  rfl

private theorem ambientYoneda (x : L.{u} _⦋0⦌) (H : A.{u} _⦋0⦌)
    (hH : IsCorepresentedBy ((functionSpaceVertexEquiv _ _).symm H) x) :
    Nonempty ((mapHomotopyCategory (evalAtVertex x spaces.{u+1}) ⋙ spacesπ₀).CorepresentableBy
      (mk₀ H)) := by
  let : A.{u}.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (up.obj A.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (printedPresheaves L.{u}.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : L.{u}.op.Quasicategory := quasicategory_op
  let ff : K.{u}.FullyFaithful :=
    (homotopyCategoryULiftEquivalence.{u+3} A).fullyFaithfulInverse.comp Jff.ordinary.some
  obtain ⟨i⟩ := Jrep x H hH
  obtain ⟨R⟩ := nonempty_corepresentableBy_printedYonedaVertex (opObjEquiv.symm x : L.op _⦋0⦌)
  let R' := R.ofIsoObj i
  let V := mapHomotopyCategory (evalAtVertex x spaces.{u+1})
  let E := mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex
    (opObjEquiv.symm x : L.op _⦋0⦌)) spaces.{u+2})
  have eq : K ⋙ E = V ⋙ enlarge := by
    unfold K E V enlarge
    rw [Functor.assoc, hoComp, Jeval, ← hoComp, ← Functor.assoc, upNat, Functor.assoc]
  have r : Nonempty ((K ⋙ E ⋙ spacesπ₀).CorepresentableBy (mk₀ H)) := by
    refine ⟨{ homEquiv := ff.homEquiv.trans R'.homEquiv
              homEquiv_comp := ?_ }⟩
    intro B C g f
    exact (congrArg (R'.homEquiv (Y := K.obj C)) (K.map_comp f g)).trans
      (R'.homEquiv_comp (K.map g) (K.map f))
  rw [← Functor.assoc, eq] at r
  obtain ⟨r⟩ := r
  refine ⟨{ homEquiv := r.homEquiv.trans (down _)
            homEquiv_comp := ?_ }⟩
  intro B C g f
  exact (congrArg (down (V.obj C)) (r.homEquiv_comp g f)).trans (downNat (V.map g) _)

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X) (U : X _⦋0⦌)
private abbrev sliceAt := (etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex U)
private abbrev rep := toSheaves.app (op ⦋0⦌) (rTopVertexOf hX)
private abbrev overRep := rep (isInfinityTopos_simplicialOvercategory hX U)

private theorem sliceVertexIso :
    Nonempty (mk₀ (sliceAt hX U) ≅ mk₀ (lTopVertexOf (isInfinityTopos_simplicialOvercategory hX U))) := by
  have hc := (EtaleSliceFunctor.classifiesCartesianFibration_sliceClassifier hX).classifiesLarge
  rw [← Category.assoc] at hc
  obtain ⟨j⟩ := (areHomotopic_etaleSliceFunctor hX hc).nonempty_mapHomotopyCategory_iso
  obtain ⟨_, _, hs⟩ := EtaleSliceFunctor.exists_globalSliceIdentification_etaleSliceFunctor hX
  obtain ⟨d, _, hd, _, _⟩ := hs U
  refine ⟨(j.app (mk₀ (etaleSliceVertex U))).symm ≪≫ ?_⟩
  let v := ((EtaleSliceFunctor.sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app
    (op ⦋0⦌) (etaleSliceVertex U))
  let w := lTopVertexOf (isInfinityTopos_simplicialOvercategory hX U)
  have hw : (catInfinity.vertexEquiv w.val).1 =
      simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u+1}) ⟶ X) :=
    by unfold w lTopVertexOf; rw [Equiv.apply_symm_apply]
  exact (nonempty_lTop_iso_of_categoricalEquivalence (x := v) (y := w)
    (d ≫ eqToHom hw.symm) (categoricalEquivalences.comp_mem _ _ hd
      (categoricalEquivalences.of_isIso _))).some

private theorem sliceAmbient :
    Nonempty ((mapHomotopyCategory (evalAtVertex (sliceAt hX U) spaces.{u+1}) ⋙ spacesπ₀).CorepresentableBy (mk₀ (overRep hX U).val)) := by
  obtain ⟨i⟩ := sliceVertexIso hX U
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.inv
  have hi : IsIso (homMk e) := he.symm ▸ i.isIso_inv
  exact ambientYoneda _ _ ((toSheaves_corepresentedBy
    (isInfinityTopos_simplicialOvercategory hX U)).trans
      (corepresentableFunctor_areHomotopic_of_isIso e hi))

private def sliceYoneda :
    (mapHomotopyCategory (lTopSheafRestriction hX) ⋙ evalLargeSheafπ₀ X U).CorepresentableBy (mk₀ (overRep hX U)) :=
  restrictSliceYoneda hX U (sliceAmbient hX U).some

set_option maxHeartbeats 130000

private def terminalHo {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    Limits.IsTerminal (mk₀ t) :=
  ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some

variable {T : X _⦋0⦌} (ht : IsFinal X T)
  {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
  (htX : IsFinal (largeSheaves.{u} X : SSet.{u+2}) tX)

include ht in
private theorem finalSliceIso :
    Nonempty (mk₀ (sliceAt hX T) ≅ mk₀ (lTopVertexOf hX)) := by
  have aux (v : L.{u} _⦋0⦌) (hv : (catInfinity.vertexEquiv v.val).1 = X) :
      Nonempty (mk₀ (sliceAt hX T) ≅ mk₀ v) := by
    subst X
    exact sliceIso v hX ht
  exact aux _ (by unfold lTopVertexOf; rw [Equiv.apply_symm_apply])

include ht in
private theorem terminalAmbient :
    Nonempty ((mapHomotopyCategory (evalAtVertex (sliceAt hX T) spaces.{u+1}) ⋙
      spacesπ₀).CorepresentableBy (mk₀ (rep hX).val)) := by
  obtain ⟨i⟩ := finalSliceIso hX ht
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.inv
  have hi : IsIso (homMk e) := he.symm ▸ i.isIso_inv
  exact ambientYoneda _ _ ((toSheaves_corepresentedBy hX).trans
    (corepresentableFunctor_areHomotopic_of_isIso e hi))

private def terminalYoneda :=
  restrictSliceYoneda (H := rep hX) hX T (terminalAmbient hX ht).some

private def finalYoneda :
    (evalLargeSheafπ₀ X T).CorepresentableBy (mk₀ tX) := by
  let : X.Quasicategory := hX.quasicategory
  exact (nonempty_corepresentableBy_of_iso_smallToLargeSheaves (U := T)
    ((terminalHo htX).uniqueUpToIso (terminalHo (isFinal_smallToLargeSheavesObj hX ht)))).some

private abbrev res := mapHomotopyCategory (lTopSheafRestriction hX)
private abbrev restrictedRep := (lTopSheafRestriction hX).app (op ⦋0⦌) (rep hX)

include ht htX in
private theorem existsIdentitySection :
    ∃ σ : Edge tX (restrictedRep hX),
      (finalYoneda hX ht htX).homEquiv (homMk σ) =
        (terminalYoneda hX ht).homEquiv (𝟙 (mk₀ (rep hX))) := by
  generalize (terminalYoneda hX ht).homEquiv (𝟙 (mk₀ (rep hX))) = p
  let Y := (finalYoneda hX ht htX).homEquiv (Y := mk₀ (restrictedRep hX))
  obtain ⟨σ, hσ⟩ := exists_edge_of_homotopyCategory_hom (Y.symm p)
  exact ⟨σ, (congrArg Y hσ).trans (Y.apply_symm_apply p)⟩

private def identitySection := (existsIdentitySection hX ht htX).choose

private abbrev idx (X : SSet.{u+1}) := (SSet.uliftFunctor.{u+2,u+1}).obj X.op
include ht hX in
private theorem testArrow :
    Nonempty ((idx X).Edge (printedYonedaEvaluationVertex T) (printedYonedaEvaluationVertex U)) := by
  let : X.Quasicategory := hX.quasicategory
  have hi := EtaleSliceFunctor.isInitial_sliceBaseOpVertex_of_isFinal ht
  obtain ⟨e, hs, he⟩ := hi.exists_hom (EtaleSliceFunctor.sliceBaseOpVertex U)
  let i : (EtaleSliceFunctor.sliceBase X).op ≅ idx X :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  exact ⟨(Edge.mk e hs he).map i.hom⟩


private abbrev testEdge (T U : X _⦋0⦌) :=
  (idx X).Edge (printedYonedaEvaluationVertex T) (printedYonedaEvaluationVertex U)

private def specialize (a : testEdge T U) :
    evalLargeSheafπ₀ X T ⟶ evalLargeSheafπ₀ X U := by
  let n := (exists_natTrans_evalAtVertex (C := spaces.{u+1}) a).choose
  unfold evalLargeSheafπ₀ evalLargeSheaf
  rw [← hoComp, ← hoComp]
  exact Functor.whiskerRight (Functor.whiskerLeft (mapHomotopyCategory (largeSheaves.{u} X).ι) n)
    spacesπ₀

private abbrev smallRep := @smallToLargeSheavesObj X hX.quasicategory U

private def toFinal := (terminalHo htX).from (mk₀ (smallRep hX U))

variable (Y : (evalLargeSheafπ₀ X U).CorepresentableBy (mk₀ (smallRep hX U)))

private theorem specializeFinal {C : Type*} [Category C] {x t b : C}
    {F G : C ⥤ Type u} (N : F ⟶ G) (B : F.CorepresentableBy t)
    (R : G.CorepresentableBy x) (ht : Limits.IsTerminal t)
    (τ : x ⟶ t) (σ : t ⟶ b) {p : F.obj b} (h : B.homEquiv σ = p) :
    N.app b p = R.homEquiv (τ ≫ σ) := by
  have he : N.app t (B.homEquiv (𝟙 t)) = R.homEquiv τ := by
    apply R.homEquiv.symm.injective
    exact ht.hom_ext _ _
  have hm := B.homEquiv_comp σ (𝟙 t)
  rw [Category.id_comp] at hm
  rw [← h, hm, ← ConcreteCategory.comp_apply, N.naturality, ConcreteCategory.comp_apply,
    he, R.homEquiv_comp]

private def atIdentity (T : X _⦋0⦌) (ht : IsFinal X T) :=
  (terminalYoneda hX ht).homEquiv (𝟙 (mk₀ (rep hX)))

include ht htX in
private theorem sectionSpecialization (a : testEdge T U) :
    (Functor.whiskerLeft (res hX) (specialize U a)).app (mk₀ (rep hX))
      (atIdentity hX T ht) =
      Y.homEquiv (toFinal hX U htX ≫ homMk (identitySection hX ht htX)) :=
  specializeFinal (specialize U a) (finalYoneda hX ht htX) Y (terminalHo htX)
    (toFinal hX U htX) (homMk (identitySection hX ht htX))
    (existsIdentitySection hX ht htX).choose_spec


/-- The arrow obtained by specializing the identity along T → U in the lifted opposite.
The target is fixed before U is chosen. -/
private def specializationArrow (ht : IsFinal X T) :
    mk₀ (overRep hX U) ⟶ mk₀ (rep hX) :=
  ((sliceYoneda hX U).homEquiv (Y := mk₀ (rep hX))).symm
    ((Functor.whiskerLeft (res hX) (specialize U (testArrow hX U ht).some)).app
      (mk₀ (rep hX)) (atIdentity hX T ht))

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
    {T : X _⦋0⦌} (ht : IsFinal X T)
    {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u+2}) tX)

/-- The action on the target must be fixed simultaneously for all slices.
The source may be identified separately for each slice. -/
private def GlobalAdjustment (b : mk₀ (rep hX) ≅ mk₀ (rep hX)) : Prop :=
  ∀ U : X _⦋0⦌, ∃ i : mk₀ (overRep hX U) ≅ mk₀ (overRep hX U),
    i.hom ≫ homMk (directProjection hX U) = specializationArrow hX U ht ≫ b.hom

variable (b : mk₀ (rep hX) ≅ mk₀ (rep hX))

private def correctedSection :=
  (exists_edge_of_homotopyCategory_hom
    (homMk (identitySection hX ht htX) ≫ (res hX).map b.hom)).choose

private def correctedYoneda (adj : GlobalAdjustment hX ht b) (U : X _⦋0⦌) :=
  (sliceYoneda hX U).ofIsoObj (adj U).choose.symm

private theorem correctedEquation (adj : GlobalAdjustment hX ht b) (U : X _⦋0⦌)
    (Y : (evalLargeSheafπ₀ X U).CorepresentableBy (mk₀ (smallRep hX U))) :
    (correctedYoneda hX ht b adj U).homEquiv (homMk (directProjection hX U)) =
      Y.homEquiv (toFinal hX U htX ≫ homMk (correctedSection hX ht htX b)) := by
  let Z := sliceYoneda hX U
  change Z.homEquiv ((adj U).choose.hom ≫ homMk (directProjection hX U)) = _
  have he : Z.homEquiv (specializationArrow hX U ht) =
      Y.homEquiv (toFinal hX U htX ≫ homMk (identitySection hX ht htX)) :=
    (Z.homEquiv.apply_symm_apply _).trans
      (sectionSpecialization hX U ht htX Y (testArrow hX U ht).some)
  have hc := (exists_edge_of_homotopyCategory_hom
    (homMk (identitySection hX ht htX) ≫ (res hX).map b.hom)).choose_spec
  rw [(adj U).choose_spec, Z.homEquiv_comp, he, correctedSection, hc,
    ← Category.assoc]
  exact (Y.homEquiv_comp _ _).symm

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
