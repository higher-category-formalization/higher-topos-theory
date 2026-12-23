module

public import HigherToposTheory.Chapter3.MarkedPresheafComponents
import all HigherToposTheory.Chapter3.MarkedPresheafComponents
import all HigherToposTheory.Chapter3.SharpMappingColimitComparison
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents (ComponentCategory componentFunctor of)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (classOf classOf_id classOf_comp
  isIso_classOf_iff_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev point : SSet.{u} := Δ[0]

private def markedKanTestOpposite {X : SSet.{u}} {p : X ⟶ point} (hp : IsCartesianFibration p) :
    MarkedSSet.{u}ᵒᵖ ⥤ KanHomotopyCategory.{u} := by
  let Y := MarkedSSetOver.mk (natural p hp) p
  let L := overPointFunctor.op ⋙ sharpMapOverPrecompFunctor Y
  let K (T : MarkedSSet.{u}ᵒᵖ) : KanHomotopyCategory.{u} :=
    ⟨L.obj T, (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1⟩
  exact {
    obj := K
    map := fun {_ _} f ↦ classOf (L.map f)
    map_id := fun T ↦ (congrArg (classOf (X := K T) (Y := K T)) (L.map_id T)).trans (classOf_id (K T))
    map_comp := fun {x y z} f g ↦ by
      rw [L.map_comp]
      exact classOf_comp (X := K x) (Y := K y) (Z := K z) (L.map f) (L.map g) }

private abbrev markedKanTest {X : SSet.{u}} {p : X ⟶ point} (hp : IsCartesianFibration p) :=
  (markedKanTestOpposite hp).rightOp

private theorem isIso_markedKanTest_iff {X : SSet.{u}} {p : X ⟶ point} (hp : IsCartesianFibration p)
    {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    IsIso ((markedKanTest hp).map f) ↔
      HasSimplicialHomotopyInverse (sharpMapOverPrecomp (overPointFunctor.map f)
        (MarkedSSetOver.mk (natural p hp) p)) := by
  let g := (markedKanTestOpposite hp).map f.op
  change IsIso g.op ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let : IsIso g.op := h
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 (isIso_of_op g)
  · let : IsIso g := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h
    exact isIso_op g

private theorem markedKanTest_inverts {X : SSet.{u}} {p : X ⟶ point} (hp : IsCartesianFibration p) :
    absoluteCartesianEquivalences.IsInvertedBy (markedKanTest hp) := by
  intro M N f hf
  exact (isIso_markedKanTest_iff hp f).2
    ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 hf p hp)

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)

/-- Restriction along a component-essentially-surjective label functor
reflects the original objectwise marked weak equivalences. -/
theorem projectiveWeakEquivalences_of_restrict_of_componentsEssSurj
    (hi : (componentFunctor i).EssSurj)
    {F G : MarkedSimplicialPresheafDiagram D} (f : F ⟶ G)
    (hf : projectiveWeakEquivalences B ((restrict i).map f)) :
    projectiveWeakEquivalences D f := by
  intro d
  let C := componentFunctor i
  let : C.EssSurj := hi
  let b : B := C.objPreimage (of d)
  let e : of.{u} (i.obj b) ≅ of.{u} d := C.objObjPreimageIso (of d)
  let r := restrictionEvaluationIso i b
  have hb : absoluteCartesianEquivalences (component f (i.obj b)) :=
    (iff_of_square absoluteCartesianEquivalences (absolute_mem_of_iso (r.hom.app F))
      (absolute_mem_of_iso (r.hom.app G)) (r.hom.naturality f)).1 (hf b)
  change IsCartesianEquivalence (overPointFunctor.map (component f d))
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro X p hp
  let L := markedKanTest hp
  let hL := markedKanTest_inverts hp
  let t := componentValueNatTrans L hL f
  let : IsIso (L.map (component f (i.obj b))) := hL _ hb
  let : IsIso (t.app (of (i.obj b))) := by
    change IsIso (L.map (component f (i.obj b))).op
    infer_instance
  let l := (componentValueFunctor G L hL).map e.hom
  let r' := (componentValueFunctor F L hL).map e.hom
  have w : l ≫ t.app (of d) = t.app (of (i.obj b)) ≫ r' := t.naturality e.hom
  let : IsIso l := Functor.map_isIso _ _
  let : IsIso r' := Functor.map_isIso _ _
  have hcomp : IsIso (t.app (of (i.obj b)) ≫ r') := inferInstance
  let : IsIso (l ≫ t.app (of d)) := w.symm ▸ hcomp
  let : IsIso (t.app (of d)) := IsIso.of_isIso_comp_left l _
  have htd : IsIso ((L.map (component f d)).op) :=
    (show IsIso (t.app (of d)) from inferInstance)
  let : IsIso ((L.map (component f d)).op) := htd
  exact (isIso_markedKanTest_iff hp _).1 (isIso_of_op (L.map (component f d)))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
