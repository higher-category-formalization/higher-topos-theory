module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.EdgeParameter
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open AugmentedSimplexCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{u} := Δ[1]

private abbrev sourceConstant : I.{u} ⟶ I.{u}.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm 0))

private abbrev targetConstant : I.{u} ⟶ I.{u} :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1)

private def ordinal {d : SimplexCategory} (x : (T I.{u}).obj (op d)) :
    tensorObjOf d d ⟶ ⦋1⦌ :=
  stdSimplex.objEquiv (SSet.opObjEquiv x)

private theorem src_block {d : SimplexCategory} (x : (T I.{u}).obj (op d)) :
    stdSimplex.objEquiv (SSet.opObjEquiv ((src I).app (op d) x)) = inl' d d ≫ ordinal x :=
  rfl

private theorem tgt_block {d : SimplexCategory} (x : (T I.{u}).obj (op d)) :
    stdSimplex.objEquiv ((tgt I).app (op d) x) = inr' d d ≫ ordinal x :=
  rfl

private theorem ext_endpoints {d : SimplexCategory} {x y : (T I.{u}).obj (op d)}
    (hs : (src I).app (op d) x = (src I).app (op d) y)
    (ht : (tgt I).app (op d) x = (tgt I).app (op d) y) : x = y := by
  apply SSet.opObjEquiv.injective
  apply stdSimplex.objEquiv.injective
  exact tensorObj_hom_ext (x := .of d) (y := .of d) (z := .of ⦋1⦌)
    (ordinal x) (ordinal y) ((src_block x).symm.trans ((congrArg
      (fun t ↦ stdSimplex.objEquiv (SSet.opObjEquiv t)) hs).trans (src_block y)))
    ((tgt_block x).symm.trans ((congrArg stdSimplex.objEquiv ht).trans (tgt_block y)))

private theorem sourceConstant_app {d : SimplexCategory} (x : I.{u}.obj (op d)) :
    stdSimplex.objEquiv (SSet.opObjEquiv (sourceConstant.app (op d) x)) =
      SimplexCategory.const d ⦋1⦌ 0 := by
  rfl

private theorem targetConstant_app {d : SimplexCategory} (x : I.{u}.obj (op d)) :
    stdSimplex.objEquiv (targetConstant.app (op d) x) = SimplexCategory.const d ⦋1⦌ 1 := by
  rfl

private theorem block_alternative {d : SimplexCategory} (a : tensorObjOf d d ⟶ ⦋1⦌) :
    inl' d d ≫ a = SimplexCategory.const d ⦋1⦌ 0 ∨
      inr' d d ≫ a = SimplexCategory.const d ⦋1⦌ 1 := by
  classical
  by_cases hl : ∀ i, a.toOrderHom ((inl' d d).toOrderHom i) = 0
  · left
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val (hl i)
  · right
    obtain ⟨i, hi⟩ := not_forall.mp hl
    have hi' : a.toOrderHom ((inl' d d).toOrderHom i) = 1 := by
      apply Fin.ext
      change (a.toOrderHom ((inl' d d).toOrderHom i)).val = 1
      have hne : (a.toOrderHom ((inl' d d).toOrderHom i)).val ≠ 0 := by
        intro hz
        exact hi (Fin.ext hz)
      have hlt : (a.toOrderHom ((inl' d d).toOrderHom i)).val < 2 :=
        (a.toOrderHom ((inl' d d).toOrderHom i)).isLt
      omega
    apply SimplexCategory.Hom.ext
    ext j
    have hj := a.toOrderHom.monotone (show (inl' d d).toOrderHom i ≤
        (inr' d d).toOrderHom j by
      rw [inl'_eval, inr'_eval]
      change i.val ≤ d.len + 1 + j.val
      omega)
    rw [hi'] at hj
    exact congrArg Fin.val (le_antisymm (Fin.le_last _) hj)

private theorem legs_cover {d : SimplexCategory} (x : (T I.{u}).obj (op d)) :
    x ∈ Set.range (fromFirstIdentity.app (op d)) ∨
      x ∈ Set.range (fromSecondIdentity.app (op d)) := by
  rcases block_alternative (ordinal x) with h | h
  · left
    let z := (tgt I).app (op d) x
    refine ⟨z, ext_endpoints ?_ ?_⟩
    · apply SSet.opObjEquiv.injective
      apply stdSimplex.objEquiv.injective
      rw [src_block x, h]
      exact (congrArg (fun q ↦ stdSimplex.objEquiv (SSet.opObjEquiv (q.app _ z)))
        fromFirstIdentity_projects.1).trans (sourceConstant_app z)
    · exact congrArg (fun q : I ⟶ I ↦ q.app _ z) fromFirstIdentity_projects.2
  · right
    let z := (stdSimplex.opIso ⦋1⦌).hom.app (op d) ((src I).app (op d) x)
    refine ⟨z, ext_endpoints ?_ ?_⟩
    · refine (congrArg (fun q : I ⟶ I.op ↦ q.app _ z) fromSecondIdentity_projects.1).trans ?_
      dsimp [z]
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
        ConcreteCategory.id_apply] using congrArg (fun q : I.op ⟶ I.op ↦
          q.app (op d) ((src I).app (op d) x)) (stdSimplex.opIso ⦋1⦌).hom_inv_id
    · apply stdSimplex.objEquiv.injective
      rw [tgt_block x, h]
      exact (congrArg (fun q : I ⟶ I ↦ stdSimplex.objEquiv (q.app _ z))
        fromSecondIdentity_projects.2).trans (targetConstant_app z)

private instance firstMono : Mono (fromFirstIdentity.{u}) :=
  mono_of_mono_fac fromFirstIdentity_projects.2

private instance secondMono : Mono (fromSecondIdentity.{u}) :=
  mono_of_mono_fac fromSecondIdentity_projects.1

private abbrev lastVertex : (Δ[0] : SSet.{u}) ⟶ I := stdSimplex.δ (0 : Fin 2)

private theorem legs_inf : Subcomplex.range fromFirstIdentity.{u} ⊓
    Subcomplex.range fromSecondIdentity.{u} =
    Subcomplex.range (lastVertex ≫ fromFirstIdentity.{u}) := by
  ext ⟨d⟩ x
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let p := stdSimplex.isTerminalObj₀.from I |>.app (op d) a
    refine ⟨p, ?_⟩
    have ht : (tgt I).app (op d) x = targetConstant.app (op d) b :=
      (congrArg ((tgt I).app (op d)) hb.symm).trans
        (congrArg (fun q : I ⟶ I ↦ q.app (op d) b) fromSecondIdentity_projects.2)
    have hta : (tgt I).app (op d) x = a :=
      (congrArg ((tgt I).app (op d)) ha.symm).trans
        (congrArg (fun q : I ⟶ I ↦ q.app (op d) a) fromFirstIdentity_projects.2)
    have h : lastVertex.app (op d) p = a := by
      rw [← hta, ht]
      apply stdSimplex.objEquiv.injective
      rw [targetConstant_app]
      rfl
    exact (congrArg (fromFirstIdentity.app (op d)) h).trans ha
  · rintro ⟨p, rfl⟩
    refine ⟨⟨lastVertex.app _ p, rfl⟩, ⟨lastVertex.app _ p, ?_⟩⟩
    exact congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ T I ↦ q.app (op d) p)
      legs_agree_at_long_edge.symm

theorem twistedInterval_isPushout :
    IsPushout lastVertex.{u} lastVertex fromFirstIdentity fromSecondIdentity := by
  let R := Subcomplex.range (lastVertex ≫ fromFirstIdentity.{u})
  let A := Subcomplex.range fromFirstIdentity.{u}
  let B := Subcomplex.range fromSecondIdentity.{u}
  have hsup : A ⊔ B = ⊤ := by
    ext ⟨d⟩ x
    exact ⟨fun _ ↦ trivial, fun _ ↦ legs_cover x⟩
  let P : Subcomplex.BicartSq R A B ⊤ := ⟨hsup, legs_inf⟩
  refine P.isPushout.of_iso' (asIso (Subcomplex.toRange (lastVertex ≫ fromFirstIdentity.{u})))
    (asIso (Subcomplex.toRange fromFirstIdentity.{u}))
    (asIso (Subcomplex.toRange fromSecondIdentity.{u}))
    (asIso ((⊤ : (T I.{u}).Subcomplex).ι)).symm ?_ ?_ ?_ ?_
  · apply (cancel_mono A.ι).1
    simp [A, R, Category.assoc]
  · apply (cancel_mono B.ι).1
    simpa [B, R, Category.assoc] using legs_agree_at_long_edge
  · apply (cancel_mono ((⊤ : (T I.{u}).Subcomplex).ι)).1
    simp [A, Category.assoc]
  · apply (cancel_mono ((⊤ : (T I.{u}).Subcomplex).ι)).1
    simp [B, Category.assoc]

end

end HigherToposTheory.AdjointFunctorCategories
