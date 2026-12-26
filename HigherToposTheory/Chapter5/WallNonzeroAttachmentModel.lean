module

public import HigherToposTheory.Chapter5.WallNonzeroAttachmentChainCone
public import HigherToposTheory.Chapter5.WallRelativeConeTerms
public import HigherToposTheory.Chapter5.WallRelativeConeTransport
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Single
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite free models for Wall attachments

Attaching finitely many cells in degree `m + 1` uses a finite free module in degree
`m` as the source of the chain-level attaching map. This is an algebraic step in
[Wall's finiteness argument, §3, pp. 65–66](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/findom1.pdf#page=11),
cited in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory

universe u v

/-- Attaching a finite free stalk in degree `m` to a finite free complex that is zero
from degree `N` gives a finite free cone that is zero from degree `max (m + 2) N`. -/
theorem homotopyCofiber_single_finiteFreeTerms_of_bound
    {R : Type u} [Ring R] {F : ModuleCat.{v} R} [Module.Finite R F] [Module.Free R F]
    {P : ChainComplex (ModuleCat.{v} R) ℕ} {m N : ℕ}
    (a : (single _ (ComplexShape.down ℕ) m).obj F ⟶ P)
    (hPFin : ∀ n, Module.Finite R (P.X n))
    (hPFree : ∀ n, Module.Free R (P.X n))
    (hPBound : ∀ n ≥ N, Subsingleton (P.X n)) :
    (∀ n, Module.Finite R ((homotopyCofiber a).X n)) ∧
      (∀ n, Module.Free R ((homotopyCofiber a).X n)) ∧
      (∀ n ≥ max (m + 2) N, Subsingleton ((homotopyCofiber a).X n)) := by
  let S := (single (ModuleCat.{v} R) (ComplexShape.down ℕ) m).obj F
  have hSZero (n : ℕ) (hn : n ≠ m) : Subsingleton (S.X n) :=
    ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ m F n hn)
  have hSTerms (n : ℕ) : Module.Finite R (S.X n) ∧ Module.Free R (S.X n) := by
    by_cases hn : n = m
    · subst n
      let e := (singleObjXSelf (ComplexShape.down ℕ) m F).toLinearEquiv.symm
      exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
    · let := hSZero n hn
      exact ⟨inferInstance, inferInstance⟩
  have hSProj (n : ℕ) : Module.Projective R (S.X n) := by
    let := (hSTerms n).2
    infer_instance
  have hPProj (n : ℕ) : Module.Projective R (P.X n) := by
    let := hPFree n
    infer_instance
  obtain ⟨hFin, _, hBound⟩ :=
    homotopyCofiber_finiteProjectiveTerms a (m + 1) N (fun n => (hSTerms n).1)
      hSProj (fun n hn => hSZero n (by omega)) hPFin hPProj hPBound
  refine ⟨hFin, ?_, hBound⟩
  intro n
  cases n with
  | zero =>
      let e : (homotopyCofiber a).X 0 ≅ P.X 0 :=
        homotopyCofiber.XIso a 0 (by simp [ComplexShape.down, ComplexShape.down'])
      let := hPFree 0
      exact Module.Free.of_equiv e.toLinearEquiv.symm
  | succ n =>
      let e : (homotopyCofiber a).X (n + 1) ≅ ModuleCat.of R (S.X n × P.X (n + 1)) :=
        homotopyCofiber.XIsoBiprod a (n + 1) n rfl ≪≫
          ModuleCat.biprodIsoProd (S.X n) (P.X (n + 1))
      let := (hSTerms n).2
      let := hPFree (n + 1)
      exact Module.Free.of_equiv e.toLinearEquiv.symm

/-- Attaching a finite free stalk in degree `m` to a finite free complex supported through
`m` gives a cone with finite free terms supported through `m + 1`. -/
theorem homotopyCofiber_single_finiteFreeTerms
    {R : Type u} [Ring R] {F : ModuleCat.{v} R} [Module.Finite R F] [Module.Free R F]
    {P : ChainComplex (ModuleCat.{v} R) ℕ} {m : ℕ}
    (a : (single _ (ComplexShape.down ℕ) m).obj F ⟶ P)
    (hPFin : ∀ n, Module.Finite R (P.X n))
    (hPFree : ∀ n, Module.Free R (P.X n))
    (hPBound : ∀ n ≥ m + 1, Subsingleton (P.X n)) :
    (∀ n, Module.Finite R ((homotopyCofiber a).X n)) ∧
      (∀ n, Module.Free R ((homotopyCofiber a).X n)) ∧
      (∀ n ≥ m + 2, Subsingleton ((homotopyCofiber a).X n)) := by
  simpa only [max_eq_left (show m + 1 ≤ m + 2 by omega)] using
    homotopyCofiber_single_finiteFreeTerms_of_bound a hPFin hPFree hPBound

/-- Given a chain presentation of the new stage by the actual attaching map `a`, transport
that presentation along a finite free model of the old stage. The forward equivalence
strictly carries the given old-stage inclusion to the model's cone inclusion via `e.hom`. -/
theorem exists_wallAttachment_finiteFreeModel
    {R : Type u} [Ring R] {F : ModuleCat.{v} R} [Module.Finite R F] [Module.Free R F]
    {Old New P : ChainComplex (ModuleCat.{v} R) ℕ} {m : ℕ}
    (a : (single _ (ComplexShape.down ℕ) m).obj F ⟶ Old) (i : Old ⟶ New)
    (p : homotopyCofiber a ≅ New) (hi : homotopyCofiber.inr a ≫ p.hom = i)
    (e : HomotopyEquiv Old P)
    (hPFin : ∀ n, Module.Finite R (P.X n))
    (hPFree : ∀ n, Module.Free R (P.X n))
    (hPBound : ∀ n ≥ m + 1, Subsingleton (P.X n)) :
    let Q := homotopyCofiber (a ≫ e.hom)
    ∃ E : HomotopyEquiv New Q,
      E.hom = p.inv ≫ wallRelativeConeMap a e.hom ∧
      i ≫ E.hom = e.hom ≫ homotopyCofiber.inr (a ≫ e.hom) ∧
      (∀ n, Module.Finite R (Q.X n)) ∧
      (∀ n, Module.Free R (Q.X n)) ∧
      (∀ n ≥ m + 2, Subsingleton (Q.X n)) := by
  let E := (HomotopyEquiv.ofIso p.symm).trans (wallRelativeConeHomotopyEquiv a e)
  have hE : E.hom = p.inv ≫ wallRelativeConeMap a e.hom := by
    change p.inv ≫ (wallRelativeConeHomotopyEquiv a e).hom = _
    rw [wallRelativeConeHomotopyEquiv_hom]
  refine ⟨E, hE, ?_, homotopyCofiber_single_finiteFreeTerms (a ≫ e.hom) hPFin hPFree hPBound⟩
  calc
    i ≫ E.hom = homotopyCofiber.inr a ≫ wallRelativeConeMap a e.hom := by
      rw [hE, ← hi, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := inr_wallRelativeConeMap a e.hom

open WallStalkAttachment in
/-- A short exact attachment with a finite free stalk quotient has a finite free model
through degree `m + 1`. The comparison preserves the old-stage inclusion along `e.hom`. -/
theorem wallAttachmentModelFromShortExact
    {R : Type u} [Ring R] {F : ModuleCat.{v} R} [Module.Finite R F] [Module.Free R F]
    {S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℕ)} {m : ℕ}
    (hS : S.ShortExact) (q : S.X₃ ≅ stalk F (m + 1))
    {P : ChainComplex (ModuleCat.{v} R) ℕ} (e : HomotopyEquiv S.X₁ P)
    (hFin : ∀ n, Module.Finite R (P.X n))
    (hFree : ∀ n, Module.Free R (P.X n))
    (hBound : ∀ n ≥ m + 1, Subsingleton (P.X n)) :
    let s := sectionHom hS q
    let a := boundary hS q s
    let p := coneIso hS q s (sectionHom_comp_g hS q)
    let Q := homotopyCofiber (a ≫ e.hom)
    ∃ E : HomotopyEquiv S.X₂ Q,
      E.hom = p.inv ≫ wallRelativeConeMap a e.hom ∧
      S.f ≫ E.hom = e.hom ≫ homotopyCofiber.inr (a ≫ e.hom) ∧
      (∀ n, Module.Finite R (Q.X n)) ∧
      (∀ n, Module.Free R (Q.X n)) ∧
      (∀ n ≥ m + 2, Subsingleton (Q.X n)) :=
  exists_wallAttachment_finiteFreeModel (boundary hS q (sectionHom hS q)) S.f
    (coneIso hS q (sectionHom hS q) (sectionHom_comp_g hS q))
    (inr_coneIso_hom hS q (sectionHom hS q) (sectionHom_comp_g hS q))
    e hFin hFree hBound

end HigherToposTheory
