module

import HigherToposTheory.Chapter5.CollageAdjunctionComparison
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.GroupTheory.Perm.Basic

open CategoryTheory Functor HigherToposTheory.CollageComparison

namespace HigherToposTheory.CollageComparison.Examples.Moving

private abbrev G := Multiplicative ℤ
private abbrev C := SingleObj G
private abbrev point : C := SingleObj.star G

private def shift (z : ℤ) : (𝟭 C) ⟶ (𝟭 C) where
  app _ := Multiplicative.ofAdd z
  naturality _ _ φ := by
    change (Multiplicative.ofAdd z : G) * (show G from φ) =
      (show G from φ) * (Multiplicative.ofAdd z : G)
    exact mul_comm _ _

private def shiftIso (z : ℤ) : (𝟭 C) ≅ (𝟭 C) where
  hom := shift z
  inv := shift (-z)
  hom_inv_id := by
    apply NatTrans.ext
    funext x
    change -z + z = 0
    exact neg_add_cancel z
  inv_hom_id := by
    apply NatTrans.ext
    funext x
    change z + -z = 0
    exact add_neg_cancel z

private def sigma : (𝟭 C ⋙ 𝟭 C) ≅ (𝟭 C ⋙ 𝟭 C) := shiftIso 2
private def tau : (𝟭 C ⋙ 𝟭 C) ≅ (𝟭 C) := shiftIso 5

private def cmpLeft : (𝟭 C ⋙ 𝟭 C) ⟶ (𝟭 C ⋙ 𝟭 C) :=
  leftTrans (s := 𝟭 C) (t := 𝟭 C) (f := 𝟭 C) (k := 𝟭 C) (m := 𝟭 C)
    (L := 𝟭 C) (Ψ := 𝟭 C) sigma tau (shift 3)

private def transposeAt (x : C) : x ⟶ x :=
  rightTransposed (s := 𝟭 C) (t := 𝟭 C) (g := 𝟭 C) (k := 𝟭 C) (m := 𝟭 C)
    (L := 𝟭 C) (Ψ := 𝟭 C) sigma tau (shift 7) x

theorem distinct_comparison_components :
    cmpLeft.app point = (Multiplicative.ofAdd (10 : ℤ) : G) ∧
    transposeAt point = (Multiplicative.ofAdd (14 : ℤ) : G) ∧
    transposeAt point ≠ 𝟙 point := by
  refine ⟨rfl, rfl, ?_⟩
  change (14 : ℤ) ≠ 0
  decide

theorem moving_left_square :
    (shift 11).app point ≫ cmpLeft.app point =
      cmpLeft.app point ≫ (shift 11).app point ∧
    (shift 11).app point ≫ cmpLeft.app point = (Multiplicative.ofAdd (21 : ℤ) : G) := by
  exact ⟨cmpLeft.naturality ((shift 11).app point), rfl⟩

theorem moving_transpose_square :
    (shift 11).app point ≫ transposeAt point =
      transposeAt point ≫ (shift 11).app point ∧
    (shift 11).app point ≫ transposeAt point = (Multiplicative.ofAdd (25 : ℤ) : G) := by
  refine ⟨?_, rfl⟩
  exact rightTransposed_naturality (s := 𝟭 C) (t := 𝟭 C) (g := 𝟭 C)
    (k := 𝟭 C) (m := 𝟭 C) (L := 𝟭 C) (Ψ := 𝟭 C) sigma tau (shift 7)
    ((shift 11).app point)

private abbrev N := Equiv.Perm (Fin 3)
private abbrev D := SingleObj N
private abbrev vertex : D := SingleObj.star N
private abbrev a : N := Equiv.swap 0 1
private abbrev b : N := Equiv.swap 1 2
private abbrev arrowA : vertex ⟶ vertex := a
private abbrev arrowB : vertex ⟶ vertex := b

private def probe : Discrete (Fin 1) ⥤ D := (Functor.const _).obj vertex

private instance : probe.EssSurj where
  mem_essImage _x := ⟨⟨0⟩, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩

theorem probe_not_full : ¬ probe.Full := by
  intro h
  let : probe.Full := h
  obtain ⟨_, hφ⟩ := probe.map_surjective
    (X := (⟨0⟩ : Discrete (Fin 1))) (Y := (⟨0⟩ : Discrete (Fin 1))) a
  change (1 : N) = a at hφ
  have hv := congrArg (fun e : N => e 0) hφ
  exact (by decide : (1 : N) 0 ≠ a 0) hv

theorem noncommuting_iso_probes :
    @IsIso D _ vertex vertex arrowA ∧ @IsIso D _ vertex vertex arrowB ∧
      arrowA ≫ arrowB ≠ arrowB ≫ arrowA := by
  refine ⟨isIso_of_bijective_precomp (k := probe) (X := vertex) (Y := vertex) arrowA ?_,
    isIso_of_bijective_postcomp (k := probe) (X := vertex) (Y := vertex) arrowB ?_, ?_⟩
  · intro x
    exact Group.mulRight_bijective a
  · intro x
    exact Group.mulLeft_bijective b
  · intro h
    have hv := congrArg (fun e : N => e 0) h
    change b (a 0) = a (b 0) at hv
    exact (by decide : b (a 0) ≠ a (b 0)) hv

end HigherToposTheory.CollageComparison.Examples.Moving
