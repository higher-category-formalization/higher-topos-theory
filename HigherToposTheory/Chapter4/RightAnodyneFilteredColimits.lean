module

public import HigherToposTheory.Chapter4.Cofinality

import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter2.ContravariantModelStructure
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Filtered colimits of right anodyne maps

[HTT Corollary 4.1.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=248),
April 2017, printed p. 230.

Both endpoints of each right horn inclusion are finitely presentable. We apply HTT
Proposition A.1.2.5 at `ℵ₀` to preserve filtered colimits of the functorial factorization.
On a right anodyne input the right factor is a cofinal right fibration, hence a trivial
Kan fibration by Corollary 4.1.1.11. Trivial Kan fibrations and monomorphisms are stable
under filtered colimits. Proposition 4.1.1.3 identifies the resulting cofinal monomorphism
as right anodyne.
-/

open CategoryTheory Limits

universe u

namespace HigherToposTheory

open MorphismProperty SSet
open scoped Simplicial

attribute [local instance] Cardinal.fact_isRegular_aleph0

private def rightHorns : MorphismProperty SSet.{u} :=
  .ofHoms (fun i : Σ n : ℕ, {j : Fin (n + 2) // 0 < j} ↦ (horn (i.1 + 1) i.2.val).ι)

private theorem rightHorns_rlp {X Y : SSet.{u}} (f : X ⟶ Y) :
    rightHorns.rlp f ↔ IsRightFibration f := by
  constructor
  · intro h n i hi
    exact h _ ⟨(⟨n, ⟨i, hi⟩⟩ : Σ m : ℕ, {j : Fin (m + 2) // 0 < j})⟩
  · intro h
    rintro _ _ _ ⟨⟨n, i, hi⟩⟩
    exact h n i hi

private instance : IsSmall.{u} rightHorns.{u} := isSmall_ofHoms _

private theorem rightHornEndpoints (a : rightHorns.{u}.toSet) :
    IsFinitelyPresentable.{u} a.val.left ∧ IsFinitelyPresentable.{u} a.val.right := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change rightHorns f at hf
  obtain ⟨⟨n, i, hi⟩⟩ := hf
  exact ⟨inferInstanceAs (IsFinitelyPresentable.{u} (Λ[n + 1, i] : SSet.{u})),
    inferInstanceAs (IsFinitelyPresentable.{u} (Δ[n + 1] : SSet.{u}))⟩

private noncomputable abbrev rightHornFactorization :=
  smallObjectFactorization rightHorns.{u} Cardinal.aleph0.{u} (fun a ↦ (rightHornEndpoints a).1)

private theorem rightHornFactorization_left (a : Arrow SSet.{u}) :
    IsRightAnodyne (rightHornFactorization.i.app a) := by
  intro X Y p hp
  exact weakSaturation_le_llp_rlp rightHorns _ (rightHornFactorization.hi a) p
    ((rightHorns_rlp p).2 hp)

private noncomputable def rightFactor : Arrow SSet.{u} ⥤ Arrow SSet.{u} where
  obj a := Arrow.mk (rightHornFactorization.p.app a)
  map m := Arrow.homMk (rightHornFactorization.Z.map m) m.right
    (rightHornFactorization.p.naturality m)
  map_id a := Arrow.hom_ext _ _ (rightHornFactorization.Z.map_id a) rfl
  map_comp m n := Arrow.hom_ext _ _ (rightHornFactorization.Z.map_comp m n) rfl

-- The source and target of the right edge are evaluations 1 and 2 of the same diagram.
private instance {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J rightFactor.{u} where
  preservesColimit := by
    let : IsCardinalFiltered J Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    let : (factorizationDiagram rightHornFactorization.{u}).IsCardinalAccessible
        Cardinal.aleph0.{u} :=
      isCardinalAccessible_smallObjectFactorizationFunctor _ _ _ (fun a ↦ (rightHornEndpoints a).2)
    let : PreservesColimitsOfShape J (factorizationDiagram rightHornFactorization.{u}) :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible _ Cardinal.aleph0.{u} J
    intro D
    refine ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩
    · exact isColimitOfPreserves (factorizationDiagram rightHornFactorization.{u} ⋙
        (evaluation _ _).obj (1 : Fin 3)) hc
    · change IsColimit (Arrow.rightFunc.mapCocone c)
      exact isColimitOfPreserves (Arrow.rightFunc : Arrow SSet.{u} ⥤ SSet.{u}) hc

private theorem trivialKanFibrations_of_arrowColimit {J : Type u} [SmallCategory J]
    [IsFiltered J] {D : J ⥤ Arrow SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, trivialKanFibrations (D.obj j).hom) : trivialKanFibrations c.pt.hom := by
  -- The chosen colimit of the component maps presents the specified arrow colimit.
  let f := Functor.whiskerLeft D Arrow.leftToRight
  let hleft := isColimitOfPreserves Arrow.leftFunc hc
  let hright := isColimitOfPreserves Arrow.rightFunc hc
  let e₁ := colimit.isoColimitCocone ⟨Arrow.leftFunc.mapCocone c, hleft⟩
  let e₂ := colimit.isoColimitCocone ⟨Arrow.rightFunc.mapCocone c, hright⟩
  have w : e₁.hom ≫ c.pt.hom = colimMap f ≫ e₂.hom := by
    apply colimit.hom_ext
    intro j
    simp only [e₁, e₂, colimit.isoColimitCocone_ι_hom_assoc, ι_colimMap_assoc,
      colimit.isoColimitCocone_ι_hom]
    exact (c.ι.app j).w
  change SSet.modelCategoryQuillen.I.rlp c.pt.hom
  rw [← SSet.rlp_monomorphisms]
  have H : ∀ j, (monomorphisms SSet.{u}).rlp (f.app j) := fun j ↦ by
    rw [SSet.rlp_monomorphisms]
    exact h j
  exact ((monomorphisms SSet.{u}).rlp.arrow_iso_iff
    (Arrow.isoMk (f := Arrow.mk (colimMap f)) (g := c.pt) e₁ e₂ w)).1
    (SSet.rlp_monomorphisms_colimitMap_of_filtered f H)

/-- [HTT Corollary 4.1.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=248).
The colimit of a filtered diagram of right anodyne arrows of simplicial sets is right anodyne. -/
public theorem isRightAnodyne_of_isColimit_of_filtered {J : Type u} [SmallCategory J]
    [IsFiltered J] {D : J ⥤ Arrow SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, IsRightAnodyne (D.obj j).hom) : IsRightAnodyne c.pt.hom := by
  have ht : trivialKanFibrations (rightHornFactorization.p.app c.pt) := by
    apply trivialKanFibrations_of_arrowColimit (isColimitOfPreserves rightFactor hc)
    intro j
    have hl := rightHornFactorization_left (D.obj j)
    have hr := (rightHorns_rlp _).1 (rightHornFactorization.hp (D.obj j))
    apply (isCofinal_iff_trivialKanFibrations_of_isRightFibration hr).1
    apply (isCofinal_comp_iff_of_isRightAnodyne hl _).1
    rw [rightHornFactorization.fac_app]
    exact isCofinal_of_isRightAnodyne (h j)
  have hmono : Mono c.pt.hom :=
    IsStableUnderColimitsOfShape.condition (W := monomorphisms SSet.{u})
      (D ⋙ Arrow.leftFunc) (D ⋙ Arrow.rightFunc) _ _
      (isColimitOfPreserves Arrow.leftFunc hc) (isColimitOfPreserves Arrow.rightFunc hc)
      (Functor.whiskerLeft D Arrow.leftToRight) (fun j ↦ mono_of_isRightAnodyne (h j))
      c.pt.hom (fun j ↦ (c.ι.app j).w)
  refine (isCofinal_iff_isRightAnodyne_of_mono c.pt.hom).1 ?_
  have hl := rightHornFactorization_left c.pt
  rw [← rightHornFactorization.fac_app (f := c.pt)]
  exact (isCofinal_comp_iff_of_isRightAnodyne hl _).2 (isCofinal_of_trivialKanFibrations ht)

/-- The chosen colimit arrow of a filtered diagram of right anodyne arrows is right anodyne. -/
public theorem isRightAnodyne_colimit_of_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Arrow SSet.{u}) (h : ∀ j, IsRightAnodyne (D.obj j).hom) :
    IsRightAnodyne (colimit D).hom :=
  isRightAnodyne_of_isColimit_of_filtered (colimit.isColimit D) h

end HigherToposTheory
