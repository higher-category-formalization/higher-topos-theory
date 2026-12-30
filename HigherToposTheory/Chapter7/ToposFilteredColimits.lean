module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.TruncatedPresheafColimits
public import HigherToposTheory.Chapter7.FilteredColimitsOfLocalizations
public import HigherToposTheory.Chapter7.FunctorFilteredColimits
public import HigherToposTheory.Chapter7.SmallColimitsLeftExact

import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter7.FilteredColimitsOfLocalizations
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.KappaLeftExact
import LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Filtered colimits in an ∞-topos are left exact

[HTT Example 7.3.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=788),
April 9, 2017, printed p. 770. An ∞-topos `X` is a left exact localization of
presheaves `𝒫(C)` on a small quasicategory `C`. Presheaves have finite limits,
and the argument of Example 7.3.4.6 carries a left exact colimit functor of a
small filtered shape on `𝒫(C)` to one on `X`.

* `IsInfinityTopos.leftExactColimit_of_presheaves`: for one shape `I`, a left
  exact colimit functor of shape `I` on the presheaves of the presentation
  gives one on `X`.
* `IsInfinityTopos.hasLeftExactFilteredColimits_of_presheaves`: the
  statement for all small filtered shapes, given left exact filtered colimits
  in presheaves.
* `FunctorFilteredColimits.LeftExactColimit.nonempty_ulift`: a left exact
  colimit functor survives enlarging the simplicial universe, for any shape
  isomorphic to the lifted one.
* `PresheafAmbient.hasLeftExactFilteredColimits_presheaves`: filtered colimits
  of presheaves are left exact (Examples 7.3.4.4 and 7.3.4.5) in every ambient
  universe `max (u + 1) v`.
* `IsInfinityTopos.hasLeftExactFilteredColimits`: Example 7.3.4.7 for an
  ∞-topos `X` with `IsInfinityTopos.{u, v} X`, for every `v`. The variant
  `_self` records the case `v = u` directly.
* `IsInfinityTopos.filteredColimitsAreLeftExact`: the same in the form of
  Definition 7.3.4.2, for every colimit functor of a small filtered shape.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v a b

namespace HigherToposTheory

open FunctorFilteredColimits

/-- In an ∞-topos with presentation `L : 𝒫(C) ⟶ X`, a left exact colimit functor of shape `I` on
presheaves gives a left exact colimit functor of shape `I` on `X`. -/
theorem IsInfinityTopos.leftExactColimit_of_presheaves {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (I : SSet.{max (u + 1) v})
    (hP : ∀ (C : SSet.{u}) [C.Quasicategory],
      Nonempty (LeftExactColimit I (PresheafAmbient.presheaves.{u, v} C))) :
    Nonempty (LeftExactColimit I X) := by
  obtain ⟨C, _, L, R, adj, hR, hL, -⟩ := hX
  obtain ⟨M, -, -⟩ := id adj
  let := M.sourceQuasicategory
  let := M.targetQuasicategory
  obtain ⟨N⟩ := hP C
  obtain ⟨t, ht, hLex, -⟩ := IsQuasicategoryLeftAdjoint.leftExactColimitSection_of_reflective
    adj hR hL (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C)
    N.chooseCone N.restrict_chooseCone N.leftExact
  exact ⟨⟨t, ht, hLex⟩⟩

/-- **HTT Example 7.3.4.7, reduction to presheaves.** If small filtered colimits of presheaves
are left exact, then small filtered colimits in every ∞-topos are left exact. -/
theorem IsInfinityTopos.hasLeftExactFilteredColimits_of_presheaves {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X)
    (hP : ∀ (C : SSet.{u}) [C.Quasicategory],
      HasLeftExactFilteredColimits.{max (u + 1) v, u} (PresheafAmbient.presheaves.{u, v} C)) :
    HasLeftExactFilteredColimits.{max (u + 1) v, u} X := fun I _ hI ↦
  hX.leftExactColimit_of_presheaves I fun C _ ↦ hP C I hI

/-- A left exact colimit functor of shape `I` transports along an isomorphism of quasicategories
with finite limits. -/
theorem FunctorFilteredColimits.LeftExactColimit.nonempty_of_iso {I C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (hD : AdmitsFiniteColimits D.op) (M : LeftExactColimit I C) :
    Nonempty (LeftExactColimit I D) := by
  have hcat : SimplicialMap.IsCategoricalEquivalence e.hom := .of_isIso e.hom
  have hcat' : SimplicialMap.IsCategoricalEquivalence e.inv := .of_isIso e.inv
  have adj : IsQuasicategoryLeftAdjoint e.hom e.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.hom_inv_id]; exact .refl _) (by rw [e.inv_hom_id]; exact .refl _)
  have adj' : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.inv_hom_id]; exact .refl _) (by rw [e.hom_inv_id]; exact .refl _)
  have hG : SimplicialMap.IsFullyFaithful e.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hcat').1
  have hG' : SimplicialMap.IsFullyFaithful e.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hcat).1
  have hC : AdmitsFiniteColimits C.op := adj'.admitsFiniteColimits_op_of_reflective hG'
    (isLeftExact_of_isCategoricalEquivalence hcat') hD
  obtain ⟨t, ht, hLex, -⟩ := adj.leftExactColimitSection_of_reflective hG
    (isLeftExact_of_isCategoricalEquivalence hcat) hC M.chooseCone M.restrict_chooseCone
    M.leftExact
  exact ⟨⟨t, ht, hLex⟩⟩

/-- The universe lift of a simplicial set in the universe `u + 1` to the universe
`max (u + 1) u` is isomorphic to it. -/
private def uliftFunctorSuccIso (X : SSet.{u + 1}) : (SSet.uliftFunctor.{u, u + 1}).obj X ≅ X :=
  NatIso.ofComponents (fun _ ↦ (Equiv.ulift.{u, u + 1}).toIso) (fun _ ↦ rfl)

/-- Filtered colimits of the printed presheaves are left exact
(HTT Examples 7.3.4.4 and 7.3.4.5). -/
theorem hasLeftExactFilteredColimits_printedPresheaves (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{u + 1, u} (printedPresheaves C) :=
  hasLeftExactFilteredColimits_functorCategory _ spaces.{u} admitsFiniteColimits_op_spaces
    hasLeftExactFilteredColimits_spaces

/-- **Filtered colimits of presheaves are left exact**, as in
`PresheafAmbient.hasLeftExactFilteredColimits_presheaves`, with `v = u`. -/
theorem PresheafAmbient.hasLeftExactFilteredColimits_presheaves_self (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{u + 1, u} (PresheafAmbient.presheaves.{u, u} C) := by
  intro I _ hI
  let P := printedPresheaves C
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P).2 inferInstance
  obtain ⟨M⟩ := hasLeftExactFilteredColimits_printedPresheaves C I hI
  exact M.nonempty_of_iso (uliftFunctorSuccIso P).symm
    (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, u} C)

/-- **HTT Example 7.3.4.7 for ∞-topoi**, as in `IsInfinityTopos.hasLeftExactFilteredColimits`,
with the universe parameter `v = u`. -/
theorem IsInfinityTopos.hasLeftExactFilteredColimits_self {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u} X) : HasLeftExactFilteredColimits.{u + 1, u} X :=
  hX.hasLeftExactFilteredColimits_of_presheaves fun C _ ↦
    PresheafAmbient.hasLeftExactFilteredColimits_presheaves_self C

/-! ### Change of the ambient universe -/

section UniverseLift

/-- Left exactness is preserved by enlarging the simplicial universe. -/
theorem isLeftExact_uliftFunctor_map {C D : SSet.{a}} {f : C ⟶ D} (hf : IsLeftExact f) :
    IsLeftExact ((SSet.uliftFunctor.{b, a}).map f) := by
  rw [IsLeftExact, isKappaLeftExact_iff_shared,
    LeanFormalizations.Quasicategories.isKappaLeftExact_iff_op_rightExact] at hf ⊢
  rw [← Cardinal.lift_aleph0.{b, a}]
  change LeanFormalizations.Quasicategories.IsKappaRightExact
    ((SSet.uliftFunctor.{b, a}).map (SSet.opFunctor.map f)) _
  rw [LeanFormalizations.Quasicategories.isKappaRightExact_ulift_iff,
    LeanFormalizations.Quasicategories.isKappaRightExact_lift_iff]
  exact hf

variable {J C : SSet.{a}} {I : SSet.{max a b}}

set_option backward.isDefEq.respectTransparency false in
/-- A left exact colimit functor of shape `J` gives one of any shape isomorphic to the lift of
`J`, on the lift of the target to a larger simplicial universe. -/
theorem FunctorFilteredColimits.LeftExactColimit.nonempty_ulift [C.Quasicategory]
    (L : LeftExactColimit J C) (e : (SSet.uliftFunctor.{b, a}).obj J ≅ I) :
    Nonempty (LeftExactColimit I ((SSet.uliftFunctor.{b, a}).obj C)) := by
  let U := SSet.uliftFunctor.{b, a}
  let : (U.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  let : (functorSimplicialSet J C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U.obj (functorSimplicialSet J C)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (functorSimplicialSet I (U.obj C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let s := L.chooseCone
  let Qs : simplicialJoin J Δ[0] ⊗ functorSimplicialSet J C ⟶ C :=
    uncurry (s ≫ (colimitDiagrams J C).ι)
  have hs : (simplicialJoinInl J Δ[0] ▷ functorSimplicialSet J C) ≫ Qs = (ihom.ev J).app C :=
    uncurry_section_base s L.restrict_chooseCone
  -- the exponential comparison of the universe lift
  obtain ⟨Φ, hΦi, hΦ⟩ : ∃ Φ : U.obj (functorSimplicialSet J C) ⟶
      functorSimplicialSet (U.obj J) (U.obj C), IsIso Φ ∧
      Functor.LaxMonoidal.μ U J (functorSimplicialSet J C) ≫ U.map ((ihom.ev J).app C) =
        uncurry Φ :=
    ⟨simplicialULiftExpComparison.{a, b} J C, isIso_simplicialULiftExpComparison J C,
      (uncurry_curry _).symm⟩
  have hpre : IsIso ((pre e.hom).app (U.obj C)) :=
    ⟨⟨(pre e.inv).app (U.obj C), by
      rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app], by
      rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]⟩⟩
  obtain ⟨Ψ, hΨi, hΨ⟩ : ∃ Ψ : functorSimplicialSet I (U.obj C) ⟶
      U.obj (functorSimplicialSet J C), IsIso Ψ ∧ Ψ ≫ Φ = (pre e.hom).app (U.obj C) :=
    ⟨(pre e.hom).app (U.obj C) ≫ inv Φ, inferInstance, by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  -- the lift of the cone
  obtain ⟨γ, hγ, hγp, hγc⟩ : ∃ γ : simplicialJoin I Δ[0] ⟶ U.obj (simplicialJoin J Δ[0]),
      simplicialJoinInl I Δ[0] ≫ γ = e.inv ≫ U.map (simplicialJoinInl J Δ[0]) ∧
      simplicialJoinInr I Δ[0] ≫ γ =
        (LeanFormalizations.Quasicategories.uliftStdIso.{a, b} ⦋0⦌).inv ≫
          U.map (simplicialJoinInr J Δ[0]) ∧
      ∀ {T : SSet.{a}} (c : simplicialJoin J Δ[0] ⟶ T),
        γ ≫ U.map c = simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫
          IndAmbient.liftCone.{a, b} (K := J) c := by
    refine ⟨simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫ IndAmbient.liftCone.{a, b}
      (K := J) (B := simplicialJoin J Δ[0]) (𝟙 _), ?_, ?_, ?_⟩
    · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      exact congrArg (e.inv ≫ ·)
        ((IndAmbient.liftCone_diagram _).trans (congrArg _ (Category.comp_id _)))
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      exact (IndAmbient.liftCone_point _).trans (congrArg (_ ≫ ·) (congrArg _ (Category.comp_id _)))
    · intro T c
      simp only [IndAmbient.liftCone, Category.assoc]
      rw [← Functor.map_comp]
      exact congrArg (fun f ↦ _ ≫ _ ≫ U.map f) (Category.id_comp c)
  let Q : simplicialJoin I Δ[0] ⊗ functorSimplicialSet I (U.obj C) ⟶ U.obj C :=
    (γ ⊗ₘ Ψ) ≫ Functor.LaxMonoidal.μ U _ _ ≫ U.map Qs
  have hbase : (simplicialJoinInl I Δ[0] ▷ functorSimplicialSet I (U.obj C)) ≫ Q =
      (ihom.ev I).app (U.obj C) := by
    simp only [Q]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hγ, Category.id_comp,
      ← Category.comp_id Ψ, ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp, hs, hΦ,
      tensorHom_def, Category.assoc, ← uncurry_natural_left, hΨ, uncurry_pre]
    exact (comp_whiskerRight_assoc e.inv e.hom _ _).symm.trans (by
      rw [e.inv_hom_id, id_whiskerRight, Category.id_comp])
  have hCol (v : (functorSimplicialSet I (U.obj C)) _⦋0⦌) :
      IsColimitDiagram (K := I) (lift (𝟙 _) (SSet.const v) ≫ Q) := by
    let w : (functorSimplicialSet J C) _⦋0⦌ := (Ψ.app (op ⦋0⦌) v).down
    have hv : Ψ.app (op ⦋0⦌) v = ULift.up w := rfl
    have hU : U.map (SSet.const w : simplicialJoin J Δ[0] ⟶ functorSimplicialSet J C) =
        SSet.const (ULift.up w) := by
      ext d x
      rfl
    have hl : lift (𝟙 _) (SSet.const v) ≫ (γ ⊗ₘ Ψ) =
        γ ≫ lift (U.map (𝟙 (simplicialJoin J Δ[0]))) (U.map (SSet.const w)) := by
      have hid : U.map (𝟙 (simplicialJoin J Δ[0])) = 𝟙 _ := U.map_id _
      rw [lift_map, Category.id_comp, SSet.const_comp, hv, hid, hU, comp_lift,
        Category.comp_id, SSet.comp_const]
    have hc : IsColimitDiagram (K := J) (lift (𝟙 (simplicialJoin J Δ[0])) (SSet.const w) ≫ Qs) := by
      rw [← coneFamily_vertex]
      exact (mem_colimitDiagrams_vertex _).1 (s.app (op ⦋0⦌) w).property
    have heq : lift (𝟙 _) (SSet.const v) ≫ Q = simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫
        IndAmbient.liftCone.{a, b} (K := J)
          (lift (𝟙 (simplicialJoin J Δ[0])) (SSet.const w) ≫ Qs) := by
      simp only [Q]
      rw [reassoc_of% hl, Functor.Monoidal.lift_μ_assoc, ← Functor.map_comp, hγc]
    rw [heq]
    exact (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{a, b} _).2 hc)
  obtain ⟨t, ht, hApex⟩ := exists_colimitSection_of_family Q hbase hCol
  refine ⟨⟨t, ht, ?_⟩⟩
  have h₁ : (SSet.stdSimplex.isTerminalObj₀.from (functorSimplicialSet I (U.obj C)) ≫
      simplicialJoinInr I Δ[0]) ≫ γ =
      Ψ ≫ U.map (SSet.stdSimplex.isTerminalObj₀.from (functorSimplicialSet J C) ≫
        simplicialJoinInr J Δ[0]) := by
    rw [Category.assoc, hγp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
  have hF : colimitFunctorFromSection t = Ψ ≫ U.map (colimitFunctorFromSection s) := by
    have hA : colimitFunctorFromSection s =
        colimitDiagramApexInclusion J (functorSimplicialSet J C) ≫ Qs :=
      (uncurry_section_apex s).symm
    rw [hApex, hA]
    simp only [colimitDiagramApexInclusion, Q]
    rw [lift_map_assoc, h₁, Category.id_comp, Functor.map_comp U (lift _ _) Qs,
      ← Functor.Monoidal.lift_μ_assoc, CategoryTheory.Functor.map_id, comp_lift_assoc,
      Category.comp_id]
  rw [hF]
  have hΨe : SimplicialMap.IsCategoricalEquivalence Ψ := .of_isIso Ψ
  exact IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence hΨe)
    (isLeftExact_uliftFunctor_map L.leftExact)

end UniverseLift

private theorem small_shrink {K : SSet.{max (u + 1) v}} [hK : FunctorToTypes.Small.{u} K] :
    ∃ _ : FunctorToTypes.Small.{u + 1} K,
      FunctorToTypes.Small.{u} (FunctorToTypes.shrink.{u + 1} K) := by
  have h : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  exact ⟨h, fun d ↦ small_of_injective
    (((IndAmbient.shrinkLiftIso.{u + 1, v} K).app d).toEquiv.injective.comp ULift.up_injective)⟩

/-- **Filtered colimits of presheaves are left exact** (HTT Examples 7.3.4.4 and 7.3.4.5), for
`u`-small filtered shapes in any common ambient universe `max (u + 1) v`. -/
theorem PresheafAmbient.hasLeftExactFilteredColimits_presheaves (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{max (u + 1) v, u} (PresheafAmbient.presheaves.{u, v} C) := by
  intro I _ hI
  obtain ⟨_, _⟩ := small_shrink.{u, v} (K := I)
  let J : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} I
  let e := IndAmbient.shrinkLiftIso.{u + 1, v} I
  have hJ : IsFiltered J := by
    have h := (isKappaFiltered_iff_of_iso e _).2 hI
    rw [isKappaFiltered_iff_shared,
      LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{u + 1, v},
      ← isKappaFiltered_iff_shared] at h
    rwa [← Cardinal.lift_aleph0.{max (u + 1) v, u + 1}, isKappaFiltered_lift_iff] at h
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨M⟩ := hasLeftExactFilteredColimits_printedPresheaves C J hJ
  exact M.nonempty_ulift e

/-- **HTT Example 7.3.4.7 for ∞-topoi.** In an ∞-topos `X`, small filtered colimits are left
exact. Here `X` lies in any ambient universe `max (u + 1) v` containing the printed presheaves on
its `u`-small presentation. -/
theorem IsInfinityTopos.hasLeftExactFilteredColimits {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : HasLeftExactFilteredColimits.{max (u + 1) v, u} X :=
  hX.hasLeftExactFilteredColimits_of_presheaves fun C _ ↦
    PresheafAmbient.hasLeftExactFilteredColimits_presheaves C

/-- **HTT Example 7.3.4.7 for ∞-topoi, in the form of Definition 7.3.4.2.** In an ∞-topos `X`,
every colimit functor of a small filtered shape is left exact. -/
theorem IsInfinityTopos.filteredColimitsAreLeftExact {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : FilteredColimitsAreLeftExact.{max (u + 1) v, u} X :=
  let : X.Quasicategory := hX.quasicategory
  hX.hasLeftExactFilteredColimits.filteredColimitsAreLeftExact hX.admitsFiniteColimits_op

end HigherToposTheory
