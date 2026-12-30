module

import all Examples.VaryingHemispherePrism
import all HigherToposTheory.Chapter6.OriginalHemisphereChartIdentity

/-! Evaluate the identity-fiber construction on the walking isomorphism,
with a moving marked restriction edge in its original iterated slice. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.OriginalHemisphereChartIdentity

noncomputable section

open HigherToposTheory.Examples.OriginalHemisphereNaturality
open HigherToposTheory.Examples.NativeHemisphereComparison
open HigherToposTheory.Examples.VaryingHemispherePrism

attribute [local instance] quasicategory_simplicialOvercategory
set_option backward.isDefEq.respectTransparency false

private abbrev σ := coherentIso.homInvId.{1}
private abbrev e := triangleEdgeInSlice σ
private abbrev B := boundarySlice e
private abbrev Pt := (Δ[0] : SSet.{1})

/-- A lift with both given endpoints, retaining the edge over which it lies. -/
private theorem liftEdge {X Y : SSet.{1}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{1}).rlp p) (k : (Δ[1] : SSet.{1}) ⟶ Y)
    (a b : Pt ⟶ X) (ha : a ≫ p = stdSimplex.δ 1 ≫ k) (hb : b ≫ p = stdSimplex.δ 0 ≫ k) :
    ∃ L : (Δ[1] : SSet.{1}) ⟶ X, L ≫ p = k ∧
      stdSimplex.δ 1 ≫ L = a ∧ stdSimplex.δ 0 ≫ L = b := by
  let bd := boundaryOneOfVertices (SSet.yonedaEquiv a) (SSet.yonedaEquiv b)
  let sq : CommSq bd (boundary 1).ι p k := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, boundaryOneOfVertices_face, ← Category.assoc, boundary.ι_ι]
    fin_cases i
    · exact hb
    · exact ha⟩
  let : sq.HasLift := (hp _ inferInstance).sq_hasLift sq
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · rw [← boundary.ι_ι, Category.assoc, sq.fac_left, boundaryOneOfVertices_face]
    rfl
  · rw [← boundary.ι_ι, Category.assoc, sq.fac_left, boundaryOneOfVertices_face]
    rfl

private theorem mapsOfContractible {X Y : SSet.{1}} (hX : fillsMonos X) (hY : fillsMonos Y)
    (g : X ⟶ Y) : categoricalEquivalences g :=
  categoricalEquivalences.of_postcomp g (terminal.from Y)
    (categoricalEquivalence_of_rlp_monomorphisms hY)
    (by rw [terminal.comp_from]; exact categoricalEquivalence_of_rlp_monomorphisms hX)

private theorem pointRepresentable_fillsMonos {S : SSet.{1}} (hS : fillsMonos S)
    (a : S _⦋0⦌) : fillsMonos (pointRepresentable a).left :=
  fillsMonos_overcategory hS (pointClass a)

private theorem exists_edge_of_fillsMonos {S : SSet.{1}} (hS : fillsMonos S) (a b : S _⦋0⦌) :
    Nonempty (Edge a b) := by
  obtain ⟨k, _, ha, hb⟩ := liftEdge hS (terminal.from (Δ[1] : SSet.{1}))
    (pointClass a) (pointClass b) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  refine ⟨⟨SSet.yonedaEquiv k, ?_, ?_⟩⟩
  · change S.δ 1 (SSet.yonedaEquiv k) = a
    rw [← stdSimplex.yonedaEquiv_δ_comp, ha, SSet.yonedaEquiv_const]
  · change S.δ 0 (SSet.yonedaEquiv k) = b
    rw [← stdSimplex.yonedaEquiv_δ_comp, hb, SSet.yonedaEquiv_const]

set_option maxHeartbeats 2200000 in
/-- The two endpoints of the marked restriction are distinct vertices of
the original iterated slice. The coherent square has this moving edge on
one side and the exact supplied native map on the other. -/
example :
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{1}) 1)
      (P : BoundarySourceProduct e τ) (υ : SphereTruncation (overcategoryVertex e) 0)
      (b : B _⦋0⦌) (r : pointRepresentable (overcategoryVertex P.evaluation) ⟶ pointRepresentable b)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ) r),
      overcategoryVertex P.evaluation ≠ b ∧
      ∃ V : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ B,
        SSet.ι₀ ≫ V = SSet.yonedaEquiv.symm (nativeBoundaryEdge e 0 τ P υ).edge ∧
        SSet.ι₁ ≫ V = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
        ((chartIdentity (overcategoryVertex P.evaluation)).left ▷ SSet.coherentIso.{1}) ≫
          W.prism.map = W.interval.map := by
  let τ := constantSphere middle_fillsMonos (overcategoryVertex coherentIso.inv.{1}) 1
  obtain ⟨P⟩ := product_exists (C := middle) product_fillsMonos
    (overcategoryVertex τ.evaluation) (overcategoryVertex e)
  let υ := constantSphere (C := middle) product_fillsMonos (overcategoryVertex e) 0
  let a := overcategoryVertex P.evaluation
  let t := overcategoryVertex υ.evaluation
  have hB : fillsMonos B := fillsMonos_overcategory product_fillsMonos (pointClass (overcategoryVertex e))
  obtain ⟨b₀, b₁, hb⟩ := two_boundary_vertices
  obtain ⟨b, hab⟩ : ∃ b : B _⦋0⦌, a ≠ b := by
    by_cases ha : a = b₀
    · exact ⟨b₁, by simpa only [ha] using hb⟩
    · exact ⟨b₀, ha⟩
  obtain ⟨k⟩ := exists_edge_of_fillsMonos hB a b
  obtain ⟨r, hr⟩ := exists_representedEdge_eq k
  obtain ⟨l⟩ := exists_edge_of_fillsMonos hB b t
  obtain ⟨m, _⟩ := exists_representedEdge_eq l
  have hm : categoricalEquivalences m.left :=
    mapsOfContractible (pointRepresentable_fillsMonos hB b) (pointRepresentable_fillsMonos hB t) _
  let ev := evaluatedSphereToRepresentable e 0 υ
  have hev : categoricalEquivalences ev.left := by
    obtain ⟨v, h, hv⟩ := exists_nativeTargetComparison_preservingEvaluation e 0 υ
    change categoricalEquivalences (evaluatedSphereToRepresentable e 0 υ).left
    rw [← h]
    exact categoricalEquivalences.comp_mem _ _ (nativeTargetComparison_categoricalEquivalences e 0) hv
  have hCone : IsRightFibration (nativeTargetCones e 0).hom := by
    let : Mono (SSet.const (boundaryLastVertex 0) : Pt ⟶ Equator 0) :=
      SSet.stdSimplex.isTerminalObj₀.mono_from _
    exact isRightFibration_simplicialOvercategoryRestrict _ _
  let : (pointRepresentable t).left.Quasicategory := quasicategory_simplicialOvercategory _
  let inv := overInverse ev hev hCone
  have hInv : categoricalEquivalences inv.left := (exists_inverse_over_rightFibration ev hev hCone).choose_spec
  let E := m ≫ inv
  have hE : categoricalEquivalences E.left := categoricalEquivalences.comp_mem _ _ hm hInv
  let T := E ≫ nativeJoinedLeg e 0
  let S := nativeSourceLeg e 0 τ P
  let R := fatHemisphereTargetInSlice e 0
  let F := fatHemisphereRestrictionInSlice e 0
  have hR : (monomorphisms SSet.{1}).rlp R.hom := by
    obtain ⟨v, _, hv⟩ := exists_nativeFatTargetComparison e 0 υ
    have hV : categoricalEquivalences R.hom := by
      rw [← CategoryTheory.Over.w v]
      exact categoricalEquivalences.comp_mem _ _ hv
        (mapsOfContractible (pointRepresentable_fillsMonos hB t) hB _)
    rw [← categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨(categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration
        ((isRightFibration_iff_rightFibrations _).2 (classifierTarget_rightFibrations e 0))), hV⟩
  let k' := SSet.yonedaEquiv.symm k.edge
  obtain ⟨L, hL, hL₀, hL₁⟩ := liftEdge hR k'
    (chartIdentity a ≫ S ≫ F).left (chartIdentity b ≫ T).left
    ((CategoryTheory.Over.w _).trans
      (k.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero a)).symm)
    ((CategoryTheory.Over.w _).trans
      (k.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero b)).symm)
  have hp : HemisphereChartPrism
      (𝟙 (pointRepresentable a) ≫ 𝟙 _ ≫ nativeSourceLeg e 0 τ P) S := by
    simpa only [Category.id_comp] using HemisphereChartPrism.refl S
  have hi : 𝟙 (pointRepresentable b) ≫ T = E ≫ nativeJoinedLeg e 0 := Category.id_comp T
  have hid (c : B _⦋0⦌) : categoricalEquivalences
      (Over.Hom.left (𝟙 (pointRepresentable c))) := by
    rw [Over.id_left]
    exact categoricalEquivalences.id_mem (pointRepresentable c).left
  obtain ⟨W, _, _, _, _⟩ := exists_originalHemisphereIdentityComparison (τ := τ) (P := P) (υ := υ)
    (a := a) (b := b) (c := a) (d := b) (𝟙 _) (𝟙 _) (𝟙 _) E r
    S T (hid a) (hid a) (hid b) hE hp hi L (by rw [hr]; exact hL) hL₀ hL₁
  obtain ⟨V, hV₀, _, _, hV₁, _⟩ := W.exists_square (e := e) (i := 0) (τ := τ) (P := P) (υ := υ)
  exact ⟨τ, P, υ, b, r, W, hab, V, hV₀, hV₁, W.restrict_prism⟩

end

end HigherToposTheory.Examples.OriginalHemisphereChartIdentity
