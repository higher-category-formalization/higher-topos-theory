module

import all HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereStrictSlice
import all HigherToposTheory.Chapter6.OriginalHemisphere.TargetEvaluationCoherentInverse
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
Realize a coherent four-vertex diagram in a whole chart while fixing its
projection. The interval of charts is lifted relative to the entire diagram.
-/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The fixed-base form of chart realization. All specified faces of the
diagram are realized by the same chart. -/
theorem exists_chart_realizing_fixedBasePrism {K A D S : SSet.{u}} [A.Quasicategory] [D.Quasicategory]
    (k : K ⟶ A) [Mono k] (Q : D ⟶ S) (hQ : categoricalFibrations Q)
    (J : A ⟶ D) (hJ : categoricalEquivalences J)
    (H : K ⊗ SSet.coherentIso.{u} ⟶ D)
    (h₀ : endInclusion K SSet.coherentIso.x₀ ≫ H = k ≫ J)
    (hbase : H ≫ Q = fst _ _ ≫ k ≫ J ≫ Q) :
    ∃ (J' : A ⟶ D) (G : A ⊗ SSet.coherentIso.{u} ⟶ D),
      k ≫ J' = endInclusion K SSet.coherentIso.x₁ ≫ H ∧
      J' ≫ Q = J ≫ Q ∧ categoricalEquivalences J' ∧
      endInclusion A SSet.coherentIso.x₀ ≫ G = J ∧
      endInclusion A SSet.coherentIso.x₁ ≫ G = J' ∧
      (k ▷ SSet.coherentIso.{u}) ≫ G = H ∧ G ≫ Q = fst _ _ ≫ J ≫ Q := by
  let P := (Δ[0] : SSet.{u})
  let I := SSet.coherentIso.{u}
  let i := SSet.coherentIso.sourceInclusion.{u}
  let : Mono i := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let T := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) k i
  have hi (B : SSet.{u}) : fst B P ≫ endInclusion B SSet.coherentIso.x₀ = B ◁ i := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id,
        CartesianMonoidalCategory.whiskerLeft_fst]
    · simp [i, SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  let f : A ⊗ P ⟶ D := fst _ _ ≫ J
  have hw : (k ▷ P) ≫ f = (K ◁ i) ≫ H := by
    rw [← hi, Category.assoc, h₀]
    simp only [f, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let b := T.isPushout.desc f H hw
  have hl : T.inl ≫ T.ι = A ◁ i := T.inl_ι
  have hr : T.inr ≫ T.ι = k ▷ I := T.inr_ι
  let sq : CommSq b T.ι Q (fst _ _ ≫ J ≫ Q) := ⟨by
    apply T.isPushout.hom_ext
    · rw [reassoc_of% (T.isPushout.inl_desc f H hw), reassoc_of% hl]
      exact (Category.assoc _ _ _).trans (CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _).symm
    · rw [reassoc_of% (T.isPushout.inr_desc f H hw), reassoc_of% hr,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, hbase]⟩
  let : sq.HasLift := (hQ _ (categoricalAnodyneExtensions_pushoutObjObjι T
    (Or.inr SSet.coherentIso.categoricalEquivalence_sourceInclusion))).sq_hasLift sq
  let G := sq.lift
  let J' := endInclusion A SSet.coherentIso.x₁ ≫ G
  have hrel : (k ▷ I) ≫ G = H := by
    rw [← hr, Category.assoc, sq.fac_left, T.isPushout.inr_desc]
  have hG₀ : endInclusion A SSet.coherentIso.x₀ ≫ G = J := by
    let sec : A ⟶ A ⊗ P := lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from _)
    have hsec : sec ≫ fst A P = 𝟙 A := CartesianMonoidalCategory.lift_fst _ _
    let : Epi (fst A P) := epi_of_epi_fac hsec
    apply (cancel_epi (fst A P)).1
    rw [← Category.assoc, hi, ← hl, Category.assoc, sq.fac_left, T.isPushout.inl_desc]
  have hhom : AreHomotopic J J' := (areHomotopic_iff_areLeftHomotopic _ _).2
    ⟨coherentIsoCylinder A, G, hG₀, rfl⟩
  have hJ' : categoricalEquivalences J' := by
    obtain ⟨J'', he, _, heq⟩ := exists_chart_realizing_diagram (𝟙 A) J hJ J'
      (by simpa only [Category.id_comp] using hhom)
    rw [Category.id_comp] at he
    exact he ▸ heq
  refine ⟨J', G, ?_, ?_, hJ', hG₀, rfl, hrel, sq.fac_right⟩
  · change k ≫ endInclusion A SSet.coherentIso.x₁ ≫ G = _
    rw [← Category.assoc, ← endInclusion_natural, Category.assoc, hrel]
  · change (endInclusion A SSet.coherentIso.x₁ ≫ G) ≫ Q = _
    rw [Category.assoc, sq.fac_right, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- Reading the four faces of a commuting square of represented maps uses
one common diagonal, namely the represented composite on the identity probe. -/
theorem exists_representedBoundarySquare {D : SSet.{u}} {a b c d : D _⦋0⦌}
    (m : pointRepresentable a ⟶ pointRepresentable b)
    (t : pointRepresentable b ⟶ pointRepresentable d)
    (s : pointRepresentable a ⟶ pointRepresentable c)
    (r : pointRepresentable c ⟶ pointRepresentable d)
    (w : m ≫ t = s ≫ r) :
    ∃ V : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D,
      SSet.ι₀ ≫ V = SSet.yonedaEquiv.symm (representedEdge m).edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ V =
        SSet.yonedaEquiv.symm (representedEdge t).edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ V =
        SSet.yonedaEquiv.symm (representedEdge s).edge ∧
      SSet.ι₁ ≫ V = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      SimplicialSquareGluing.diagonal ≫ V = SSet.yonedaEquiv.symm (representedEdge (m ≫ t)).edge := by
  obtain ⟨c₀⟩ := representedEdge_comp m t
  obtain ⟨c₁⟩ := representedEdge_comp s r
  let u := SSet.yonedaEquiv.symm c₀.simplex
  let v := SSet.yonedaEquiv.symm c₁.simplex
  have hu : SSet.stdSimplex.δ 1 ≫ u = SSet.stdSimplex.δ 1 ≫ v := by
    simp only [u, v, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₁, c₁.d₁, w]
  let V := SimplicialSquareGluing.glue u v hu
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimplicialSquareGluing.horizontal0_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₂]
  · rw [SimplicialSquareGluing.vertical1_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₀]
  · rw [SimplicialSquareGluing.vertical0_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₁.d₂]
  · rw [SimplicialSquareGluing.horizontal1_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₁.d₀]
  · rw [SimplicialSquareGluing.diagonal_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₁]

end

end HigherToposTheory.RelativeHomotopyBoundary
