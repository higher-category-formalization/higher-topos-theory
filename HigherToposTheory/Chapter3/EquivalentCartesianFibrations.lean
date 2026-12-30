module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

/-!
# Equivalence of Cartesian fibrations over a fixed base

Two Cartesian fibrations over `S` are equivalent if there is a categorical equivalence over `S`
between them that preserves Cartesian edges (`CartesianFibrationsEquivalent`). This is an
equivalence relation on Cartesian fibrations over `S`, and the pullbacks of a Cartesian fibration
along homotopic maps are equivalent (`CartesianFibrationsEquivalent.pullback_of_areHomotopic`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y Z S : SSet.{u}}

/-- Two maps to `S` are equivalent as Cartesian fibrations if there is a categorical equivalence
between their sources over `S` that preserves Cartesian edges. -/
@[expose] def CartesianFibrationsEquivalent (p : X ⟶ S) (q : Y ⟶ S) : Prop :=
  ∃ f : X ⟶ Y, f ≫ q = p ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) ∧
    SimplicialMap.IsCategoricalEquivalence f

namespace CartesianFibrationsEquivalent

theorem refl (p : X ⟶ S) : CartesianFibrationsEquivalent p p :=
  ⟨𝟙 X, Category.id_comp p, fun e he ↦ by rwa [Category.comp_id],
    .of_isIso (𝟙 X)⟩

theorem trans {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S} (h : CartesianFibrationsEquivalent p q)
    (h' : CartesianFibrationsEquivalent q r) : CartesianFibrationsEquivalent p r := by
  obtain ⟨f, hf, hfe, hfc⟩ := h
  obtain ⟨g, hg, hge, hgc⟩ := h'
  exact ⟨f ≫ g, by rw [Category.assoc, hg, hf],
    fun e he ↦ by rw [← Category.assoc]; exact hge _ (hfe e he),
    .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
      hfc.categoricalEquivalences hgc.categoricalEquivalences)⟩

theorem symm {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (h : CartesianFibrationsEquivalent p q) : CartesianFibrationsEquivalent q p := by
  obtain ⟨f, hf, hfe, hfc⟩ := h
  have hC := ((cartesianFibrationEquivalence_tfae hp hq f hf hfe).out 1 3).1 hfc
  obtain ⟨r, h₁, h₂⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence hp hq hC
  have hr := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse hq hp r).2 ⟨_, h₂, h₁⟩
  have hre := (MarkedSSet.naturalOverHomEquiv hq hp r).property
  refine ⟨r.left.hom, congrArg MarkedSSet.Hom.hom (Over.w r), hre, ?_⟩
  refine ((cartesianFibrationEquivalence_tfae hq hp r.left.hom
    (congrArg MarkedSSet.Hom.hom (Over.w r)) hre).out 1 3).2 ?_
  convert hr
  exact (MarkedSSet.naturalOverHomEquiv hq hp).symm_apply_apply r

/-- An isomorphism over the base. -/
theorem of_iso {p : X ⟶ S} {q : Y ⟶ S} (e : X ≅ Y) (h : e.hom ≫ q = p) :
    CartesianFibrationsEquivalent p q :=
  ⟨e.hom, h, fun a ha ↦ MarkedSSet.isCartesianEdge_iso_hom (Over.isoMk e h) a ha,
    .of_isIso e.hom⟩

/-- Equivalent Cartesian fibrations have equivalent pullbacks. -/
theorem pullback_snd {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p)
    (hq : IsCartesianFibration q) (h : CartesianFibrationsEquivalent p q) {T : SSet.{u}}
    (g : T ⟶ S) : CartesianFibrationsEquivalent (pullback.snd p g) (pullback.snd q g) := by
  obtain ⟨f, hf, hfe, hfc⟩ := h
  exact ⟨baseChangeMap hf g, baseChangeMap_snd hf g, hp.isCartesianEdge_comp_baseChangeMap hf g hfe,
    .of_categoricalEquivalences _ (categoricalEquivalences_baseChangeMap_of_categoricalFibrations
      hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base
      hf hfc.categoricalEquivalences g)⟩

/-- Pullbacks of a Cartesian fibration along homotopic maps are equivalent. -/
theorem pullback_of_areHomotopic {E T : SSet.{u}} [T.Quasicategory] {q : E ⟶ T}
    (hq : IsCartesianFibration q) {f g : S ⟶ T} (h : AreHomotopic f g) :
    CartesianFibrationsEquivalent (pullback.snd q f) (pullback.snd q g) := by
  let J := SSet.coherentIso.{u}
  let : J.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  let P : pullback q H ⟶ S := pullback.snd q H ≫ fst S J
  have hQ : IsCartesianFibration (pullback.snd q H) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q H) hq
  have hfst : (MorphismProperty.monomorphisms SSet.{u}).rlp (fst S J) :=
    MorphismProperty.of_isPullback (f := terminal.from S)
      (IsPullback.of_is_product (tensorProductIsBinaryProduct S J) terminalIsTerminal).flip
      SSet.coherentIso.rlp_terminal_from
  have hR : IsRightFibration (fst S J) := by
    rw [isRightFibration_iff_rightFibrations]
    rintro _ _ _ ⟨i, hi⟩
    exact hfst _ (inferInstanceAs (Mono (Subcomplex.ι _)))
  obtain ⟨hF, hFe⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hR
  have hP : IsCartesianFibration P := isCartesianFibration_comp hQ hF
  have key (t : J _⦋0⦌) (k : S ⟶ T) (hk : lift (𝟙 S) (SSet.const t) ≫ H = k) :
      CartesianFibrationsEquivalent (pullback.snd q k) P := by
    subst hk
    let j : S ⟶ S ⊗ J := lift (𝟙 S) (SSet.const t)
    let i : pullback q (j ≫ H) ⟶ pullback q H :=
      pullback.map _ _ _ _ (𝟙 _) j (𝟙 _) (by simp) (by simp)
    have hi : i ≫ pullback.snd q H = pullback.snd q (j ≫ H) ≫ j := pullback.lift_snd _ _ _
    have hi' : i ≫ pullback.fst q H = pullback.fst q (j ≫ H) :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have pb : IsPullback i (pullback.snd q (j ≫ H)) (pullback.snd q H) j := by
      refine IsPullback.of_right ?_ hi (IsPullback.of_hasPullback q H)
      rw [hi']
      exact IsPullback.of_hasPullback q (j ≫ H)
    have hj : SimplicialMap.IsCategoricalEquivalence j := by
      apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
      refine categoricalEquivalences.of_postcomp j (fst S J)
        (categoricalEquivalence_of_rlp_monomorphisms hfst) ?_
      rw [lift_fst]
      exact categoricalEquivalences.of_isIso _
    refine ⟨i, ?_, fun e he ↦ ?_, ?_⟩
    · change i ≫ pullback.snd q H ≫ fst S J = _
      rw [← Category.assoc, hi, Category.assoc, lift_fst, Category.comp_id]
    · exact isCartesianEdge_comp _ _ _ ((hQ.isCartesianEdge_iff_of_isPullback pb e).1 he) (hFe _)
    · have := hQ.isCategoricalEquivalence_pullback_fst hj
      rw [← pb.isoPullback_hom_fst]
      exact .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso _) this.categoricalEquivalences)
  exact (key _ _ h₀).trans ((key _ _ h₁).symm
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q g) hq) hP)

end CartesianFibrationsEquivalent

end

end HigherToposTheory
