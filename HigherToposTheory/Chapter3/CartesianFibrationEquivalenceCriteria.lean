module

public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
public import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.Tactic.TFAE

/-!
# Equivalence criteria for Cartesian fibrations

[HTT Proposition 3.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=225)
(April 9, 2017, printed pp. 207–208). The strict vertex criterion and marked
criterion agree by Proposition 3.1.3.5. Strict vertex equivalences give a total
equivalence by the existing simplex base-change test. For the converse,
Proposition 3.3.1.7 gives categorical fibrations over the original base.
A relative coherent deformation and a trivial fibration then show that a
total equivalence between them remains an equivalence on strict pullbacks.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift lift_whiskerRight comp_lift whiskerRight_fst_assoc)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A categorical anodyne map between categorical fibrations admits a coherent deformation over
the base. Factoring the fold of the self-pushout supplies a cylinder with both ends fixed. -/
private theorem exists_relative_deformation
    {X Z S : SSet.{u}} {p : X ⟶ S} {a : Z ⟶ S} {i : X ⟶ Z}
    (hi : categoricalAnodyneExtensions i) (hp : categoricalFibrations p)
    (ha : categoricalFibrations a) (w : i ≫ a = p) :
    ∃ r : Z ⟶ X, i ≫ r = 𝟙 X ∧ r ≫ p = a ∧
      ∃ H : Z ⊗ coherentIso.{u} ⟶ Z,
        lift (𝟙 Z) (SSet.const coherentIso.x₀) ≫ H = r ≫ i ∧
        lift (𝟙 Z) (SSet.const coherentIso.x₁) ≫ H = 𝟙 Z ∧
        H ≫ a = fst Z coherentIso ≫ a := by
  have sr : CommSq (𝟙 X) i p a := ⟨(Category.id_comp p).trans w.symm⟩
  obtain ⟨r⟩ := ((hp i hi).sq_hasLift sr).exists_lift
  refine ⟨r.l, r.fac_left, r.fac_right, ?_⟩
  let po := IsPushout.of_hasPushout i i
  let fold := po.desc (𝟙 Z) (𝟙 Z) rfl
  have hfold : categoricalEquivalences fold := by
    apply categoricalEquivalences.of_precomp _ _ (categoricalAnodyneExtensions_of_isPushout po hi).2
    rw [po.inr_desc]
    exact categoricalEquivalences.id_mem Z
  let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp fold
  have hF : categoricalAnodyneExtensions F.i :=
    ⟨F.hi, categoricalEquivalences.of_postcomp F.i F.p
      (categoricalEquivalence_of_rlp_monomorphisms F.hp) (F.fac.symm ▸ hfold)⟩
  let top := po.desc (r.l ≫ i) (𝟙 Z)
    (by rw [← Category.assoc, r.fac_left, Category.id_comp, Category.comp_id])
  have sq : CommSq top F.i a (F.p ≫ a) := ⟨by
    rw [← Category.assoc, F.fac]
    apply po.hom_ext <;>
      simp [fold, top, po.inl_desc_assoc, po.inr_desc_assoc, w, r.fac_right]⟩
  obtain ⟨l⟩ := ((ha F.i hF).sq_hasLift sq).exists_lift
  obtain ⟨H, h₀, h₁, hH⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms F.hp
    (f := pushout.inl i i ≫ F.i) (g := pushout.inr i i ≫ F.i) (b := 𝟙 Z)
    (by rw [Category.assoc, F.fac, po.inl_desc])
    (by rw [Category.assoc, F.fac, po.inr_desc])
  refine ⟨H ≫ l.l, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, Category.assoc, l.fac_left, po.inl_desc]
  · rw [← Category.assoc, h₁, Category.assoc, l.fac_left, po.inr_desc]
  · rw [Category.assoc, l.fac_right, ← Category.assoc, hH, Category.comp_id]

/-- Actual pullback preserves categorical equivalences between categorical fibrations over
a common base, via the monomorphism–trivial fibration factorization. -/
private theorem categoricalEquivalences_baseChangeMap_of_categoricalFibrations
    {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}
    (hp : categoricalFibrations p) (hq : categoricalFibrations q)
    (w : f ≫ q = p) (hf : categoricalEquivalences f) (g : T ⟶ S) :
    categoricalEquivalences (baseChangeMap w g) := by
  let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f
  let a := F.p ≫ q
  have wi : F.i ≫ a = p := by rw [← Category.assoc, F.fac, w]
  have hi : categoricalAnodyneExtensions F.i :=
    ⟨F.hi, categoricalEquivalences.of_postcomp F.i F.p
      (categoricalEquivalence_of_rlp_monomorphisms F.hp) (F.fac.symm ▸ hf)⟩
  have ha : categoricalFibrations a :=
    categoricalFibrations.comp_mem _ _ (antitone_rlp inf_le_left _ F.hp) hq
  obtain ⟨r, hr, wr, H, h₀, h₁, hH⟩ := exists_relative_deformation hi hp ha wi
  let i' := baseChangeMap wi g
  let r' := baseChangeMap wr g
  let t' := baseChangeMap (r := F.p) (p := a) (q := q) rfl g
  have split : i' ≫ r' = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [i', r', Category.assoc, hr]
  let H' : pullback a g ⊗ coherentIso.{u} ⟶ pullback a g :=
    pullback.lift ((pullback.fst a g ▷ coherentIso) ≫ H) (fst _ _ ≫ pullback.snd a g)
      (by rw [Category.assoc, hH, whiskerRight_fst_assoc, pullback.condition, Category.assoc])
  have endpoint (v : coherentIso.{u} _⦋0⦌) :
      lift (𝟙 (pullback a g)) (SSet.const v) ≫ H' ≫ pullback.fst a g =
        pullback.fst a g ≫ lift (𝟙 F.Z) (SSet.const v) ≫ H := by
    rw [show H' ≫ pullback.fst a g = _ from pullback.lift_fst _ _ _, ← Category.assoc,
      lift_whiskerRight, Category.id_comp, ← Category.assoc (pullback.fst a g),
      comp_lift, Category.comp_id, SSet.comp_const]
  have hi' : categoricalEquivalences i' := by
    refine (categoricalEquivalences_of_coherentDeformationRetraction split H' ?_ ?_).2
    · apply pullback.hom_ext
      · rw [Category.assoc, endpoint, h₀]
        simp [i', r', Category.assoc]
      · simp [H', i', r', Category.assoc]
    · apply pullback.hom_ext
      · rw [Category.assoc, endpoint, h₁]
        simp
      · simp [H', Category.assoc]
  have ht' : (monomorphisms SSet.{u}).rlp t' :=
    (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_baseChangeMap rfl g) F.hp
  have hcomp : i' ≫ t' = baseChangeMap w g := by
    apply pullback.hom_ext <;> simp [i', t', Category.assoc, F.fac]
  rw [← hcomp]
  exact categoricalEquivalences.comp_mem _ _ hi' (categoricalEquivalence_of_rlp_monomorphisms ht')

/-- **HTT Proposition 3.3.1.5.** For a Cartesian-edge-preserving map over any
simplicial base, total categorical equivalence, categorical equivalence on
each strict vertex fiber, and marked Cartesian equivalence are equivalent. -/
theorem cartesianFibrationEquivalence_tfae
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : X ⟶ Y) (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) :
    List.TFAE
      [SimplicialMap.IsCategoricalEquivalence f,
        ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
          SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s),
        MarkedSSet.IsCartesianEquivalence
          ((MarkedSSet.naturalOverHomEquiv hp hq).symm ⟨Over.homMk f w, hf⟩)] := by
  tfae_have 1 → 2 := by
    intro h s
    exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_baseChangeMap_of_categoricalFibrations
        hp.categoricalFibrations_of_arbitrary_base hq.categoricalFibrations_of_arbitrary_base
        w h.categoricalEquivalences s)
  tfae_have 2 → 1 := by
    subst p
    intro h
    exact categoricalEquivalence_of_cartesianFibration_vertexFibers f q hp hq hf
      (fun z ↦ h (SSet.const z))
  tfae_have 2 ↔ 3 :=
    (MarkedSSet.cartesianEquivalence_tfae hp hq
      ((MarkedSSet.naturalOverHomEquiv hp hq).symm ⟨Over.homMk f w, hf⟩)).out 3 1
  tfae_finish

end HigherToposTheory
