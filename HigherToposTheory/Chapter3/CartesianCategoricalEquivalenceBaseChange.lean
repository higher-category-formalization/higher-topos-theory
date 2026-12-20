module

public import HigherToposTheory.Chapter3.CartesianInnerAnodyneBaseChange

import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CoherentRelativeRetraction
import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Categorical equivalences pulled back along Cartesian fibrations

[HTT Proposition 3.3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=223),
printed pp. 205–206. Over quasicategories, Brown factorization reduces to a
trivial fibration and a section of a trivial fibration. A coherent relative
deformation of the section lifts along a categorical fibration. For general
bases, the marked extension comparison and the inner-anodyne case transfer
this result back to the original Cartesian fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem categoricalEquivalences_pullback_fst_of_deformation
    {A B X : SSet.{u}} {i : A ⟶ B} [Mono i] {p : X ⟶ B}
    (hp : categoricalFibrations p) (r : B ⟶ A)
    (H : B ⊗ coherentIso.{u} ⟶ B)
    (h₀ : lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ H = r ≫ i)
    (h₁ : lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ H = 𝟙 B)
    (hrel : (i ▷ coherentIso.{u}) ≫ H = fst A coherentIso ≫ i) :
    categoricalEquivalences (pullback.fst p i) := by
  let P := pullback p i
  let a : P ⟶ X := pullback.fst p i
  let b : P ⟶ A := pullback.snd p i
  let e : (Δ[0] : SSet.{u}) ⟶ coherentIso := SSet.const coherentIso.x₁
  let : Mono a := inferInstanceAs (Mono (pullback.fst p i))
  let : Mono e := stdSimplex.isTerminalObj₀.mono_from e
  have he : categoricalEquivalences e := by
    apply categoricalEquivalences.of_postcomp e (terminal.from coherentIso)
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
    let : IsIso (e ≫ terminal.from coherentIso) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact categoricalEquivalences.of_isIso _
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) a e
  let top : po.pt ⟶ X := po.isPushout.desc (fst X Δ[0]) (fst P coherentIso ≫ a) (by
    change (a ▷ (Δ[0] : SSet.{u})) ≫ fst X Δ[0] =
      (P ◁ e) ≫ fst P coherentIso ≫ a
    simp)
  let bottom := (p ▷ coherentIso.{u}) ≫ H
  have hend : (B ◁ e) ≫ H = fst B Δ[0] := by
    rw [show (B ◁ e) = fst B Δ[0] ≫ lift (𝟙 B) (SSet.const coherentIso.x₁) by
      apply CartesianMonoidalCategory.hom_ext <;> simp [e, SSet.comp_const],
      Category.assoc, h₁, Category.comp_id]
  have sq : CommSq top po.ι p bottom := ⟨by
    apply po.hom_ext
    · simp only [top, bottom, IsPushout.inl_desc_assoc,
        Functor.PushoutObjObj.inl_ι_assoc]
      change fst X Δ[0] ≫ p = (X ◁ e) ≫ (p ▷ coherentIso) ≫ H
      rw [whisker_exchange_assoc, hend, CartesianMonoidalCategory.whiskerRight_fst]
    · simp only [top, bottom, Category.assoc, IsPushout.inr_desc_assoc,
        Functor.PushoutObjObj.inr_ι_assoc]
      change fst P coherentIso ≫ a ≫ p = (a ▷ coherentIso) ≫ (p ▷ coherentIso) ≫ H
      rw [← comp_whiskerRight_assoc, show a ≫ p = b ≫ i from pullback.condition,
        comp_whiskerRight_assoc, hrel, CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
  obtain ⟨l⟩ := ((hp po.ι (categoricalAnodyneExtensions_pushoutObjObjι po (.inr he))).sq_hasLift
    sq).exists_lift
  have lEnd : lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ l.l = 𝟙 X := by
    rw [show lift (𝟙 X) (SSet.const coherentIso.x₁) =
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : X ⟶ Δ[0]) ≫ po.inl ≫ po.ι by
        rw [po.inl_ι]
        apply CartesianMonoidalCategory.hom_ext <;> simp [e, SSet.comp_const],
      Category.assoc, Category.assoc po.inl, l.fac_left]
    simp [top]
  let start := lift (𝟙 X) (SSet.const coherentIso.x₀)
  have hStart : (start ≫ l.l) ≫ p = (p ≫ r) ≫ i := by
    rw [Category.assoc, l.fac_right]
    change (start ≫ (p ▷ coherentIso)) ≫ H = _
    rw [show start ≫ (p ▷ coherentIso) =
      p ≫ lift (𝟙 B) (SSet.const coherentIso.x₀) by
        apply CartesianMonoidalCategory.hom_ext <;> simp [start, SSet.comp_const],
      Category.assoc, h₀, Category.assoc]
  let ret : X ⟶ P := pullback.lift (start ≫ l.l) (p ≫ r) hStart
  have hLiftRel : (a ▷ coherentIso) ≫ l.l = fst P coherentIso ≫ a := by
    change ((curriedTensor SSet).map a).app coherentIso ≫ l.l = _
    rw [← po.inr_ι, Category.assoc, l.fac_left]
    exact po.isPushout.inr_desc _ _ _
  have hRet : a ≫ ret = 𝟙 P := by
    apply (cancel_mono a).1
    rw [Category.id_comp, Category.assoc]
    change a ≫ ret ≫ pullback.fst p i = a
    dsimp only [ret]
    rw [pullback.lift_fst, ← Category.assoc,
      show a ≫ start = lift (𝟙 P) (SSet.const coherentIso.x₀) ≫ (a ▷ coherentIso) by
        apply CartesianMonoidalCategory.hom_ext <;> simp [start, SSet.comp_const],
      Category.assoc, hLiftRel, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  exact (categoricalEquivalences_of_coherentDeformationRetraction hRet l.l
    (pullback.lift_fst _ _ _).symm lEnd).2

private theorem categoricalEquivalences_pullback_fst_of_quasicategories
    {X T S : SSet.{u}} [T.Quasicategory] [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) {j : T ⟶ S}
    (hj : categoricalEquivalences j) : categoricalEquivalences (pullback.fst p j) := by
  obtain ⟨B, hB, s, r, t, hs, hst, hr, ht⟩ := hj.exists_brownFactorization
  let : B.Quasicategory := hB
  have hSection : categoricalAnodyneExtensions s := by
    refine ⟨mono_of_mono_fac hs, categoricalEquivalences.of_postcomp s r
      (categoricalEquivalence_of_rlp_monomorphisms hr) ?_⟩
    rw [hs]
    exact categoricalEquivalences.id_mem _
  let : Mono s := hSection.1
  obtain ⟨ret, _, H, h₀, h₁, hrel⟩ :=
    exists_coherentDeformationRetraction_of_categoricalAnodyneExtension hSection
  let q := pullback.snd p t
  have hq : IsCartesianFibration q := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback p t) hp
  have hPull := categoricalEquivalences_pullback_fst_of_deformation
    hq.categoricalFibrations_of_arbitrary_base ret H h₀ h₁ hrel
  have hTriv := categoricalEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback p t).flip ht)
  rw [← hst, ← pullbackLeftPullbackSndIso_inv_fst p t s]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hPull hTriv)

/-- **HTT Proposition 3.3.1.3.** Pulling a categorical equivalence back along a Cartesian
fibration gives a categorical equivalence on the actual total spaces, over any simplicial base. -/
theorem IsCartesianFibration.isCategoricalEquivalence_pullback_fst
    {X T S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    {j : T ⟶ S} (hj : SimplicialMap.IsCategoricalEquivalence j) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p j) := by
  let i := quasicategoryReplacementUnit.app S
  let k := quasicategoryReplacementUnit.app T
  let j' := quasicategoryReplacement.map j
  have hi := innerAnodyneExtensions_quasicategoryReplacementUnit S
  have hk := innerAnodyneExtensions_quasicategoryReplacementUnit T
  obtain ⟨Y, q, hq, hqS, f, hFib⟩ := hp.exists_extension_of_innerAnodyne hi
  let qS := pullback.snd q i
  let m : X ⟶ pullback q i := f.left.hom
  let w : m ≫ qS = p := congrArg MarkedSSet.Hom.hom (Over.w f)
  have hPreserves (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCartesianEdge p e) :
      IsCartesianEdge qS (e ≫ m) := f.left.map_mem he
  have compare {V : SSet.{u}} {a : V ⟶ S} {m : V ⟶ pullback q i} (hm : m ≫ qS = a)
      (ha : IsCartesianFibration a)
      (hedge : ∀ e : (Δ[1] : SSet.{u}) ⟶ V, IsCartesianEdge a e →
        IsCartesianEdge qS (e ≫ m))
      (hfib : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hm v)) :
      SimplicialMap.IsCategoricalEquivalence m ∧
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hm j) := by
    subst a
    exact ⟨categoricalEquivalence_of_cartesianFibration_vertexFibers m qS ha hqS hedge
      (fun v ↦ hfib (SSet.const v)),
      categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers m qS j
        ha hqS hedge (fun v ↦ hfib (SSet.const v))⟩
  obtain ⟨hTotal, hBaseChange⟩ := compare w hp hPreserves hFib
  have hRight := hTotal.comp (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration_of_innerAnodyne
    hq hi)
  have hj' : categoricalEquivalences j' :=
    (categoricalEquivalences_quasicategoryReplacement_map_iff j).2 hj.categoricalEquivalences
  have hqT := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q j') hq
  have hAcross : SimplicialMap.IsCategoricalEquivalence (pullback.fst q (j ≫ i)) := by
    let e := pullback.congrHom (f₁ := q) rfl (quasicategoryReplacementUnit.naturality j)
    have he : e.hom ≫ pullback.fst q (k ≫ j') = pullback.fst q (j ≫ i) := by
      simp [e, i, k, j']
    rw [← he, ← pullbackLeftPullbackSndIso_inv_fst q j' k, ← Category.assoc]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso (e.hom ≫
      (pullbackLeftPullbackSndIso q j' k).inv)).comp
      ((isCategoricalEquivalence_pullback_fst_of_isCartesianFibration_of_innerAnodyne hqT hk).comp
        (.of_categoricalEquivalences _
          (categoricalEquivalences_pullback_fst_of_quasicategories hq hj')))
  let e := pullbackLeftPullbackSndIso q i j
  have hLeft := (hBaseChange.comp (.of_isIso e.hom)).comp hAcross
  have hSquare : (baseChangeMap w j ≫ e.hom) ≫ pullback.fst q (j ≫ i) =
      pullback.fst p j ≫ m ≫ pullback.fst q i := by
    rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst q i j, ← Category.assoc,
      baseChangeMap_fst w j, Category.assoc]
  rw [hSquare] at hLeft
  exact hRight.of_postcomp hLeft

end HigherToposTheory
