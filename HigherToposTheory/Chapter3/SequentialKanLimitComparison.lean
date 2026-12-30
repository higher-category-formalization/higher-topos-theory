module

public import HigherToposTheory.Chapter3.SequentialKanResolution
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalMatchingLimit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalMatchingLimit

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open HigherToposTheory.InverseLimitMatching
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A fibration tower with Kan first term has Kan terms at all stages. -/
theorem kanComplex_of_fibrationSequentialStages (F : ℕᵒᵖ ⥤ SSet.{u})
    (h₀ : (F.obj (op 0)).KanComplex)
    (hF : ∀ n, Fibration (sequentialPredecessorMap F n)) :
    ∀ n : ℕ, (F.obj (op n)).KanComplex
  | 0 => h₀
  | n + 1 =>
    let _ : (F.obj (op n)).KanComplex := kanComplex_of_fibrationSequentialStages F h₀ hF n
    let _ : Fibration (sequentialPredecessorMap F n) := hF n
    isFibrant_of_fibration (sequentialPredecessorMap F n)

/-- The matching object at a successor is the original predecessor term. -/
theorem fibration_matchingMap_of_fibrationSequentialStages (F : ℕᵒᵖ ⥤ SSet.{u})
    (h₀ : (F.obj (op 0)).KanComplex)
    (hF : ∀ n, Fibration (sequentialPredecessorMap F n)) :
    ∀ n : ℕ, Fibration (matchingMap F n)
  | 0 => by
    let : IsEmpty (Set.Iio (0 : ℕ))ᵒᵖ := ⟨fun a ↦ Nat.not_lt_zero _ a.unop.property⟩
    let t : IsTerminal (matchingObject F 0) :=
      (isLimitEquivIsTerminalOfIsEmpty SSet.{u} _).1
        (limit.isLimit (InverseLimitMatching.restrict F (Set.Iio 0)))
    exact (isFibrant_iff_of_isTerminal (matchingMap F 0) t).1 h₀
  | n + 1 => by
    let k : Set.Iio (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let t : IsInitial (op k) := IsInitial.ofUniqueHom
      (fun x ↦ (homOfLE (show x.unop ≤ k from Nat.le_of_lt_succ x.unop.property)).op)
      (fun _ _ ↦ Subsingleton.elim _ _)
    let q := limit.π (InverseLimitMatching.restrict F (Set.Iio (n + 1))) (op k)
    let : IsIso q := (limit.isLimit _).isIso_π_app_of_isInitial _ t
    have w : matchingMap F (n + 1) ≫ q = sequentialPredecessorMap F n := matchingMap_π F (n + 1) (op k)
    exact (SSet.modelCategoryQuillen.fibration_iff _).2
      ((SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _ q).1
        ((SSet.modelCategoryQuillen.fibration_iff _).1 (w.symm ▸ hF n)))

theorem geometricWeakEquivalence_limMap_of_fibrationSequentialStages
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (a : F ⟶ G)
    (hF₀ : (F.obj (op 0)).KanComplex) (hG₀ : (G.obj (op 0)).KanComplex)
    (hF : ∀ n, Fibration (sequentialPredecessorMap F n))
    (hG : ∀ n, Fibration (sequentialPredecessorMap G n))
    (ha : ∀ n, simplicialGeometricWeakEquivalences (a.app (op n))) :
    simplicialGeometricWeakEquivalences (limMap a) :=
  geometricWeakEquivalence_of_matchingLimitComparison a (limit.isLimit _) (limit.isLimit _)
    (limMap a) (limMap_π a)
    (kanComplex_of_fibrationSequentialStages F hF₀ hF)
    (kanComplex_of_fibrationSequentialStages G hG₀ hG)
    (fibration_matchingMap_of_fibrationSequentialStages F hF₀ hF)
    (fibration_matchingMap_of_fibrationSequentialStages G hG₀ hG) ha

/-- A levelwise weak-equivalence comparison between refinements computes the
map on the two original limits, using their actual cone maps. The original
outer towers have matching fibrations. The refinement towers can be
resolved with lifts of the three specified maps. -/
theorem geometricWeakEquivalence_of_sequentialLimitRoof
    {A Q U B : ℕᵒᵖ ⥤ SSet.{u}} (a : Q ⟶ A) (c : Q ⟶ U) (b : B ⟶ U)
    (hA₀ : (A.obj (op 0)).KanComplex) (hB₀ : (B.obj (op 0)).KanComplex)
    (hA : ∀ n, Fibration (sequentialPredecessorMap A n))
    (hB : ∀ n, Fibration (sequentialPredecessorMap B n))
    (ha : ∀ n, simplicialGeometricWeakEquivalences (a.app (op n)))
    (hc : ∀ n, simplicialGeometricWeakEquivalences (c.app (op n)))
    (hb : ∀ n, simplicialGeometricWeakEquivalences (b.app (op n)))
    {X : SSet.{u}} (x : X ⟶ limit Q) (e : X ⟶ limit A) (m : X ⟶ limit B)
    (he : simplicialGeometricWeakEquivalences e) (hleft : x ≫ limMap a = e)
    (hright : x ≫ limMap c = m ≫ limMap b) :
    simplicialGeometricWeakEquivalences m := by
  let R := SequentialKanResolution.choose Q
  let T := SequentialKanResolution.choose U
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  obtain ⟨a', ha'⟩ := R.exists_extension a hA₀ hA
  obtain ⟨c', hc'⟩ := R.exists_extension (c ≫ T.inclusion) T.firstKan T.transitionFibration
  let b' := b ≫ T.inclusion
  have hR (n : ℕ) : W (R.inclusion.app (op n)) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions (R.isAnodyne n)
  have hT (n : ℕ) : W (T.inclusion.app (op n)) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions (T.isAnodyne n)
  have Ha (n : ℕ) : W (a'.app (op n)) := by
    apply W.of_precomp (R.inclusion.app (op n)) _ (hR n)
    change W ((R.inclusion ≫ a').app (op n))
    rw [ha']
    exact ha n
  have Hc (n : ℕ) : W (c'.app (op n)) := by
    apply W.of_precomp (R.inclusion.app (op n)) _ (hR n)
    change W ((R.inclusion ≫ c').app (op n))
    rw [hc']
    exact W.comp_mem _ _ (hc n) (hT n)
  have Hb (n : ℕ) : W (b'.app (op n)) := W.comp_mem _ _ (hb n) (hT n)
  have HaL := geometricWeakEquivalence_limMap_of_fibrationSequentialStages a'
    R.firstKan hA₀ R.transitionFibration hA Ha
  have HcL := geometricWeakEquivalence_limMap_of_fibrationSequentialStages c'
    R.firstKan T.firstKan R.transitionFibration T.transitionFibration Hc
  have HbL := geometricWeakEquivalence_limMap_of_fibrationSequentialStages b'
    hB₀ T.firstKan hB T.transitionFibration Hb
  let x' := x ≫ limMap R.inclusion
  have hleft' : x' ≫ limMap a' = e := by
    change (x ≫ lim.map R.inclusion) ≫ lim.map a' = _
    rw [Category.assoc, ← lim.map_comp, ha']
    exact hleft
  have hright' : x' ≫ limMap c' = m ≫ limMap b' := by
    change (x ≫ lim.map R.inclusion) ≫ lim.map c' = m ≫ lim.map (b ≫ T.inclusion)
    rw [Category.assoc, ← lim.map_comp, hc', lim.map_comp, lim.map_comp,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ lim.map T.inclusion) hright
  have hx' : W x' := W.of_postcomp _ _ HaL (hleft'.symm ▸ he)
  exact W.of_postcomp _ _ HbL (hright' ▸ W.comp_mem _ _ hx' HcL)

end
end HigherToposTheory
