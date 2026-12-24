module

public import HigherToposTheory.Chapter5.PathsOver
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Kan fibrations equivalent to a given map

Let `B` be a Kan complex. A map `H ⟶ B` can be replaced by a Kan fibration `E ⟶ B` along a homotopy
equivalence `H ⟶ E`. Two such replacements are homotopy equivalent over `B`, in a way compatible
with the maps from `H` up to homotopy (`exists_equivalence_over_of_replacements`). At each point of
`H` this homotopy is an edge over a constant path of `B`. So the fibre of `E ⟶ B` is a model of the
homotopy fibre of `H ⟶ B` which does not depend on the choice of `E`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem trivialKanFibrations_of_equivalence {X S : SSet.{u}} [X.KanComplex] [S.KanComplex]
    {f : X ⟶ S} [Fibration f] (h : categoricalEquivalences f) : trivialKanFibrations f := by
  have hf : IsLeftFibration f := by
    intro n i hi
    exact (SSet.modelCategoryQuillen.fibration_iff f).1 inferInstance _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  have hcf : SSet.categoricalFibrations f :=
    (SSet.categoricalFibrations_iff_quasicategoryIsofibrations f).2
      (quasicategoryIsofibrations_of_isLeftFibration hf)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hcf, h⟩

private theorem categoricalEquivalences_of_anodyne {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {i : X ⟶ Y} (hi : anodyneExtensions i) : categoricalEquivalences i :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan i).2
    (homotopyInverse_of_anodyne_comparison (i := 𝟙 X) (anodyneExtensions.id_mem X) hi i
      (Category.id_comp i))

/-- A map of Kan complexes is an equivalence followed by a Kan fibration. -/
theorem exists_replacement_by_kanFibration {H B : SSet.{u}} [H.KanComplex] [B.KanComplex]
    (f : H ⟶ B) : ∃ (E : SSet.{u}) (k : H ⟶ E) (p : E ⟶ B),
      Fibration p ∧ categoricalEquivalences k ∧ k ≫ p = f := by
  let F := factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp
    SSet.modelCategoryQuillen.J.rlp f
  have : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  have : F.Z.KanComplex := isFibrant_of_fibration F.p
  exact ⟨F.Z, F.i, F.p, inferInstance, categoricalEquivalences_of_anodyne F.hi, F.fac⟩

/-- **Uniqueness of the replacement by a Kan fibration.** Let `k : H ⟶ E` and `l : H ⟶ G` be
homotopy equivalences of Kan complexes over a Kan complex `B`, where `E` and `G` are Kan fibrations
over `B`. There is a homotopy equivalence `d : E ⟶ G` over `B` such that `k ≫ d` is homotopic to
`l`. At each point of `H` the two maps are joined by an edge over a constant path. -/
theorem exists_equivalence_over_of_replacements {H E G B : SSet.{u}} [H.KanComplex] [B.KanComplex]
    {p : E ⟶ B} {q : G ⟶ B} [Fibration p] [Fibration q] {k : H ⟶ E} {l : H ⟶ G}
    (hk : categoricalEquivalences k) (hl : categoricalEquivalences l) (h : k ≫ p = l ≫ q) :
    ∃ d : E ⟶ G, categoricalEquivalences d ∧ d ≫ q = p ∧
      toKanHomotopyCategory.map (k ≫ d) = toKanHomotopyCategory.map l ∧
      ∀ v : (Δ[0] : SSet.{u}) ⟶ H, PathOver q (constPath (v ≫ k ≫ p)) (v ≫ k ≫ d) (v ≫ l) := by
  have : E.KanComplex := isFibrant_of_fibration p
  have : G.KanComplex := isFibrant_of_fibration q
  have := kanFibration_pullback_fst p q
  have := kanFibration_pullback_snd p q
  have : (pullback p q).KanComplex := isFibrant_of_fibration (pullback.fst p q)
  let F := factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.rlp
    (pullback.lift k l h)
  have : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  have : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hi : categoricalEquivalences F.i := categoricalEquivalences_of_anodyne F.hi
  have h₁ : F.i ≫ F.p ≫ pullback.fst p q = k := by
    rw [← Category.assoc, F.fac, pullback.lift_fst]
  have h₂ : F.i ≫ F.p ≫ pullback.snd p q = l := by
    rw [← Category.assoc, F.fac, pullback.lift_snd]
  have e₁ : categoricalEquivalences (F.p ≫ pullback.fst p q) :=
    categoricalEquivalences.of_precomp _ _ hi (by rwa [h₁])
  have e₂ : categoricalEquivalences (F.p ≫ pullback.snd p q) :=
    categoricalEquivalences.of_precomp _ _ hi (by rwa [h₂])
  have ht := trivialKanFibrations_of_equivalence e₁
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ht
  have hs' : categoricalEquivalences s :=
    categoricalEquivalences.of_postcomp _ _ e₁ (by rw [hs]; exact categoricalEquivalences.id_mem _)
  refine ⟨s ≫ F.p ≫ pullback.snd p q, categoricalEquivalences.comp_mem _ _ hs' e₂, ?_, ?_,
    fun v ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition]
    simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ p) hs
  · have : IsIso (toKanHomotopyCategory.map (F.p ≫ pullback.fst p q)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 e₁)
    have h₃ : toKanHomotopyCategory.map (k ≫ s) = toKanHomotopyCategory.map F.i := by
      rw [← cancel_mono (toKanHomotopyCategory.map (F.p ≫ pullback.fst p q)), ← Functor.map_comp,
        ← Functor.map_comp, h₁, Category.assoc, hs, Category.comp_id]
    rw [← Category.assoc, Functor.map_comp, h₃, ← Functor.map_comp, h₂]
  · have h₄ : PathOver (F.p ≫ pullback.fst p q) (constPath (v ≫ k)) (v ≫ k ≫ s) (v ≫ F.i) :=
      pathOver_of_trivialKanFibrations ht
        (by rw [δ_one_constPath, Category.assoc, Category.assoc, hs, Category.comp_id])
        (by rw [δ_zero_constPath, Category.assoc, h₁])
    have h₅ := h₄.map (r' := q) (g := F.p ≫ pullback.snd p q) (m := p)
      (by rw [Category.assoc, Category.assoc, pullback.condition])
    simp only [Category.assoc, h₂] at h₅ ⊢
    exact h₅

/-- Homotopy equivalent Kan fibrations over `B` have homotopy equivalent pullbacks. -/
theorem categoricalEquivalences_pullbackMap_of_kanFibrations {E G B T : SSet.{u}} [B.KanComplex]
    [T.KanComplex] {p : E ⟶ B} {q : G ⟶ B} [Fibration p] [Fibration q] {d : E ⟶ G}
    (hd : categoricalEquivalences d) (h : d ≫ q = p) (t : T ⟶ B) :
    categoricalEquivalences (pullback.lift (f := q) (g := t) (pullback.fst p t ≫ d)
      (pullback.snd p t) (by rw [Category.assoc, h, pullback.condition])) := by
  have : E.KanComplex := isFibrant_of_fibration p
  have : G.KanComplex := isFibrant_of_fibration q
  have := kanFibration_pullback_snd p t
  have := kanFibration_pullback_snd q t
  have : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  have : (pullback q t).KanComplex := isFibrant_of_fibration (pullback.snd q t)
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations d h t
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hd))

end HigherToposTheory
