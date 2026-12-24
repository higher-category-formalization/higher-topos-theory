module

public import HigherToposTheory.Chapter1.ReedyStage.Filtration
public import HigherToposTheory.Chapter1.ReedyStage.Square
public import HigherToposTheory.Chapter1.ReedyStage.WordLifts
public import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
public import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import all HigherToposTheory.Chapter1.ReedyStage.Filtration
import all HigherToposTheory.Chapter1.ReedyStage.Square
import all HigherToposTheory.Chapter1.ReedyStage.WordLifts

/-!
# The corrected Reedy stage homotopy pushout

HTT Proposition A.2.9.14 (April 2017, PDF pp. 855–859). The proof uses the stage-local hypothesis from [source erratum #2852](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2852).
-/

@[expose] public section

section

open CategoryTheory Limits
open scoped Simplicial HomotopicalAlgebra

universe u

namespace HigherToposTheory.ReedyStage

theorem categoricalEquivalence_of_attachment
    {I : Type u} {K L : I → SSet.{u}} (b : ∀ i, K i ⟶ L i)
    {X Y : SSet.{u}} {j : X ⟶ Y} (k : ∀ i, K i ⟶ X) (l : ∀ i, L i ⟶ Y)
    (hMono : Mono (Limits.Sigma.map b)) (hb : ∀ i, SSet.categoricalEquivalences (b i))
    (po : IsPushout (Limits.Sigma.map b) (Limits.Sigma.desc k) (Limits.Sigma.desc l) j) :
    SSet.categoricalEquivalences j :=
  (SSet.categoricalAnodyneExtensions_of_isPushout po
    ⟨hMono, SSet.categoricalEquivalences_sigmaMap b hb⟩).2

end HigherToposTheory.ReedyStage

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial HomotopicalAlgebra

namespace HigherToposTheory.ReedyStage

universe u

noncomputable def evaluatedCoproduct {I : Type u} (K : I → SSet.{u})
    (d : SimplexCategoryᵒᵖ) : (Σ i, (K i).obj d) ≅ (∐ K).obj d :=
  (Types.coproductIso (fun i ↦ (K i).obj d)).symm ≪≫
    (PreservesCoproduct.iso ((evaluation _ _).obj d) K).symm

private theorem evaluatedCoproduct_mk {I : Type u} (K : I → SSet.{u})
    (d : SimplexCategoryᵒᵖ) (i : I) (x : (K i).obj d) :
    (evaluatedCoproduct K d).hom ⟨i, x⟩ = (Limits.Sigma.ι K i).app d x := by
  change (sigmaComparison ((evaluation _ _).obj d) K)
    ((Types.coproductIso (fun i ↦ (K i).obj d)).inv ⟨i, x⟩) = _
  rw [Types.coproductIso_mk_comp_inv_apply]
  exact ConcreteCategory.congr_hom (ι_comp_sigmaComparison ((evaluation _ _).obj d) K i) x

private theorem evaluatedCoproduct_map {I : Type u} {K L : I → SSet.{u}}
    (b : ∀ i, K i ⟶ L i) (d : SimplexCategoryᵒᵖ) (i : I) (x : (K i).obj d) :
    (Limits.Sigma.map b).app d ((evaluatedCoproduct K d).hom ⟨i, x⟩) =
      (evaluatedCoproduct L d).hom ⟨i, (b i).app d x⟩ := by
  rw [evaluatedCoproduct_mk, evaluatedCoproduct_mk]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Sigma.ι_map b i) d) x

private theorem evaluatedCoproduct_desc {I : Type u} {K : I → SSet.{u}} {X : SSet.{u}}
    (b : ∀ i, K i ⟶ X) (d : SimplexCategoryᵒᵖ) (i : I) (x : (K i).obj d) :
    (Limits.Sigma.desc b).app d ((evaluatedCoproduct K d).hom ⟨i, x⟩) = (b i).app d x := by
  rw [evaluatedCoproduct_mk]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Sigma.ι_comp_desc b i) d) x

private theorem sigmaMap_mono_sSet {I : Type u} {K L : I → SSet.{u}}
    (b : ∀ i, K i ⟶ L i) (hb : ∀ i, Mono (b i)) : Mono (Limits.Sigma.map b) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  obtain ⟨⟨i, a⟩, rfl⟩ := (isIso_iff_bijective (evaluatedCoproduct K d).hom).1 inferInstance |>.2 x
  obtain ⟨⟨j, c⟩, rfl⟩ := (isIso_iff_bijective (evaluatedCoproduct K d).hom).1 inferInstance |>.2 y
  rw [evaluatedCoproduct_map, evaluatedCoproduct_map] at h
  have e := (mono_iff_injective (evaluatedCoproduct L d).hom).1 inferInstance h
  have eqi : i = j := congrArg Sigma.fst e
  subst j
  have ea := (Sigma.mk.inj_iff.mp e).2
  have em : Mono ((b i).app d) := (NatTrans.mono_iff_mono_app _).1 (hb i) d
  rw [(mono_iff_injective ((b i).app d)).1 em (eq_of_heq ea)]

end HigherToposTheory.ReedyStage

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

set_option backward.isDefEq.respectTransparency false in
/-- The original word cells attach to the previous string stage by a strict pushout. -/
theorem stringStage_succ_isPushout (n : ℕ)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    IsPushout (Limits.Sigma.map (fun fs : F.SuccessorWords β n ↦ F.wordBoundaryMap β fs.1))
      (Limits.Sigma.desc (fun fs : F.SuccessorWords β n ↦ F.successorBoundaryLeg β fs hId))
      (Limits.Sigma.desc (fun fs : F.SuccessorWords β n ↦ F.successorCellLeg β fs hId))
      (F.successorInclusion β n) := by
  let K (fs : F.SuccessorWords β n) := F.wordBoundary β fs.1
  let L (fs : F.SuccessorWords β n) := F.wordCell β fs.1
  let m : ∀ fs, K fs ⟶ L fs := fun fs ↦ F.wordBoundaryMap β fs.1
  let t := Limits.Sigma.desc (fun fs : F.SuccessorWords β n ↦ F.successorBoundaryLeg β fs hId)
  let l := Limits.Sigma.map m
  let r := F.successorInclusion β n
  let b := Limits.Sigma.desc (fun fs : F.SuccessorWords β n ↦ F.successorCellLeg β fs hId)
  let p := (F.stringStage β n).ι
  let k := (F.stringStage β (n + 1)).ι
  have hp : r ≫ k = p := SSet.Subcomplex.homOfLE_ι (F.stringStage_mono β (Nat.le_succ n))
  have hcomm : t ≫ p = l ≫ b ≫ k := by
    calc
      t ≫ p = (t ≫ r) ≫ k := by rw [Category.assoc, hp]
      _ = (l ≫ b) ≫ k :=
        congrArg (fun f ↦ f ≫ k) (F.successorSquare β n hId).w.symm
      _ = _ := Category.assoc _ _ _
  let : Mono l := sigmaMap_mono_sSet m (fun fs ↦ F.wordBoundaryMap_mono β fs.1)
  apply IsPushout.of_forall_isPushout_app
  rintro ⟨⟨j⟩⟩
  let d := op ⦋j⦌
  let b' := (b ≫ k).app d
  have appMono {X Y : SSet.{u}} (g : X ⟶ Y) [Mono g] : Mono (g.app d) :=
    (NatTrans.mono_iff_mono_app _).1 inferInstance d
  let : Mono (l.app d) := appMono l
  let : Mono (p.app d) := appMono p
  let : Mono (k.app d) := appMono k
  let E := evaluatedCoproduct L d
  have surj : Function.Surjective E.hom := (isIso_iff_bijective E.hom).1 inferInstance |>.2
  have hb (fs : F.SuccessorWords β n) (z : (L fs).obj d) :
      b' (E.hom ⟨fs, z⟩) = (F.wordCellMap β fs.1).app d z := by
    change k.app d (b.app d (E.hom ⟨fs, z⟩)) = _
    rw [evaluatedCoproduct_desc]
    rfl
  have hl (fs : F.SuccessorWords β n) (z : (L fs).obj d) :
      E.hom ⟨fs, z⟩ ∈ Set.range (l.app d) ↔ z ∈ Set.range ((m fs).app d) := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨⟨gs, w⟩, rfl⟩ :=
        (isIso_iff_bijective (evaluatedCoproduct K d).hom).1 inferInstance |>.2 x
      rw [evaluatedCoproduct_map] at hx
      have e := (mono_iff_injective E.hom).1 inferInstance hx
      have eg : gs = fs := congrArg Sigma.fst e
      subst gs
      exact ⟨w, eq_of_heq (Sigma.mk.inj_iff.mp e).2⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(evaluatedCoproduct K d).hom ⟨fs, w⟩, evaluatedCoproduct_map m d fs w⟩
  have pb : IsPullback (t.app d) (l.app d) (p.app d) b' := by
    rw [Types.isPullback_iff]
    refine ⟨NatTrans.congr_app hcomm d, fun _ _ e ↦ (mono_iff_injective (l.app d)).1 inferInstance e.2, ?_⟩
    intro x y e
    obtain ⟨⟨fs, z⟩, rfl⟩ := surj y
    have hz : (F.wordCellMap β fs.1).app d z ∈ (F.stringStage β n).obj d := by
      rw [← hb, ← e]
      exact x.2
    change z ∈ (SSet.Subcomplex.preimage (F.stringStage β n) (F.wordCellMap β fs.1)).obj d at hz
    rw [F.wordBoundary_preimage β fs.2.2 fs.2.1 hId] at hz
    obtain ⟨w, hw⟩ := (hl fs z).2 hz
    refine ⟨w, (mono_iff_injective (p.app d)).1 inferInstance ?_, hw⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hcomm d) w).trans
      ((congrArg (fun y ↦ b' y) hw).trans e.symm)
  let e := F.successorComplementEquiv β n j hId
  apply IsPushout.flip
  refine Types.isPushout_of_isPullback_of_mono pb (NatTrans.congr_app hp d) rfl ?_ ?_
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨σ, hσ⟩
    classical
    by_cases he : σ ∈ (F.stringStage β n).obj d
    · exact Or.inl ⟨⟨σ, he⟩, rfl⟩
    · obtain ⟨⟨⟨fs, z⟩, _⟩, hz⟩ := e.surjective ⟨⟨σ, hσ⟩, he⟩
      refine Or.inr ⟨E.hom ⟨fs, z⟩, Subtype.ext ?_⟩
      exact (hb fs z).trans (congrArg (fun w ↦ w.1.1) hz)
  · intro x y hx hy he
    obtain ⟨⟨fs, z⟩, rfl⟩ := surj x
    obtain ⟨⟨gs, w⟩, rfl⟩ := surj y
    rw [hb, hb] at he
    have ez : z ∉ Set.range ((m fs).app d) := fun h ↦ hx ((hl fs z).2 h)
    have ew : w ∉ Set.range ((m gs).app d) := fun h ↦ hy ((hl gs w).2 h)
    have hzw : e ⟨⟨fs, z⟩, ez⟩ = e ⟨⟨gs, w⟩, ew⟩ := Subtype.ext (Subtype.ext he)
    exact congrArg (fun a ↦ E.hom a.val) (e.injective hzw)

theorem categoricalEquivalence_successorInclusion (n : ℕ)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    SSet.categoricalEquivalences (F.successorInclusion β n) := by
  refine categoricalEquivalence_of_attachment
    (fun fs : F.SuccessorWords β n ↦ F.wordBoundaryMap β fs.1)
    (fun fs ↦ F.successorBoundaryLeg β fs hId) (fun fs ↦ F.successorCellLeg β fs hId)
    (sigmaMap_mono_sSet _ (fun fs ↦ F.wordBoundaryMap_mono β fs.1)) ?_
    (F.stringStage_succ_isPushout β n hId)
  rintro ⟨_ | ⟨f, fs⟩, hlen, hfs⟩
  · simp at hlen
  · exact F.categoricalEquivalence_wordBoundaryMap β f fs (hfs f (by simp)) hId

/-- HTT Proposition A.2.9.14 with the stage-local correction from source erratum #2852.
The original square of restricted slice joins and filtration stages is a Joyal homotopy
pushout when the distinguished classes contain only identity endomorphisms at the adjoined
object. -/
theorem stage_homotopyPushout
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    letI := joyalModelCategory.{u}
    IsHomotopyPushout (F.stageSquare β) := by
  let : IsIso (F.zeroComparison β) := F.zeroComparison_isIso β
  exact F.stage_homotopyPushout_of_zeroComparison β
    (fun n ↦ F.categoricalEquivalence_successorInclusion β n hId)

end HigherToposTheory.ReedyCategory.GoodFiltration

end
