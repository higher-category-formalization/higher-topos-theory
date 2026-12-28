module

public import HigherToposTheory.Chapter7.DisjointEtaleRepresentedTests
public import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import HigherToposTheory.Chapter1.KanJoyalLocalization
import all HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
import all HigherToposTheory.Chapter7.SplitHypercoverResolution

/-! A moving refinement collapses two genuine components in the same geometric fiber. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory HypercoverIndex StrictLocalLifting SplitHypercoverResolution
open HigherToposTheory.HypercoverZeroTensor
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

private abbrev Copies := ULift.{u} Bool

private abbrev chartZero (a : OriginalHypercover K) (i : I) :=
  ((originalSummandDiagram K i).obj a).obj (op ⦋0⦌)

omit [∀ i, IsSepClosed (K i)] in
private theorem codiscreteProjection_local (a : OriginalHypercover K) :
    StrictLocalAcyclic (smallAffineTopology K) (presheafTensorFst a.obj.left (nerve (Codiscrete Copies))) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T x y h
  let f := (presheafTensorFst a.obj.left (nerve (Codiscrete Copies))).app (op T)
  have hf : trivialKanFibrations f := SSet.trivialKanFibration_fst_nerveCodiscrete _ Copies
  let sq : CommSq x (SSet.boundary n).ι f y := ⟨h⟩
  have : sq.HasLift := (trivialKanFibrations_iff f).mp hf n |>.sq_hasLift sq
  refine ⟨⊤, (smallAffineTopology K).top_mem T, fun V g _ ↦ ⟨sq.lift ≫
    (presheafTensor a.obj.left (nerve (Codiscrete Copies))).map g.op, ?_, ?_⟩⟩
  · rw [CommSq.fac_left_assoc]
  · rw [Category.assoc, NatTrans.naturality, CommSq.fac_right_assoc]

/-- A literal representative of the compared classical test still reads the
two distinct source labels of the moving collapse. -/
theorem exists_originalClassicalTestCollapse (a : OriginalHypercover K) (i : I)
    (x : ((originalSummandDiagram K i).obj a).obj (op ⦋0⦌)) :
    ∃ (b : OriginalHypercover K) (r : b ⟶ a)
      (z w : ((originalSchemeComponents K).obj b).obj (op ⦋0⦌))
      (Y : KanCat.{u}) (f : colimit b.obj.left ⟶ Y.obj),
      z ≠ w ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) z =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) w =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ ∧
        (schemeToAffineColimit K b).app (op ⦋0⦌) z ≠ (schemeToAffineColimit K b).app (op ⦋0⦌) w ∧
        (colimMap r.hom.left).app (op ⦋0⦌) ((schemeToAffineColimit K b).app (op ⦋0⦌) z) =
          (colimMap r.hom.left).app (op ⦋0⦌) ((schemeToAffineColimit K b).app (op ⦋0⦌) w) ∧
        (schemeToAffineColimit K b ≫ f).app (op ⦋0⦌) z ≠
          (schemeToAffineColimit K b ≫ f).app (op ⦋0⦌) w ∧
        (originalClassicalTestComparison K Y).app (op (of.{u} b))
          (zeroTensorClass (presheafTensorFst b.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _ f)) =
            toKanHomotopyCategory.map (schemeToAffineColimit K b ≫ f) := by
  let N : SSet.{u} := nerve (Codiscrete Copies)
  have hN : N.KanComplex := by
    apply (HomotopicalAlgebra.isFibrant_iff _).2
    apply (HomotopicalAlgebra.fibration_iff _).2
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    intro _ _ g hg
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
    obtain ⟨n, ⟨j⟩⟩ := hg
    exact rlp_terminal_from_nerveCodiscrete Copies _ (monomorphisms.infer_property _)
  let Y : KanCat.{u} := ⟨N, hN⟩
  let B := presheafTensor a.obj.left N
  let p := presheafTensorFst a.obj.left N
  let b := ofAugmentation (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))
    (toBase B ≫ p ≫ a.obj.hom)
    (isSplitHypercover_toBase_comp (smallAffineTopology K) _ ((codiscreteProjection_local K a).comp a.property.1.1))
  let r : b ⟶ a := ObjectProperty.homMk (Over.homMk (toBase B ≫ p) (Category.assoc _ _ _))
  let T := smallAffineSummand K i
  have lift (v : N _⦋0⦌) : ∃ y : chartZero K b i, ((toBase B).app (op T)).app (op ⦋0⦌) y = (x, v) := by
    let e : Limits.IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) := by
      rw [SSet.boundary_zero]
      exact Subcomplex.isInitialBot
    let q : (B.obj (op T)) _⦋0⦌ := (x, v)
    obtain ⟨l, _, hl⟩ := exists_toBase_lift (B := B)
      (T := T) (n := 0) (e.to _) (SSet.yonedaEquiv.symm q) SSet.boundary.hom_ext₀
    have hq := (SSet.yonedaEquiv_comp l ((toBase B).app (op T))).symm.trans
      ((congrArg SSet.yonedaEquiv hl).trans (Equiv.apply_symm_apply _ _))
    exact ⟨SSet.yonedaEquiv l, hq⟩
  let v (j : Bool) : N _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk (ULift.up j))
  obtain ⟨y₀, hy₀⟩ := lift (v false)
  obtain ⟨y₁, hy₁⟩ := lift (v true)
  let z := originalSchemeLabel K b (op ⦋0⦌) ⟨i, y₀⟩
  let w := originalSchemeLabel K b (op ⦋0⦌) ⟨i, y₁⟩
  let sndToN : B ⟶ (Functor.const _).obj N :=
    { app := fun V ↦ snd (a.obj.left.obj V) N
      naturality := fun _ _ _ ↦ by rfl }
  let f : colimit b.obj.left ⟶ N := colimit.desc b.obj.left (Cocone.mk N (toBase B ≫ sndToN))
  have readback (y : chartZero K b i) (v : N _⦋0⦌)
      (hy : ((toBase B).app (op T)).app (op ⦋0⦌) y = (x, v)) :
      f.app (op ⦋0⦌) ((schemeToAffineColimit K b).app (op ⦋0⦌)
        (originalSchemeLabel K b (op ⦋0⦌) ⟨i, y⟩)) = v := by
    rw [schemeToAffineColimit_label]
    have h : colimit.ι b.obj.left (op T) ≫ f = (toBase B ≫ sndToN).app (op T) := by
      change colimit.ι b.obj.left (op T) ≫ colimit.desc _ (Cocone.mk N (toBase B ≫ sndToN)) = _
      exact colimit.ι_desc _ _
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y
    exact h'.trans (congrArg Prod.snd hy)
  have hne : v false ≠ v true := fun h ↦ Bool.false_ne_true
    (congrArg (fun d ↦ ((nerveEquiv d).as : Copies).down) h)
  have htest : (schemeToAffineColimit K b ≫ f).app (op ⦋0⦌) z ≠
      (schemeToAffineColimit K b ≫ f).app (op ⦋0⦌) w :=
    fun h ↦ hne ((readback y₀ _ hy₀).symm.trans (h.trans (readback y₁ _ hy₁)))
  have hpair : (schemeToAffineColimit K b).app (op ⦋0⦌) z ≠
      (schemeToAffineColimit K b).app (op ⦋0⦌) w :=
    fun h ↦ htest (congrArg (fun v ↦ f.app (op ⦋0⦌) v) h)
  have image (y : chartZero K b i) (v : N _⦋0⦌)
      (hy : ((toBase B).app (op T)).app (op ⦋0⦌) y = (x, v)) :
      ((originalSchemeComponents K).map r).app (op ⦋0⦌) (originalSchemeLabel K b (op ⦋0⦌) ⟨i, y⟩) =
        originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ := by
    rw [originalSchemeLabel_refinement]
    exact congrArg (fun q ↦ originalSchemeLabel K a (op ⦋0⦌) ⟨i, q.1⟩) hy
  refine ⟨b, r, z, w, Y, f, fun h ↦ hpair (congrArg (fun z ↦ (schemeToAffineColimit K b).app _ z) h),
    image y₀ _ hy₀, image y₁ _ hy₁, hpair, ?_, htest, originalClassicalTestComparison_class K Y b f⟩
  have h := (schemeToAffineColimit_naturality K r).symm
  have h' (y) := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y
  exact (h' z).trans ((congrArg (fun y ↦ (schemeToAffineColimit K a).app _ y)
    ((image y₀ _ hy₀).trans (image y₁ _ hy₁).symm)).trans (h' w).symm)

/-- Two degree-zero components remain distinct in the affine colimit until the
original refinement sends them to the same specified chart vertex. -/
theorem exists_originalComponentCollapse_affine (a : OriginalHypercover K) (i : I)
    (x : ((originalSummandDiagram K i).obj a).obj (op ⦋0⦌)) :
    ∃ (b : OriginalHypercover K) (r : b ⟶ a)
      (z w : ((originalSchemeComponents K).obj b).obj (op ⦋0⦌)),
      z ≠ w ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) z =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) w =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ ∧
        (schemeToAffineColimit K b).app (op ⦋0⦌) z ≠ (schemeToAffineColimit K b).app (op ⦋0⦌) w ∧
        (colimMap r.hom.left).app (op ⦋0⦌) ((schemeToAffineColimit K b).app (op ⦋0⦌) z) =
          (colimMap r.hom.left).app (op ⦋0⦌) ((schemeToAffineColimit K b).app (op ⦋0⦌) w) := by
  obtain ⟨b, r, z, w, _, _, hne, hz, hw, hpair, hcollapse, _, _⟩ :=
    exists_originalClassicalTestCollapse K a i x
  exact ⟨b, r, z, w, hne, hz, hw, hpair, hcollapse⟩

/-- Over every specified original chart vertex there is a moving scheme-component collapse. -/
theorem exists_originalComponentCollapse (a : OriginalHypercover K) (i : I)
    (x : ((originalSummandDiagram K i).obj a).obj (op ⦋0⦌)) :
    ∃ (b : OriginalHypercover K) (r : b ⟶ a)
      (z w : ((originalSchemeComponents K).obj b).obj (op ⦋0⦌)),
      z ≠ w ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) z =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ ∧
        ((originalSchemeComponents K).map r).app (op ⦋0⦌) w =
          originalSchemeLabel K a (op ⦋0⦌) ⟨i, x⟩ := by
  obtain ⟨b, r, z, w, hne, hz, hw, _, _⟩ := exists_originalComponentCollapse_affine K a i x
  exact ⟨b, r, z, w, hne, hz, hw⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
