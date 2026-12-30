module

public import HigherToposTheory.Chapter2.SimplicialCorrespondences
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter2.InftyCorrespondences.BimoduleCollage
import HigherToposTheory.Chapter2.SimplicialPresheafChangeOfBaseEquivalence
import HigherToposTheory.Chapter4.CoherentRealizationProducts
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter2.OrdinalStraightening
import all HigherToposTheory.Chapter1.SimplicialNerve
import all HigherToposTheory.Chapter5.SpacesDiagramClassification
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter1.DiscreteNerves
import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration

/-!
# Correspondences between ∞-categories and functors into spaces

This module formalizes [HTT Remark 2.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115)
(April 9, 2017, printed p. 97): for small ∞-categories `C` and `D` (`C D : SSet.{u}`,
`[C.Quasicategory]`, `[D.Quasicategory]`), there is a canonical bijection between:

1. Equivalence classes of correspondences from `C` to `D` (`SimplicialCorrespondence C D`,
   HTT Definition 2.3.1.3) up to categorical equivalence over `Δ¹` commuting with both
   endpoint identifications up to equivalence (`SimplicialCorrespondence.Equivalent`), and
2. Equivalence classes of functors `Cᵒᵖ × D ⟶ S`
   (`(SSet.uliftFunctor.{u + 1, u}).obj (C.op ⊗ D) ⟶ spaces.{u}`) up to equivalence in the
   functor ∞-category (`AreHomotopic`).

The theorem `correspondenceToSpacesFunctor_exists_mappingSpace_weakEquiv` identifies the bijection
on vertices as a generalization of Fact 2.3.1.2: for every correspondence `M` from `C` to `D`, the
assigned class has a representative `F` whose value `F(c, d)` admits a weak homotopy equivalence
from the mapping space `Hom_{C[M]}(c, d)` in `coherentRealization.obj M.total`.

The final sentence of HTT Remark 2.3.1.4 (noting that a more precise Quillen equivalence between
certain model categories can be proved, which HTT states will not be needed) is not formalized.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd toUnit)
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-! ## Section 1: Equivalence of correspondences over `Δ¹` -/

namespace SimplicialCorrespondence

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- The strict fiber of a correspondence over vertex `i : Fin 2` is a quasicategory. -/
instance correspondenceFiber_quasicategory (M : SimplicialCorrespondence C D) (i : Fin 2) :
    (correspondenceFiber M.projection i).Quasicategory :=
  quasicategory_of_innerFibration (pullback.snd _ _)

/-- A map of correspondences over `Δ¹` induces a map on each strict endpoint fiber. -/
@[expose]
def fiberMap {M N : SimplicialCorrespondence C D} (f : M.total ⟶ N.total)
    (w : f ≫ N.projection = M.projection) (i : Fin 2) :
    correspondenceFiber M.projection i ⟶ correspondenceFiber N.projection i :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, w, pullback.condition])

@[reassoc (attr := simp)]
theorem fiberMap_fst {M N : SimplicialCorrespondence C D} (f : M.total ⟶ N.total)
    (w : f ≫ N.projection = M.projection) (i : Fin 2) :
    fiberMap f w i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fiberMap_snd {M N : SimplicialCorrespondence C D} (f : M.total ⟶ N.total)
    (w : f ≫ N.projection = M.projection) (i : Fin 2) :
    fiberMap f w i ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[simp]
theorem fiberMap_id (M : SimplicialCorrespondence C D) (i : Fin 2) :
    fiberMap (M := M) (N := M) (𝟙 M.total) (Category.id_comp _) i = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · simp

theorem fiberMap_comp {M N P : SimplicialCorrespondence C D}
    (f : M.total ⟶ N.total) (wf : f ≫ N.projection = M.projection)
    (g : N.total ⟶ P.total) (wg : g ≫ P.projection = N.projection) (i : Fin 2) :
    fiberMap f wf i ≫ fiberMap g wg i =
      fiberMap (f ≫ g) (by rw [Category.assoc, wg, wf]) i := by
  apply pullback.hom_ext
  · simp [Category.assoc]
  · simp

/-- An equivalence between two correspondences from `C` to `D` (HTT Definition 2.3.1.3 &
Remark 2.3.1.4): a categorical equivalence `M.total ⟶ N.total` over `Δ¹` commuting with both
endpoint identifications up to equivalence (`AreHomotopic`). -/
structure Equivalence (M N : SimplicialCorrespondence C D) where
  toFun : M.total ⟶ N.total
  over_projection : toFun ≫ N.projection = M.projection
  isCategoricalEquivalence : SimplicialMap.IsCategoricalEquivalence toFun
  source_comm :
    AreHomotopic (M.sourceIdentification ≫ fiberMap toFun over_projection 0)
      N.sourceIdentification
  target_comm :
    AreHomotopic (M.targetIdentification ≫ fiberMap toFun over_projection 1)
      N.targetIdentification

/-- Reflexivity of correspondence equivalence. -/
def Equivalence.refl (M : SimplicialCorrespondence C D) : Equivalence M M where
  toFun := 𝟙 M.total
  over_projection := Category.id_comp _
  isCategoricalEquivalence := SimplicialMap.IsCategoricalEquivalence.of_isIso _
  source_comm := by
    rw [fiberMap_id, Category.comp_id]
    exact AreHomotopic.refl _
  target_comm := by
    rw [fiberMap_id, Category.comp_id]
    exact AreHomotopic.refl _

/-- Transitivity (composition) of correspondence equivalences. -/
def Equivalence.trans {M N P : SimplicialCorrespondence C D}
    (e₁ : Equivalence M N) (e₂ : Equivalence N P) : Equivalence M P where
  toFun := e₁.toFun ≫ e₂.toFun
  over_projection := by rw [Category.assoc, e₂.over_projection, e₁.over_projection]
  isCategoricalEquivalence := e₁.isCategoricalEquivalence.comp e₂.isCategoricalEquivalence
  source_comm := by
    rw [← fiberMap_comp _ e₁.over_projection _ e₂.over_projection, ← Category.assoc]
    exact (e₁.source_comm.comp_right _).trans e₂.source_comm
  target_comm := by
    rw [← fiberMap_comp _ e₁.over_projection _ e₂.over_projection, ← Category.assoc]
    exact (e₁.target_comm.comp_right _).trans e₂.target_comm

/-- Every invertible edge in `Δ[1]` is constant at its source vertex. -/
private theorem deltaOne_eq_const_of_isIso (e : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (he : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))) :
    e = SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) := by
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he
  let f : Fin 2 →o Fin 2 := stdSimplex.asOrderHom (SSet.yonedaEquiv e)
  let g : Fin 2 →o Fin 2 := stdSimplex.asOrderHom inv.inv.edge
  have h01 : f 0 ≤ f 1 := f.monotone (by decide : (0 : Fin 2) ≤ 1)
  have h10 : f 1 ≤ f 0 := by
    have hsrc : g 0 = f 1 := by
      have hs := congrArg stdSimplex.obj₀Equiv inv.inv.src_eq
      have ht := congrArg stdSimplex.obj₀Equiv (Edge.mk' (SSet.yonedaEquiv e)).tgt_eq
      exact hs.trans ht.symm
    have htgt : g 1 = f 0 := by
      have ht := congrArg stdSimplex.obj₀Equiv inv.inv.tgt_eq
      have hs := congrArg stdSimplex.obj₀Equiv (Edge.mk' (SSet.yonedaEquiv e)).src_eq
      exact ht.trans hs.symm
    rw [← hsrc, ← htgt]
    exact g.monotone (by decide : (0 : Fin 2) ≤ 1)
  have hfeq : f 0 = f 1 := le_antisymm h01 h10
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  have hconst : (SSet.yonedaEquiv (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))) :
      (Δ[1] : SSet.{u}) _⦋1⦌) i = f 0 := by
    change stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = f 0
    have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) =
        (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv e) := by
      rw [SSet.yonedaEquiv_comp]
      have hnat := ConcreteCategory.congr_hom (e.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      exact hnat
    rw [hδ]
    rfl
  rw [hconst]
  fin_cases i
  · rfl
  · exact hfeq.symm

/-- Every correspondence projection `M.projection : M.total ⟶ Δ¹` is a Joyal categorical
fibration (`SSet.categoricalFibrations`). -/
theorem categoricalFibrations_projection (M : SimplicialCorrespondence C D) :
    SSet.categoricalFibrations M.projection := by
  have hTest :
      (∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], SimplicialMap.IsCategoricalEquivalence i →
        HasLiftingProperty i M.projection) := by
    refine (lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges
      M.projection).2 ⟨inferInstance, fun a e ha he ↦ ?_⟩
    have hconst : e = SSet.const (SSet.yonedaEquiv (a ≫ M.projection)) := by
      rw [ha]
      exact deltaOne_eq_const_of_isIso e he
    let l : (Δ[1] : SSet.{u}) ⟶ M.total := SSet.const (SSet.yonedaEquiv a)
    refine ⟨l, ?_, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
    · rw [hconst, SSet.const_comp, SSet.yonedaEquiv_comp]
    · let : M.total.Quasicategory := M.total_quasicategory
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isDegenerateEdge ⟨SSet.yonedaEquiv a, rfl⟩)
  intro A B i hi
  let : Mono i := hi.1
  exact hTest i (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hi.2)

/-- Every equivalence of correspondences admits a homotopy inverse over `Δ¹` respecting both
endpoint identifications, so `Equivalence` is symmetric. -/
theorem Equivalence.exists_symm {M N : SimplicialCorrespondence C D}
    (e : Equivalence M N) : Nonempty (Equivalence N M) := by
  let : ModelCategory SSet.{u} := joyalModelCategory.{u}
  let : M.total.Quasicategory := M.total_quasicategory
  let : N.total.Quasicategory := N.total_quasicategory
  have hFibM : Fibration M.projection :=
    (fibration_iff _).2 (joyalModelCategory_classes.{u}.2.2 ▸ categoricalFibrations_projection M)
  let F := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) e.toFun
  let i : M.total ⟶ F.Z := F.i
  let p : F.Z ⟶ N.total := F.p
  have hi_tc : trivialCofibrations SSet.{u} i := F.hi
  have hp_fib : fibrations SSet.{u} p := F.hp
  have hfac : i ≫ p = e.toFun := F.fac
  have hi_weq : WeakEquivalence i := ((mem_trivialCofibrations_iff i).1 hi_tc).2
  have he_weq : WeakEquivalence e.toFun :=
    (weakEquivalence_iff _).2 ((joyalModelCategory_weakEquivalences_iff e.toFun).2
      e.isCategoricalEquivalence)
  have hp_weq : WeakEquivalence p := by
    have : WeakEquivalence (i ≫ p) := by rwa [hfac]
    exact weakEquivalence_of_precomp_of_fac (f := i) (g := p) (fg := i ≫ p) rfl
  have hp_triv : trivialFibrations SSet.{u} p :=
    (mem_trivialFibrations_iff p).2 ⟨(fibration_iff _).2 hp_fib, hp_weq⟩
  have hp_rlp : (monomorphisms SSet.{u}).rlp p := by
    rw [← joyalModelCategory_classes.{u}.1, cofibrations_rlp]
    exact hp_triv
  have hInitMono : monomorphisms SSet.{u} (initial.to N.total) :=
    monomorphisms.infer_property _
  let sqSec : CommSq (initial.to F.Z) (initial.to N.total) p (𝟙 N.total) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨ls⟩ := ((hp_rlp _ hInitMono).sq_hasLift sqSec).exists_lift
  let s : N.total ⟶ F.Z := ls.l
  have hsp : s ≫ p = 𝟙 N.total := ls.fac_right
  have hProjRlp : (trivialCofibrations SSet.{u}).rlp M.projection := by
    rw [trivialCofibrations_rlp]
    exact (fibration_iff _).1 hFibM
  let sqRet : CommSq (𝟙 M.total) i M.projection (p ≫ N.projection) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, hfac, e.over_projection]⟩
  obtain ⟨lr⟩ := ((hProjRlp _ hi_tc).sq_hasLift sqRet).exists_lift
  let r : F.Z ⟶ M.total := lr.l
  have hir : i ≫ r = 𝟙 M.total := lr.fac_left
  have hrp : r ≫ M.projection = p ≫ N.projection := lr.fac_right
  let g : N.total ⟶ M.total := s ≫ r
  have hg_over : g ≫ M.projection = N.projection := by
    rw [Category.assoc, hrp, ← Category.assoc, hsp, Category.id_comp]
  have hs_weq : WeakEquivalence s := by
    have : WeakEquivalence (s ≫ p) := by rw [hsp]; infer_instance
    exact weakEquivalence_of_postcomp_of_fac (f := s) (g := p) (fg := s ≫ p) rfl
  have hr_weq : WeakEquivalence r := by
    have : WeakEquivalence (i ≫ r) := by rw [hir]; infer_instance
    exact weakEquivalence_of_precomp_of_fac (f := i) (g := r) (fg := i ≫ r) rfl
  have hg_weq : SimplicialMap.IsCategoricalEquivalence g :=
    (joyalModelCategory_weakEquivalences_iff g).1 ((weakEquivalence_iff g).1 inferInstance)
  -- Explicit cylinder `Z ⊗ coherentIso` for lifting fiberwise homotopy over `N.total`.
  let ci₀ (X : SSet.{u}) : X ⟶ X ⊗ SSet.coherentIso := lift (𝟙 X) (SSet.const coherentIso.x₀)
  let ci₁ (X : SSet.{u}) : X ⟶ X ⊗ SSet.coherentIso := lift (𝟙 X) (SSet.const coherentIso.x₁)
  have hCylMono : monomorphisms SSet.{u} (coprod.desc (ci₀ F.Z) (ci₁ F.Z)) :=
    (coherentIsoCylinder F.Z).mono_desc
  let sqHom : CommSq (coprod.desc (p ≫ s) (𝟙 F.Z)) (coprod.desc (ci₀ F.Z) (ci₁ F.Z)) p
      (fst F.Z SSet.coherentIso ≫ p) := by
    refine ⟨coprod.hom_ext ?_ ?_⟩
    · rw [coprod.inl_desc_assoc, Category.assoc, hsp, Category.comp_id,
        coprod.inl_desc_assoc]
      change p = (lift (𝟙 F.Z) (SSet.const coherentIso.x₀) ≫ fst F.Z SSet.coherentIso) ≫ p
      rw [lift_fst, Category.id_comp]
    · rw [coprod.inr_desc_assoc, Category.id_comp, coprod.inr_desc_assoc]
      change p = (lift (𝟙 F.Z) (SSet.const coherentIso.x₁) ≫ fst F.Z SSet.coherentIso) ≫ p
      rw [lift_fst, Category.id_comp]
  obtain ⟨lh⟩ := ((hp_rlp _ hCylMono).sq_hasLift sqHom).exists_lift
  let H : F.Z ⊗ SSet.coherentIso ⟶ F.Z := lh.l
  have hH_p : H ≫ p = fst F.Z SSet.coherentIso ≫ p := lh.fac_right
  have hH₀ : ci₀ F.Z ≫ H = p ≫ s := by
    have := congrArg (coprod.inl ≫ ·) lh.fac_left
    simpa only [Category.assoc, coprod.inl_desc, coprod.inl_desc_assoc] using this
  have hH₁ : ci₁ F.Z ≫ H = 𝟙 F.Z := by
    have := congrArg (coprod.inr ≫ ·) lh.fac_left
    simpa only [Category.assoc, coprod.inr_desc, coprod.inr_desc_assoc] using this
  have hFiberHom (k : Fin 2) :
      AreHomotopic (fiberMap e.toFun e.over_projection k ≫ fiberMap g hg_over k)
        (𝟙 (correspondenceFiber M.projection k)) := by
    let Mk := correspondenceFiber M.projection k
    let j : Mk ⟶ M.total := pullback.fst _ _
    let liftCyl : Mk ⊗ SSet.coherentIso ⟶ M.total := (j ≫ i) ▷ SSet.coherentIso ≫ H ≫ r
    have hLiftProj : liftCyl ≫ M.projection =
        fst Mk SSet.coherentIso ≫ SSet.const (stdSimplex.obj₀Equiv.symm k) := by
      dsimp only [liftCyl]
      rw [Category.assoc, Category.assoc, hrp, ← Category.assoc H, hH_p,
        Category.assoc, ← Category.assoc ((j ≫ i) ▷ _),
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc,
        ← Category.assoc i p, hfac, e.over_projection]
      exact congrArg (fst Mk SSet.coherentIso ≫ ·) (by rw [pullback.condition, SSet.comp_const])
    let Hk : Mk ⊗ SSet.coherentIso ⟶ Mk :=
      pullback.lift liftCyl (stdSimplex.isTerminalObj₀.from (Mk ⊗ SSet.coherentIso)) (by
        rw [hLiftProj, SSet.comp_const, SSet.comp_const])
    have hi₀_nat : ci₀ Mk ≫ (j ≫ i) ▷ SSet.coherentIso = (j ≫ i) ≫ ci₀ F.Z := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [ci₀]
      · simp [ci₀, SSet.comp_const]
    have hi₁_nat : ci₁ Mk ≫ (j ≫ i) ▷ SSet.coherentIso = (j ≫ i) ≫ ci₁ F.Z := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [ci₁]
      · simp [ci₁, SSet.comp_const]
    have hHk₀ : ci₀ Mk ≫ Hk = fiberMap e.toFun e.over_projection k ≫ fiberMap g hg_over k := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, fiberMap_comp, fiberMap_fst]
        dsimp only [liftCyl, g]
        rw [← Category.assoc, hi₀_nat, Category.assoc, Category.assoc, ← Category.assoc (ci₀ F.Z),
          hH₀, Category.assoc, ← Category.assoc i, hfac]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hHk₁ : ci₁ Mk ≫ Hk = 𝟙 Mk := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        dsimp only [liftCyl]
        rw [← Category.assoc, hi₁_nat, Category.assoc, Category.assoc, ← Category.assoc (ci₁ F.Z),
          hH₁, Category.id_comp, hir, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (areHomotopic_iff_areLeftHomotopic _ _).2
      ⟨coherentIsoCylinder Mk, Hk, hHk₀, hHk₁⟩
  refine ⟨⟨g, hg_over, hg_weq, ?_, ?_⟩⟩
  · have h₁ : AreHomotopic (N.sourceIdentification ≫ fiberMap g hg_over 0)
        ((M.sourceIdentification ≫ fiberMap e.toFun e.over_projection 0) ≫ fiberMap g hg_over 0) :=
      e.source_comm.symm.comp_right _
    have h₂ : AreHomotopic
        (M.sourceIdentification ≫ (fiberMap e.toFun e.over_projection 0 ≫ fiberMap g hg_over 0))
        (M.sourceIdentification ≫ 𝟙 _) :=
      (hFiberHom 0).comp_left M.sourceIdentification
    rw [Category.assoc] at h₁
    rw [Category.comp_id] at h₂
    exact h₁.trans h₂
  · have h₁ : AreHomotopic (N.targetIdentification ≫ fiberMap g hg_over 1)
        ((M.targetIdentification ≫ fiberMap e.toFun e.over_projection 1) ≫ fiberMap g hg_over 1) :=
      e.target_comm.symm.comp_right _
    have h₂ : AreHomotopic
        (M.targetIdentification ≫ (fiberMap e.toFun e.over_projection 1 ≫ fiberMap g hg_over 1))
        (M.targetIdentification ≫ 𝟙 _) :=
      (hFiberHom 1).comp_left M.targetIdentification
    rw [Category.assoc] at h₁
    rw [Category.comp_id] at h₂
    exact h₁.trans h₂

/-- Two correspondences from `C` to `D` are equivalent if there exists an equivalence over `Δ¹`
between them respecting both endpoint identifications up to equivalence. -/
@[expose]
def Equivalent (M N : SimplicialCorrespondence C D) : Prop :=
  Nonempty (Equivalence M N)

theorem Equivalent.refl (M : SimplicialCorrespondence C D) : Equivalent M M :=
  ⟨Equivalence.refl M⟩

theorem Equivalent.symm {M N : SimplicialCorrespondence C D} (h : Equivalent M N) :
    Equivalent N M :=
  h.elim fun e ↦ e.exists_symm

theorem Equivalent.trans {M N P : SimplicialCorrespondence C D}
    (h₁ : Equivalent M N) (h₂ : Equivalent N P) : Equivalent M P :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- The setoid of correspondences from `C` to `D` up to equivalence. -/
@[expose]
def setoid (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    Setoid (SimplicialCorrespondence C D) where
  r := Equivalent
  iseqv := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

end SimplicialCorrespondence

/-- Equivalence classes of correspondences from `C` to `D` (HTT Remark 2.3.1.4). -/
abbrev CorrespondenceClass (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :=
  Quotient (SimplicialCorrespondence.setoid C D)

/-! ## Section 2: Equivalence classes of functors `Cᵒᵖ × D ⟶ S` -/

/-- The setoid of functors `(Cᵒᵖ × D) ⟶ spaces.{u}` up to equivalence (`AreHomotopic`). -/
@[expose]
def spacesFunctorSetoid (C D : SSet.{u}) :
    Setoid ((SSet.uliftFunctor.{u + 1, u}).obj (C.op ⊗ D) ⟶ spaces.{u}) where
  r := AreHomotopic
  iseqv := ⟨AreHomotopic.refl, AreHomotopic.symm, AreHomotopic.trans⟩

/-- Equivalence classes of functors `Cᵒᵖ × D ⟶ S` (HTT Remark 2.3.1.4). -/
abbrev SpacesFunctorClass (C D : SSet.{u}) :=
  Quotient (spacesFunctorSetoid C D)

end
end HigherToposTheory
end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd toUnit toUnit_unique)
open LeanFormalizations.Quasicategories
open HigherToposTheory.InftyCorrespondencesInternal
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory

noncomputable section

/-! ## Section 5: Forward map from correspondences to functors `Cᵒᵖ × D ⟶ S` -/

section ForwardMap

set_option backward.isDefEq.respectTransparency false

private abbrev U : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

private instance : (SSet.opFunctor.{u}).IsEquivalence := opEquivalence.isEquivalence_functor
private instance : (SSet.opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor

/-- Convert a pointwise-Kan simplicial presheaf on `C[Sᵒᵖ]` to a functor `U(S) ⟶ spaces.{u}`. -/
private def presheafToDiagram {S : SSet.{u}}
    (Φ : SimplicialPresheafDiagram (coherentRealization.obj S.op))
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) : U.obj S ⟶ spaces.{u} :=
  SSet.opFunctor.{u + 1}.preimage (coherentKanOppositeSpacesDiagram (𝟙 _) Φ hΦ)

private theorem presheafToDiagram_op {S : SSet.{u}}
    (Φ : SimplicialPresheafDiagram (coherentRealization.obj S.op))
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) :
    SSet.opFunctor.{u + 1}.map (presheafToDiagram Φ hΦ) =
      coherentKanOppositeSpacesDiagram (𝟙 _) Φ hΦ :=
  SSet.opFunctor.{u + 1}.map_preimage _

private theorem presheafToDiagram_areHomotopic_of_weakEquiv {S : SSet.{u}}
    {Φ Ψ : SimplicialPresheafDiagram (coherentRealization.obj S.op)}
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) (hΨ : ∀ x, (Ψ.presheaf.value x).KanComplex)
    (α : Φ ⟶ Ψ)
    (hα : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α x)) :
    AreHomotopic (presheafToDiagram Φ hΦ) (presheafToDiagram Ψ hΨ) :=
  areHomotopic_of_transformation hΦ hΨ α hα (presheafToDiagram_op Φ hΦ) (presheafToDiagram_op Ψ hΨ)

private theorem coherentKanPresheafLabel_restrict {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (Φ : SimplicialPresheafDiagram D)
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) :
    coherentKanPresheafLabel ((SimplicialPresheafDiagram.restrict i).obj Φ).presheaf
      (fun x ↦ hΦ (i.obj x)) =
      i.comp SSet.{u} (coherentKanPresheafLabel Φ.presheaf hΦ) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  dsimp only [coherentKanPresheafLabel, EnrichedFunctor.comp]
  rw [eqToHom_refl, Category.comp_id]
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (β_ (x ⟶[SSet.{u}] y) (Φ.presheaf.value (i.obj y))).hom).1
  change ((SimplicialPresheafDiagram.restrict i).obj Φ).presheaf.action x y =
    (β_ (x ⟶[SSet.{u}] y) (Φ.presheaf.value (i.obj y))).hom ≫
      MonoidalClosed.uncurry
        (i.map x y ≫ (coherentKanPresheafLabel Φ.presheaf hΦ).map (i.obj x) (i.obj y))
  rw [MonoidalClosed.uncurry_natural_left]
  change ((SimplicialPresheafDiagram.restrict i).obj Φ).presheaf.action x y =
    (β_ _ _).hom ≫ (Φ.presheaf.value (i.obj y) ◁ i.map x y) ≫ _
  rw [← BraidedCategory.braiding_naturality_left_assoc]
  exact SimplicialPresheafDiagram.restrict_action i Φ x y

/-- Strict naturality of `presheafToDiagram` under pullback along `C[fᵒᵖ]`. -/
private theorem presheafToDiagram_restrict {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂)
    (Φ : SimplicialPresheafDiagram (coherentRealization.obj S₂.op))
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) :
    presheafToDiagram
      ((SimplicialPresheafDiagram.restrict
        (coherentRealization.map (SSet.opFunctor.map f))).obj Φ)
      (fun _ ↦ hΦ _) =
      U.map f ≫ presheafToDiagram Φ hΦ := by
  apply SSet.opFunctor.{u + 1}.map_injective
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
  rw [presheafToDiagram_op, diagram_label, Functor.map_comp, Category.assoc,
    presheafToDiagram_op, diagram_label, coherentKanPresheafLabel_restrict]
  have hl := liftedNerve_precomp (coherentRealization.map (SSet.opFunctor.map f))
    (coherentKanPresheafLabel Φ.presheaf hΦ)
  rw [← hl, ← Category.assoc, ← U.map_comp]
  have hnat : SSet.opFunctor.map f ≫ coherentRealizationAdjunction.unit.app S₂.op =
      coherentRealizationAdjunction.unit.app S₁.op ≫
        simplicialNerveFunctor.map (coherentRealization.map (SSet.opFunctor.map f)) :=
    coherentRealizationAdjunction.unit.naturality (SSet.opFunctor.map f)
  change U.map (coherentRealizationAdjunction.unit.app S₁.op ≫
    simplicialNerveFunctor.map (coherentRealization.map (SSet.opFunctor.map f))) ≫ _ =
    U.map (SSet.opFunctor.map f) ≫ U.map (coherentRealizationAdjunction.unit.app S₂.op) ≫ _
  rw [← hnat, U.map_comp, Category.assoc]

private theorem isIso_component_of_isIso {B : SmallSimplicialCategory.{u}}
    {Φ Ψ : SimplicialPresheafDiagram B} (α : Φ ⟶ Ψ) [IsIso α] (x : B) :
    IsIso (SimplicialPresheafDiagram.component α x) := by
  refine ⟨⟨SimplicialPresheafDiagram.component (inv α) x, ?_, ?_⟩⟩
  · rw [← SimplicialPresheafDiagram.component_comp, IsIso.hom_inv_id]; rfl
  · rw [← SimplicialPresheafDiagram.component_comp, IsIso.inv_hom_id]; rfl

/-- Strict natural isomorphism `restrict f ⋙ restrict g` vs `restrict (f ≫ g)`. -/
private def restrictCompIso {B D E : SmallSimplicialCategory.{u}} (f : B ⟶ D) (g : D ⟶ E)
    (Φ : SimplicialPresheafDiagram E) :
    (SimplicialPresheafDiagram.restrict f).obj ((SimplicialPresheafDiagram.restrict g).obj Φ) ≅
      (SimplicialPresheafDiagram.restrict (f ≫ g)).obj Φ where
  hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    have h1 := SimplicialPresheafDiagram.restrict_action f ((SimplicialPresheafDiagram.restrict g).obj Φ) x y
    have h2 := SimplicialPresheafDiagram.restrict_action g Φ (f.obj x) (f.obj y)
    have h3 := SimplicialPresheafDiagram.restrict_action (f ≫ g) Φ x y
    have hmid : (f.map x y ▷ Φ.presheaf.value (g.obj (f.obj y))) ≫
        (g.map (f.obj x) (f.obj y) ▷ Φ.presheaf.value (g.obj (f.obj y))) ≫
        Φ.presheaf.action (g.obj (f.obj x)) (g.obj (f.obj y)) =
        ((f ≫ g).map x y ▷ Φ.presheaf.value ((f ≫ g).obj y)) ≫
        Φ.presheaf.action ((f ≫ g).obj x) ((f ≫ g).obj y) := by
      change (f.map x y ▷ _) ≫ (g.map (f.obj x) (f.obj y) ▷ _) ≫ _ =
        ((f.map x y ≫ g.map (f.obj x) (f.obj y)) ▷ _) ≫ _
      rw [comp_whiskerRight, Category.assoc]; rfl
    exact h1.trans ((congrArg (f.map x y ▷ _ ≫ ·) h2).trans (hmid.trans h3.symm)))
  inv := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    have h1 := SimplicialPresheafDiagram.restrict_action f ((SimplicialPresheafDiagram.restrict g).obj Φ) x y
    have h2 := SimplicialPresheafDiagram.restrict_action g Φ (f.obj x) (f.obj y)
    have h3 := SimplicialPresheafDiagram.restrict_action (f ≫ g) Φ x y
    have hmid : ((f ≫ g).map x y ▷ Φ.presheaf.value ((f ≫ g).obj y)) ≫
        Φ.presheaf.action ((f ≫ g).obj x) ((f ≫ g).obj y) =
        (f.map x y ▷ Φ.presheaf.value (g.obj (f.obj y))) ≫
        (g.map (f.obj x) (f.obj y) ▷ Φ.presheaf.value (g.obj (f.obj y))) ≫
        Φ.presheaf.action (g.obj (f.obj x)) (g.obj (f.obj y)) := by
      change ((f.map x y ≫ g.map (f.obj x) (f.obj y)) ▷ _) ≫ _ =
        (f.map x y ▷ _) ≫ (g.map (f.obj x) (f.obj y) ▷ _) ≫ _
      rw [comp_whiskerRight, Category.assoc]; rfl
    exact h3.trans (hmid.trans ((congrArg (f.map x y ▷ _ ≫ ·) h2).symm.trans h1.symm)))
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

private def restrictIdIso {B : SmallSimplicialCategory.{u}} (Φ : SimplicialPresheafDiagram B) :
    (SimplicialPresheafDiagram.restrict (𝟙 B)).obj Φ ≅ Φ where
  hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    have h1 := SimplicialPresheafDiagram.restrict_action (𝟙 B) Φ x y
    have h2 : (((𝟙 B : EnrichedFunctor SSet.{u} B B).map x y) ▷ Φ.presheaf.value y) ≫
        Φ.presheaf.action x y = Φ.presheaf.action x y := by
      change (𝟙 _ ▷ _) ≫ Φ.presheaf.action x y = Φ.presheaf.action x y
      rw [id_whiskerRight, Category.id_comp]
    exact h1.trans h2)
  inv := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    have h1 := SimplicialPresheafDiagram.restrict_action (𝟙 B) Φ x y
    have h2 : Φ.presheaf.action x y =
        (((𝟙 B : EnrichedFunctor SSet.{u} B B).map x y) ▷ Φ.presheaf.value y) ≫
        Φ.presheaf.action x y := by
      change Φ.presheaf.action x y = (𝟙 _ ▷ _) ≫ Φ.presheaf.action x y
      rw [id_whiskerRight, Category.id_comp]
    exact h2.trans h1.symm)
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

private theorem presheafToDiagram_eq_of_eq_functor {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    {f g : coherentRealization.obj S.op ⟶ B} (hfg : f = g)
    (Φ : SimplicialPresheafDiagram B) (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) :
    presheafToDiagram ((SimplicialPresheafDiagram.restrict f).obj Φ) (fun _ ↦ hΦ _) =
      presheafToDiagram ((SimplicialPresheafDiagram.restrict g).obj Φ) (fun _ ↦ hΦ _) := by
  subst hfg; rfl

/-- Canonical isomorphism `(Xᵒᵖ × Y)ᵒᵖ ≅ X × Yᵒᵖ` in `SSet.{u}`, strictly natural in `X, Y`. -/
private def opTensorIso (X Y : SSet.{u}) : (X.op ⊗ Y).op ≅ X ⊗ Y.op where
  hom :=
    { app := fun _ ↦ ↾fun p ↦ p
      naturality := fun _ _ θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        refine Prod.ext ?_ rfl
        change X.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op x =
          X.map θ.unop.op x
        rw [SimplexCategory.rev_map_rev_map]; rfl }
  inv :=
    { app := fun _ ↦ ↾fun p ↦ p
      naturality := fun _ _ θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        refine Prod.ext ?_ rfl
        change X.map θ.unop.op x =
          X.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op x
        rw [SimplexCategory.rev_map_rev_map]; rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem opTensorIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.opFunctor.map (SSet.opFunctor.map f ⊗ₘ g) ≫ (opTensorIso X' Y').hom =
      (opTensorIso X Y).hom ≫ (f ⊗ₘ SSet.opFunctor.map g) := rfl

private theorem kanCatMap_id (C : SmallSimplicialCategory.{u}) :
    kanCatMap (𝟙 C) = 𝟙 (kanCatObj C) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (cgSingular.map (cgGeometricRealization.map (𝟙 _))) ≫ 𝟙 _ = 𝟙 _
  rw [cgGeometricRealization.map_id, cgSingular.map_id, Category.comp_id]

private theorem kanCatMap_comp {C D E : SmallSimplicialCategory.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    kanCatMap (F ≫ G) = kanCatMap F ≫ kanCatMap G := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (cgSingular.map (cgGeometricRealization.map (F.map x y ≫ G.map (F.obj x) (F.obj y)))) ≫ 𝟙 _ =
    cgSingular.map (cgGeometricRealization.map (F.map x y)) ≫
      cgSingular.map (cgGeometricRealization.map (G.map (F.obj x) (F.obj y)))
  rw [cgGeometricRealization.map_comp, cgSingular.map_comp, Category.comp_id]

private def kanCatIso {C D : SmallSimplicialCategory.{u}} (e : C ≅ D) :
    kanCatObj C ≅ kanCatObj D where
  hom := kanCatMap e.hom
  inv := kanCatMap e.inv
  hom_inv_id := by rw [← kanCatMap_comp, e.hom_inv_id, kanCatMap_id]
  inv_hom_id := by rw [← kanCatMap_comp, e.inv_hom_id, kanCatMap_id]

private theorem isGeometricEquivalence_of_isIso {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    [IsIso F] : SimplicialFunctor.IsGeometricEquivalence F := by
  let e := asIso F
  rw [← JoyalBergner.bergnerWeakEquivalences_iff]
  refine ⟨fun x y ↦ ?_, Functor.essSurj_of_surj fun y ↦
    ⟨SimplicialComponents.of (e.inv.obj y),
      congrArg (fun k : D ⟶ D ↦ SimplicialComponents.of (k.obj y)) e.inv_hom_id⟩⟩
  have hxy : e.inv.obj (F.obj x) = x := congrArg (fun k : C ⟶ C ↦ k.obj x) e.hom_inv_id
  have hyy : e.inv.obj (F.obj y) = y := congrArg (fun k : C ⟶ C ↦ k.obj y) e.hom_inv_id
  have hFx : F.obj (e.inv.obj (F.obj x)) = F.obj x := congrArg F.obj hxy
  have hFy : F.obj (e.inv.obj (F.obj y)) = F.obj y := congrArg F.obj hyy
  have hiso : IsIso (F.map x y) := by
    refine ⟨⟨e.inv.map (F.obj x) (F.obj y) ≫
      eqToHom (congrArg₂ (fun a b : C ↦ (a ⟶[SSet.{u}] b)) hxy hyy), ?_, ?_⟩⟩
    · rw [← Category.assoc]
      exact enrichedFunctor_congr_map e.hom_inv_id x y
    · have hm := enrichedFunctor_congr_map e.inv_hom_id (F.obj x) (F.obj y)
      have hnat_gen : ∀ {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂),
          eqToHom (congrArg₂ (fun a b : C ↦ (a ⟶[SSet.{u}] b)) ha hb) ≫ F.map a₂ b₂ =
            F.map a₁ b₁ ≫
              eqToHom (congrArg₂ (fun a b : D ↦ (a ⟶[SSet.{u}] b))
                (congrArg F.obj ha) (congrArg F.obj hb)) := by
        rintro a _ b _ rfl rfl; simp
      rw [Category.assoc, hnat_gen hxy hyy, ← Category.assoc]
      exact hm
  exact simplicialGeometricWeakEquivalences.of_isIso (F.map x y)

private theorem isGeometricEquivalence_comp {C D E : SmallSimplicialCategory.{u}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : SimplicialFunctor.IsGeometricEquivalence F)
    (hG : SimplicialFunctor.IsGeometricEquivalence G) :
    SimplicialFunctor.IsGeometricEquivalence (F ≫ G) :=
  (JoyalBergner.bergnerWeakEquivalences_iff (F ≫ G)).1
    (JoyalBergner.bergnerWeakEquivalences.comp_mem F G
      ((JoyalBergner.bergnerWeakEquivalences_iff F).2 hF)
      ((JoyalBergner.bergnerWeakEquivalences_iff G).2 hG))

private theorem opHom_comp {A B C : SmallSimplicialCategory.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    NativeCoherentOpposite.opHom (F ≫ G) =
      NativeCoherentOpposite.opHom F ≫ NativeCoherentOpposite.opHom G := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (F.map y.unop x.unop ≫ G.map (F.obj y.unop) (F.obj x.unop)) ≫ 𝟙 _ =
    F.map y.unop x.unop ≫ G.map (F.obj y.unop) (F.obj x.unop)
  exact Category.comp_id _

private theorem opHom_isGeometricEquivalence_of_surj {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (hF : SimplicialFunctor.IsGeometricEquivalence F) (hsurj : Function.Surjective F.obj) :
    SimplicialFunctor.IsGeometricEquivalence (NativeCoherentOpposite.opHom F) := by
  rw [← JoyalBergner.bergnerWeakEquivalences_iff] at hF ⊢
  refine ⟨fun x y ↦ hF.1 y.unop x.unop, Functor.essSurj_of_surj fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj y.unop
  exact ⟨SimplicialComponents.of (Opposite.op x),
    congrArg (SimplicialComponents.of ∘ Opposite.op) hx⟩

private theorem productMap_isGeometricEquivalence_of_surj {A B C D : SmallSimplicialCategory.{u}}
    (F : A ⟶ C) (G : B ⟶ D)
    (hF : SimplicialFunctor.IsGeometricEquivalence F)
    (hG : SimplicialFunctor.IsGeometricEquivalence G)
    (hsF : Function.Surjective F.obj) (hsG : Function.Surjective G.obj) :
    SimplicialFunctor.IsGeometricEquivalence (SimplicialCategoryProduct.map F G) := by
  rw [← JoyalBergner.bergnerWeakEquivalences_iff] at hF hG ⊢
  refine ⟨fun x y ↦ simplicialGeometricWeakEquivalences_tensor _ _ (hF.1 x.1 y.1) (hG.1 x.2 y.2),
    Functor.essSurj_of_surj fun z ↦ ?_⟩
  let z' : C × D := z
  obtain ⟨x, hx⟩ := hsF z'.1
  obtain ⟨y, hy⟩ := hsG z'.2
  exact ⟨SimplicialComponents.of (x, y), Prod.ext hx hy⟩

/-- The canonical Bergner equivalence `C[(Xᵒᵖ × Y)ᵒᵖ] ⟶ K(C[X]) × K(C[Y])ᵒᵖ`. -/
private def gamma (X Y : SSet.{u}) :
    coherentRealization.obj (X.op ⊗ Y).op ⟶
      SimplicialCategoryProduct.obj (kanCatObj (coherentRealization.obj X))
        (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj Y))) :=
  coherentRealization.map (opTensorIso X Y).hom ≫
    coherentRealizationProductComparison X Y.op ≫
    SimplicialCategoryProduct.map
      (kanCatUnit (coherentRealization.obj X))
      ((NativeCoherentOpposite.coherentRealizationOpIso.hom.app Y) ≫
        NativeCoherentOpposite.opHom (kanCatUnit (coherentRealization.obj Y)))

private theorem isGeometricEquivalence_gamma (X Y : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (gamma X Y) := by
  refine isGeometricEquivalence_comp (isGeometricEquivalence_of_isIso _)
    (isGeometricEquivalence_comp (isGeometricEquivalence_coherentRealizationProductComparison X Y.op) ?_)
  refine productMap_isGeometricEquivalence_of_surj _ _
    (cgEnrichmentUnit_isGeometricEquivalence _)
    (isGeometricEquivalence_comp (isGeometricEquivalence_of_isIso _)
      (opHom_isGeometricEquivalence_of_surj _ (cgEnrichmentUnit_isGeometricEquivalence _)
        Function.surjective_id))
    Function.surjective_id ?_
  intro y
  let eY := NativeCoherentOpposite.coherentRealizationOpIso.app Y
  refine ⟨eY.inv.obj y, ?_⟩
  exact congrArg (fun k ↦ k.obj y) eY.inv_hom_id

private theorem productMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : SmallSimplicialCategory.{u}}
    (F₁ : A₁ ⟶ A₂) (F₂ : A₂ ⟶ A₃) (G₁ : B₁ ⟶ B₂) (G₂ : B₂ ⟶ B₃) :
    SimplicialCategoryProduct.map F₁ G₁ ≫ SimplicialCategoryProduct.map F₂ G₂ =
      SimplicialCategoryProduct.map (F₁ ≫ F₂) (G₁ ≫ G₂) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (F₁.map x.1 y.1 ⊗ₘ G₁.map x.2 y.2) ≫ (F₂.map (F₁.obj x.1) (F₁.obj y.1) ⊗ₘ
      G₂.map (G₁.obj x.2) (G₁.obj y.2)) ≫ 𝟙 _ = _
  rw [Category.comp_id, tensorHom_comp_tensorHom]; rfl

private theorem gamma_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    coherentRealization.map (SSet.opFunctor.map (SSet.opFunctor.map f ⊗ₘ g)) ≫ gamma X' Y' =
      gamma X Y ≫ SimplicialCategoryProduct.map
        (kanCatMap (coherentRealization.map f))
        (NativeCoherentOpposite.opHom (kanCatMap (coherentRealization.map g))) := by
  dsimp only [gamma]
  rw [← Category.assoc, ← Category.assoc, ← coherentRealization.map_comp,
    opTensorIso_naturality, coherentRealization.map_comp,
    Category.assoc (coherentRealization.map (opTensorIso X Y).hom),
    coherentRealizationProductComparison_naturality, Category.assoc, Category.assoc,
    Category.assoc (coherentRealization.map (opTensorIso X Y).hom),
    Category.assoc (coherentRealizationProductComparison X Y.op),
    productMap_comp, productMap_comp]
  congr 2
  refine congrArg₂ SimplicialCategoryProduct.map (cgEnrichmentUnit_naturality _).symm ?_
  have hnat : coherentRealization.map (SSet.opFunctor.map g) ≫
      NativeCoherentOpposite.coherentRealizationOpIso.hom.app Y' =
      NativeCoherentOpposite.coherentRealizationOpIso.hom.app Y ≫
        NativeCoherentOpposite.opHom (coherentRealization.map g) :=
    NativeCoherentOpposite.coherentRealizationOpIso.hom.naturality g
  rw [← Category.assoc, hnat, Category.assoc, ← opHom_comp, Category.assoc, ← opHom_comp]
  exact congrArg (NativeCoherentOpposite.coherentRealizationOpIso.hom.app Y ≫
    NativeCoherentOpposite.opHom ·) (cgEnrichmentUnit_naturality _).symm

private theorem isCategoricalEquivalence_op {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    SimplicialMap.IsCategoricalEquivalence (SSet.opFunctor.map f) :=
  .of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff f).2 hf.categoricalEquivalences)

private theorem quasicategory_tensor {B₁ B₂ : SSet.{u}} [B₁.Quasicategory] [B₂.Quasicategory] :
    (B₁ ⊗ B₂).Quasicategory :=
  ⟨fun _ _ σ₀ h0 hn ↦ by
    obtain ⟨σ₁, h₁⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ fst B₁ B₂)
    obtain ⟨σ₂, h₂⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ snd B₁ B₂)
    refine ⟨lift σ₁ σ₂, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, h₁]
    · rw [Category.assoc, lift_snd, h₂]⟩

/-- `AreHomotopic` is preserved by `SSet.opFunctor`, `⊗ₘ`, and `SSet.uliftFunctor`. -/
private theorem areHomotopic_op {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) :
    AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g) := by
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨I, H, h₀, h₁⟩ := (areHomotopic_iff_areLeftHomotopic f g).1 h
  rw [areHomotopic_iff_areLeftHomotopic]
  have hmono : Mono (coprod.desc (SSet.opFunctor.map I.i₀) (SSet.opFunctor.map I.i₁)) := by
    have hfac : coprod.desc (SSet.opFunctor.map I.i₀) (SSet.opFunctor.map I.i₁) =
        (coprodComparison SSet.opFunctor A A) ≫ SSet.opFunctor.map (coprod.desc I.i₀ I.i₁) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← Category.assoc, inl_coprodComparison, ← Functor.map_comp, coprod.inl_desc]
      · rw [coprod.inr_desc, ← Category.assoc, inr_coprodComparison, ← Functor.map_comp, coprod.inr_desc]
    rw [hfac]
    have : Mono (coprod.desc I.i₀ I.i₁) := I.mono_desc
    have : IsIso (coprodComparison SSet.opFunctor A A) := inferInstance
    have : Mono (SSet.opFunctor.map (coprod.desc I.i₀ I.i₁)) :=
      Functor.map_mono SSet.opFunctor (coprod.desc I.i₀ I.i₁)
    exact mono_comp _ _
  let Iop : MappingCylinder A.op :=
    { obj := I.obj.op
      i₀ := SSet.opFunctor.map I.i₀
      i₁ := SSet.opFunctor.map I.i₁
      r := SSet.opFunctor.map I.r
      i₀_comp_r := by rw [← Functor.map_comp, I.i₀_comp_r, SSet.opFunctor.map_id]
      i₁_comp_r := by rw [← Functor.map_comp, I.i₁_comp_r, SSet.opFunctor.map_id]
      mono_desc := hmono
      isCategoricalEquivalence_r := isCategoricalEquivalence_op I.isCategoricalEquivalence_r }
  refine ⟨Iop, SSet.opFunctor.map H, ?_, ?_⟩
  · change SSet.opFunctor.map I.i₀ ≫ SSet.opFunctor.map H = SSet.opFunctor.map f
    rw [← Functor.map_comp, h₀]
  · change SSet.opFunctor.map I.i₁ ≫ SSet.opFunctor.map H = SSet.opFunctor.map g
    rw [← Functor.map_comp, h₁]

private theorem areHomotopic_tensorHom {A₁ A₂ B₁ B₂ : SSet.{u}}
    [B₁.Quasicategory] [B₂.Quasicategory]
    {f₁ g₁ : A₁ ⟶ B₁} {f₂ g₂ : A₂ ⟶ B₂}
    (h₁ : AreHomotopic f₁ g₁) (h₂ : AreHomotopic f₂ g₂) :
    AreHomotopic (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  let : (B₁ ⊗ B₂).Quasicategory := quasicategory_tensor
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  obtain ⟨H₁, h₁₀, h₁₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f₁ g₁).1 h₁
  obtain ⟨H₂, h₂₀, h₂₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f₂ g₂).1 h₂
  rw [areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁]
  refine ⟨lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H₁)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ H₂), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have hl : lift (𝟙 (A₁ ⊗ A₂)) (SSet.const coherentIso.x₀) ≫
          lift (fst (A₁ ⊗ A₂) _ ≫ fst A₁ A₂) (snd (A₁ ⊗ A₂) _) =
          fst A₁ A₂ ≫ lift (𝟙 A₁) (SSet.const coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [lift_fst]
        · simp [lift_snd, SSet.comp_const]
      rw [hl, Category.assoc, h₁₀, CartesianMonoidalCategory.tensorHom_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc]
      have hr : lift (𝟙 (A₁ ⊗ A₂)) (SSet.const coherentIso.x₀) ≫
          lift (fst (A₁ ⊗ A₂) _ ≫ snd A₁ A₂) (snd (A₁ ⊗ A₂) _) =
          snd A₁ A₂ ≫ lift (𝟙 A₂) (SSet.const coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [lift_fst]
        · simp [lift_snd, SSet.comp_const]
      rw [hr, Category.assoc, h₂₀, CartesianMonoidalCategory.tensorHom_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have hl : lift (𝟙 (A₁ ⊗ A₂)) (SSet.const coherentIso.x₁) ≫
          lift (fst (A₁ ⊗ A₂) _ ≫ fst A₁ A₂) (snd (A₁ ⊗ A₂) _) =
          fst A₁ A₂ ≫ lift (𝟙 A₁) (SSet.const coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [lift_fst]
        · simp [lift_snd, SSet.comp_const]
      rw [hl, Category.assoc, h₁₁, CartesianMonoidalCategory.tensorHom_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc]
      have hr : lift (𝟙 (A₁ ⊗ A₂)) (SSet.const coherentIso.x₁) ≫
          lift (fst (A₁ ⊗ A₂) _ ≫ snd A₁ A₂) (snd (A₁ ⊗ A₂) _) =
          snd A₁ A₂ ≫ lift (𝟙 A₂) (SSet.const coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [lift_fst]
        · simp [lift_snd, SSet.comp_const]
      rw [hr, Category.assoc, h₂₁, CartesianMonoidalCategory.tensorHom_snd]

private def uliftProdIso (X Y : SSet.{u}) : U.obj (X ⊗ Y) ≅ U.obj X ⊗ U.obj Y where
  hom := { app := fun _ ↦ ↾fun p ↦ (ULift.up p.down.1, ULift.up p.down.2), naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ ↾fun p ↦ ULift.up (p.1.down, p.2.down), naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem areHomotopic_ulift {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) : AreHomotopic (U.map f) (U.map g) := by
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  have : (U.obj SSet.coherentIso.{u}).KanComplex :=
    (kanComplex_ulift_iff SSet.coherentIso.{u}).2 inferInstance
  have : (U.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  have hC : IsWeaklyContractible (U.obj SSet.coherentIso.{u}) :=
    (isWeaklyContractible_ulift_iff SSet.coherentIso.{u}).2 coherentIso_isWeaklyContractible
  have hne : (ULift.up SSet.coherentIso.x₀ : (U.obj SSet.coherentIso.{u}) _⦋0⦌) ≠
      ULift.up SSet.coherentIso.x₁ := fun heq ↦ coherentIso_x₀_ne_x₁ (congrArg ULift.down heq)
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  rw [areHomotopic_iff_exists_contractibleKanCylinder_hom hC hne]
  refine ⟨(uliftProdIso A SSet.coherentIso.{u}).inv ≫ U.map H, ?_, ?_⟩
  · have hl : lift (𝟙 (U.obj A)) (SSet.const (ULift.up SSet.coherentIso.x₀)) ≫
        (uliftProdIso A SSet.coherentIso.{u}).inv =
        U.map (lift (𝟙 A) (SSet.const coherentIso.x₀)) := rfl
    rw [← Category.assoc, hl, ← U.map_comp, h₀]
  · have hl : lift (𝟙 (U.obj A)) (SSet.const (ULift.up SSet.coherentIso.x₁)) ≫
        (uliftProdIso A SSet.coherentIso.{u}).inv =
        U.map (lift (𝟙 A) (SSet.const coherentIso.x₁)) := rfl
    rw [← Category.assoc, hl, ← U.map_comp, h₁]

/-- The Kan-replaced endpoint fiber isomorphisms for `p : X ⟶ Δ[1]`. -/
private def fiberKanZeroIso {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    kanCatObj (coherentRealization.obj (correspondenceFiber p 0)) ≅
      fiberCat (kanOverInterval (overInterval p)) 0 :=
  kanCatIso (realizeFiberZeroIso p) ≪≫ (kanFiberIso (overInterval p) 0).symm

private def fiberKanOneIso {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    kanCatObj (coherentRealization.obj (correspondenceFiber p 1)) ≅
      fiberCat (kanOverInterval (overInterval p)) 1 :=
  kanCatIso (realizeFiberOneIso p) ≪≫ (kanFiberIso (overInterval p) 1).symm

private theorem fiberKanZeroIso_hom_incl {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    (fiberKanZeroIso p).hom ≫ fiberIncl (kanOverInterval (overInterval p)) 0 =
      kanCatMap (coherentRealization.map
        (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) := by
  rw [← realizeFiberZeroHom_incl, kanCatMap_comp]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (((kanCatMap (realizeFiberZeroIso p).hom).map x y ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ =
    (kanCatMap (realizeFiberZeroIso p).hom).map x y ≫
      (kanCatMap (fiberIncl (overInterval p) 0)).map
        ((kanCatMap (realizeFiberZeroIso p).hom).obj x)
        ((kanCatMap (realizeFiberZeroIso p).hom).obj y)
  have hid : (kanCatMap (fiberIncl (overInterval p) 0)).map
      ((kanCatMap (realizeFiberZeroIso p).hom).obj x)
      ((kanCatMap (realizeFiberZeroIso p).hom).obj y) = 𝟙 _ := by
    change cgSingular.map (cgGeometricRealization.map (𝟙 _)) = 𝟙 _
    rw [cgGeometricRealization.map_id, cgSingular.map_id]
  rw [hid]
  simp only [Category.comp_id]

private theorem fiberKanOneIso_hom_incl {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) :
    (fiberKanOneIso p).hom ≫ fiberIncl (kanOverInterval (overInterval p)) 1 =
      kanCatMap (coherentRealization.map
        (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) := by
  rw [← realizeFiberOneHom_incl, kanCatMap_comp]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (((kanCatMap (realizeFiberOneIso p).hom).map x y ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ =
    (kanCatMap (realizeFiberOneIso p).hom).map x y ≫
      (kanCatMap (fiberIncl (overInterval p) 1)).map
        ((kanCatMap (realizeFiberOneIso p).hom).obj x)
        ((kanCatMap (realizeFiberOneIso p).hom).obj y)
  have hid : (kanCatMap (fiberIncl (overInterval p) 1)).map
      ((kanCatMap (realizeFiberOneIso p).hom).obj x)
      ((kanCatMap (realizeFiberOneIso p).hom).obj y) = 𝟙 _ := by
    change cgSingular.map (cgGeometricRealization.map (𝟙 _)) = 𝟙 _
    rw [cgGeometricRealization.map_id, cgSingular.map_id]
  rw [hid]
  simp only [Category.comp_id]

/-- The mixed-Hom simplicial presheaf on `K(C[M₀]) × K(C[M₁])ᵒᵖ` extracted from a correspondence. -/
private def correspondenceMixedPresheaf {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) :
    SimplicialPresheafDiagram
      (SimplicialCategoryProduct.obj
        (kanCatObj (coherentRealization.obj (correspondenceFiber M.projection 0)))
        (NativeCoherentOpposite.O
          (kanCatObj (coherentRealization.obj (correspondenceFiber M.projection 1))))) :=
  (SimplicialPresheafDiagram.restrict
    (SimplicialCategoryProduct.map (fiberKanZeroIso M.projection).hom
      (NativeCoherentOpposite.opHom (fiberKanOneIso M.projection).hom))).obj
    ⟨mixedHomPresheaf (kanOverInterval (overInterval M.projection))⟩

private theorem correspondenceMixedPresheaf_kan {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) (xy) :
    ((correspondenceMixedPresheaf M).presheaf.value xy).KanComplex :=
  kanCatObj_locallyKan _ _ _

/-- The raw functor `U(M₀ᵒᵖ × M₁) ⟶ spaces.{u}` of a correspondence, before precomposing with
the specified endpoint identifications `C ⟶ M₀` and `D ⟶ M₁`. -/
private def rawSpacesFunctor {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) :
    U.obj ((correspondenceFiber M.projection 0).op ⊗ correspondenceFiber M.projection 1) ⟶
      spaces.{u} :=
  presheafToDiagram
    ((SimplicialPresheafDiagram.restrict
      (gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1))).obj
      (correspondenceMixedPresheaf M))
    (fun _ ↦ correspondenceMixedPresheaf_kan M _)

/-- Forward map of HTT Remark 2.3.1.4: assigns to a correspondence `M` from `C` to `D` a
functor `Cᵒᵖ × D ⟶ S`, respecting the specified endpoint identifications. -/
private def toSpacesFunctorAux {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) :
    U.obj (C.op ⊗ D) ⟶ spaces.{u} :=
  U.map (SSet.opFunctor.map M.sourceIdentification ⊗ₘ M.targetIdentification) ≫ rawSpacesFunctor M

/-- A simplicial functor `F : E₁ ⟶ E₂` over `[1]` induces a transformation on mixed-Hom presheaves. -/
private def mixedHomMapOfOver {E₁ E₂ : SmallSimplicialCategory.{u}}
    {q₁ : E₁ ⟶ intervalCat.{u}} {q₂ : E₂ ⟶ intervalCat.{u}} (F : E₁ ⟶ E₂) (_hF : F ≫ q₂ = q₁)
    (F₀ : fiberCat q₁ 0 ⟶ fiberCat q₂ 0) (hF₀ : F₀ ≫ fiberIncl q₂ 0 = fiberIncl q₁ 0 ≫ F)
    (F₁ : fiberCat q₁ 1 ⟶ fiberCat q₂ 1) (hF₁ : F₁ ≫ fiberIncl q₂ 1 = fiberIncl q₁ 1 ≫ F) :
    SimplicialPresheafDiagram.mk (mixedHomPresheaf q₁) ⟶
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map F₀ (NativeCoherentOpposite.opHom F₁))).obj
        ⟨mixedHomPresheaf q₂⟩ :=
  SimplicialPresheaf.Transformation.ofAction
    (fun xy ↦ F.map xy.1.val xy.2.unop.val ≫
      eqToHom (congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v))
        (congrArg (fun k : fiberCat q₁ 0 ⟶ E₂ ↦ k.obj xy.1) hF₀).symm
        (congrArg (fun k : fiberCat q₁ 1 ⟶ E₂ ↦ k.obj xy.2.unop) hF₁).symm))
    (fun xy₁ xy₂ ↦ by
      have hobj₀ (x : fiberCat q₁ 0) : (F₀.obj x).val = F.obj x.val :=
        congrArg (fun k : fiberCat q₁ 0 ⟶ E₂ ↦ k.obj x) hF₀
      have hobj₁ (y : fiberCat q₁ 1) : (F₁.obj y).val = F.obj y.val :=
        congrArg (fun k : fiberCat q₁ 1 ⟶ E₂ ↦ k.obj y) hF₁
      have hmap₀ (x y : fiberCat q₁ 0) :
          F₀.map x y ≫ eqToHom (congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v)) (hobj₀ x) (hobj₀ y)) =
            F.map x.val y.val := by
        have hm := enrichedFunctor_congr_map hF₀ x y
        change (F₀.map x y ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ ≫ F.map x.val y.val at hm
        simpa only [Category.comp_id, Category.id_comp] using hm
      have hmap₁ (x y : fiberCat q₁ 1) :
          F₁.map x y ≫ eqToHom (congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v)) (hobj₁ x) (hobj₁ y)) =
            F.map x.val y.val := by
        have hm := enrichedFunctor_congr_map hF₁ x y
        change (F₁.map x y ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ ≫ F.map x.val y.val at hm
        simpa only [Category.comp_id, Category.id_comp] using hm
      change (mixedHomPresheaf q₁).action xy₁ xy₂ ≫ _ =
        (_ ◁ _) ≫ ((SimplicialPresheafDiagram.restrict _).obj ⟨mixedHomPresheaf q₂⟩).presheaf.action xy₁ xy₂
      rw [SimplicialPresheafDiagram.restrict_action]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, g⟩, h⟩
      let eq1 := congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v))
        (hobj₀ xy₁.1).symm (hobj₁ xy₁.2.unop).symm
      let eq2 := congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v))
        (hobj₀ xy₂.1).symm (hobj₁ xy₂.2.unop).symm
      change (eqToHom eq1).app d ((F.map xy₁.1.val xy₁.2.unop.val).app d
          (((mixedHomPresheaf q₁).action xy₁ xy₂).app d ((f, g), h))) =
        ((mixedHomPresheaf q₂).action (F₀.obj xy₁.1, Opposite.op (F₁.obj xy₁.2.unop))
          (F₀.obj xy₂.1, Opposite.op (F₁.obj xy₂.2.unop))).app d
          (((F₀.map xy₁.1 xy₂.1).app d f, (F₁.map xy₂.2.unop xy₁.2.unop).app d g),
            (eqToHom eq2).app d ((F.map xy₂.1.val xy₂.2.unop.val).app d h))
      rw [mixedHomPresheaf_action_app, mixedHomPresheaf_action_app]
      let hg : (xy₂.1.val ⟶[SSet.{u}] xy₁.2.unop.val).obj d :=
        (eComp SSet.{u} xy₂.1.val xy₂.2.unop.val xy₁.2.unop.val).app d (h, g)
      have hfcomp₁ := congrArg
        (fun k : ((xy₁.1.val ⟶[SSet.{u}] xy₂.1.val) ⊗ (xy₂.1.val ⟶[SSet.{u}] xy₁.2.unop.val)) ⟶
            (F.obj xy₁.1.val ⟶[SSet.{u}] F.obj xy₁.2.unop.val) ↦ k.app d (f, hg))
        (F.map_comp xy₁.1.val xy₂.1.val xy₁.2.unop.val)
      have hfcomp₂ := congrArg
        (fun k : ((xy₂.1.val ⟶[SSet.{u}] xy₂.2.unop.val) ⊗ (xy₂.2.unop.val ⟶[SSet.{u}] xy₁.2.unop.val)) ⟶
            (F.obj xy₂.1.val ⟶[SSet.{u}] F.obj xy₁.2.unop.val) ↦ k.app d (h, g))
        (F.map_comp xy₂.1.val xy₂.2.unop.val xy₁.2.unop.val)
      change (F.map xy₁.1.val xy₁.2.unop.val).app d
        ((eComp SSet.{u} xy₁.1.val xy₂.1.val xy₁.2.unop.val).app d (f, hg)) =
        (eComp SSet.{u} (F.obj xy₁.1.val) (F.obj xy₂.1.val) (F.obj xy₁.2.unop.val)).app d
          ((F.map xy₁.1.val xy₂.1.val).app d f,
            (F.map xy₂.1.val xy₁.2.unop.val).app d hg) at hfcomp₁
      change (F.map xy₂.1.val xy₁.2.unop.val).app d hg =
        (eComp SSet.{u} (F.obj xy₂.1.val) (F.obj xy₂.2.unop.val) (F.obj xy₁.2.unop.val)).app d
          ((F.map xy₂.1.val xy₂.2.unop.val).app d h, (F.map xy₂.2.unop.val xy₁.2.unop.val).app d g)
        at hfcomp₂
      change (eqToHom eq1).app d ((F.map xy₁.1.val xy₁.2.unop.val).app d
          ((eComp SSet.{u} xy₁.1.val xy₂.1.val xy₁.2.unop.val).app d (f, hg))) = _
      rw [hfcomp₁, hfcomp₂]
      have htr1 := BimoduleCollage.transport_comp_eq (C := E₂)
        (hobj₀ xy₁.1).symm (hobj₀ xy₂.1).symm (hobj₁ xy₁.2.unop).symm
      have htr2 := BimoduleCollage.transport_comp_eq (C := E₂)
        (hobj₀ xy₂.1).symm (hobj₁ xy₂.2.unop).symm (hobj₁ xy₁.2.unop).symm
      let Fhg : (F.obj xy₂.1.val ⟶[SSet.{u}] F.obj xy₁.2.unop.val).obj d :=
        (eComp SSet.{u} (F.obj xy₂.1.val) (F.obj xy₂.2.unop.val) (F.obj xy₁.2.unop.val)).app d
          ((F.map xy₂.1.val xy₂.2.unop.val).app d h, (F.map xy₂.2.unop.val xy₁.2.unop.val).app d g)
      have h1 := congrArg
        (fun k : ((F.obj xy₁.1.val ⟶[SSet.{u}] F.obj xy₂.1.val) ⊗
            (F.obj xy₂.1.val ⟶[SSet.{u}] F.obj xy₁.2.unop.val)) ⟶
            ((F₀.obj xy₁.1).val ⟶[SSet.{u}] (F₁.obj xy₁.2.unop).val) ↦
          k.app d ((F.map xy₁.1.val xy₂.1.val).app d f, Fhg)) htr1
      have h2 := congrArg
        (fun k : ((F.obj xy₂.1.val ⟶[SSet.{u}] F.obj xy₂.2.unop.val) ⊗
            (F.obj xy₂.2.unop.val ⟶[SSet.{u}] F.obj xy₁.2.unop.val)) ⟶
            ((F₀.obj xy₂.1).val ⟶[SSet.{u}] (F₁.obj xy₁.2.unop).val) ↦
          k.app d ((F.map xy₂.1.val xy₂.2.unop.val).app d h,
            (F.map xy₂.2.unop.val xy₁.2.unop.val).app d g)) htr2
      let eq0 := congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v))
        (hobj₀ xy₁.1).symm (hobj₀ xy₂.1).symm
      let eqm := congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v))
        (hobj₀ xy₂.1).symm (hobj₁ xy₁.2.unop).symm
      let eqg := congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v))
        (hobj₁ xy₂.2.unop).symm (hobj₁ xy₁.2.unop).symm
      change (eqToHom eq1).app d ((eComp SSet.{u} _ _ _).app d ((F.map xy₁.1.val xy₂.1.val).app d f, Fhg)) =
        (eComp SSet.{u} _ _ _).app d ((eqToHom eq0).app d _, (eqToHom eqm).app d Fhg) at h1
      change (eqToHom eqm).app d Fhg =
        (eComp SSet.{u} _ _ _).app d ((eqToHom eq2).app d _, (eqToHom eqg).app d _) at h2
      change (eqToHom eq1).app d
          ((eComp SSet.{u} _ _ _).app d ((F.map xy₁.1.val xy₂.1.val).app d f, Fhg)) = _
      rw [h1, h2]
      change (eComp SSet.{u} _ _ _).app d
          ((eqToHom eq0).app d ((F.map xy₁.1.val xy₂.1.val).app d f),
            (eComp SSet.{u} _ _ _).app d
              ((eqToHom eq2).app d ((F.map xy₂.1.val xy₂.2.unop.val).app d h),
                (eqToHom eqg).app d ((F.map xy₂.2.unop.val xy₁.2.unop.val).app d g))) = _
      have hf₀ : (eqToHom eq0).app d ((F.map xy₁.1.val xy₂.1.val).app d f) =
          (F₀.map xy₁.1 xy₂.1).app d f := by
        have := congrArg (fun k ↦ k.app d f) (by
          rw [← hmap₀ xy₁.1 xy₂.1]; exact BimoduleCollage.cancel_eqToHom_eq _ _ _ :
            F.map xy₁.1.val xy₂.1.val ≫ eqToHom eq0 = F₀.map xy₁.1 xy₂.1)
        exact this
      have hf₁ : (eqToHom eqg).app d ((F.map xy₂.2.unop.val xy₁.2.unop.val).app d g) =
          (F₁.map xy₂.2.unop xy₁.2.unop).app d g := by
        have := congrArg (fun k ↦ k.app d g) (by
          rw [← hmap₁ xy₂.2.unop xy₁.2.unop]; exact BimoduleCollage.cancel_eqToHom_eq _ _ _ :
            F.map xy₂.2.unop.val xy₁.2.unop.val ≫ eqToHom eqg = F₁.map xy₂.2.unop xy₁.2.unop)
        exact this
      rw [hf₀, hf₁])

private theorem mixedHomMapOfOver_component_weakEquiv {E₁ E₂ : SmallSimplicialCategory.{u}}
    {q₁ : E₁ ⟶ intervalCat.{u}} {q₂ : E₂ ⟶ intervalCat.{u}} (F : E₁ ⟶ E₂) (hF : F ≫ q₂ = q₁)
    (F₀ : fiberCat q₁ 0 ⟶ fiberCat q₂ 0) (hF₀ : F₀ ≫ fiberIncl q₂ 0 = fiberIncl q₁ 0 ≫ F)
    (F₁ : fiberCat q₁ 1 ⟶ fiberCat q₂ 1) (hF₁ : F₁ ≫ fiberIncl q₂ 1 = fiberIncl q₁ 1 ≫ F)
    (hFeq : SimplicialFunctor.IsGeometricEquivalence F) (xy) :
    simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component (mixedHomMapOfOver F hF F₀ hF₀ F₁ hF₁) xy) := by
  have hcomp : SimplicialPresheafDiagram.component (mixedHomMapOfOver F hF F₀ hF₀ F₁ hF₁) xy =
      F.map xy.1.val xy.2.unop.val ≫
        eqToHom (congrArg₂ (fun u v : E₂ ↦ (u ⟶[SSet.{u}] v))
          (congrArg (fun k : fiberCat q₁ 0 ⟶ E₂ ↦ k.obj xy.1) hF₀).symm
          (congrArg (fun k : fiberCat q₁ 1 ⟶ E₂ ↦ k.obj xy.2.unop) hF₁).symm) :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  rw [hcomp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (((JoyalBergner.bergnerWeakEquivalences_iff F).2 hFeq).1 xy.1.val xy.2.unop.val)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- Well-definedness of `toSpacesFunctorAux` under `SimplicialCorrespondence.Equivalence`. -/
private theorem areHomotopic_toSpacesFunctorAux {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {M N : SimplicialCorrespondence C D} (e : M.Equivalence N) :
    AreHomotopic (toSpacesFunctorAux M) (toSpacesFunctorAux N) := by
  let f := e.toFun
  let f₀ := SimplicialCorrespondence.fiberMap f e.over_projection 0
  let f₁ := SimplicialCorrespondence.fiberMap f e.over_projection 1
  have hOver : coherentRealization.map f ≫ overInterval N.projection = overInterval M.projection := by
    rw [overInterval_comp, e.over_projection]
  have hKOver : kanCatMap (coherentRealization.map f) ≫
      kanOverInterval (overInterval N.projection) =
      kanOverInterval (overInterval M.projection) :=
    kanCatMap_comp_kanOverInterval _ hOver
  have hKeq : SimplicialFunctor.IsGeometricEquivalence (kanCatMap (coherentRealization.map f)) :=
    kanCatMap_isGeometricEquivalence _
      ((SimplicialMap.isCategoricalEquivalence_iff_simplicial f).1 e.isCategoricalEquivalence)
  let F₀ : fiberCat (kanOverInterval (overInterval M.projection)) 0 ⟶
      fiberCat (kanOverInterval (overInterval N.projection)) 0 :=
    (fiberKanZeroIso M.projection).inv ≫ kanCatMap (coherentRealization.map f₀) ≫
      (fiberKanZeroIso N.projection).hom
  let F₁ : fiberCat (kanOverInterval (overInterval M.projection)) 1 ⟶
      fiberCat (kanOverInterval (overInterval N.projection)) 1 :=
    (fiberKanOneIso M.projection).inv ≫ kanCatMap (coherentRealization.map f₁) ≫
      (fiberKanOneIso N.projection).hom
  have hF₀ : F₀ ≫ fiberIncl (kanOverInterval (overInterval N.projection)) 0 =
      fiberIncl (kanOverInterval (overInterval M.projection)) 0 ≫
        kanCatMap (coherentRealization.map f) := by
    apply (cancel_epi (fiberKanZeroIso M.projection).hom).1
    dsimp only [F₀]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      Category.assoc, fiberKanZeroIso_hom_incl, ← kanCatMap_comp, ← coherentRealization.map_comp,
      SimplicialCorrespondence.fiberMap_fst, coherentRealization.map_comp, kanCatMap_comp,
      ← fiberKanZeroIso_hom_incl, Category.assoc]
  have hF₁ : F₁ ≫ fiberIncl (kanOverInterval (overInterval N.projection)) 1 =
      fiberIncl (kanOverInterval (overInterval M.projection)) 1 ≫
        kanCatMap (coherentRealization.map f) := by
    apply (cancel_epi (fiberKanOneIso M.projection).hom).1
    dsimp only [F₁]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      Category.assoc, fiberKanOneIso_hom_incl, ← kanCatMap_comp, ← coherentRealization.map_comp,
      SimplicialCorrespondence.fiberMap_fst, coherentRealization.map_comp, kanCatMap_comp,
      ← fiberKanOneIso_hom_incl, Category.assoc]
  let α₀ := mixedHomMapOfOver (kanCatMap (coherentRealization.map f)) hKOver F₀ hF₀ F₁ hF₁
  let iM := gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1)
  let iN := gamma (correspondenceFiber N.projection 0) (correspondenceFiber N.projection 1)
  let eM := SimplicialCategoryProduct.map (fiberKanZeroIso M.projection).hom
    (NativeCoherentOpposite.opHom (fiberKanOneIso M.projection).hom)
  let eN := SimplicialCategoryProduct.map (fiberKanZeroIso N.projection).hom
    (NativeCoherentOpposite.opHom (fiberKanOneIso N.projection).hom)
  let kf := SimplicialCategoryProduct.map (kanCatMap (coherentRealization.map f₀))
    (NativeCoherentOpposite.opHom (kanCatMap (coherentRealization.map f₁)))
  have hfac_prod : eM ≫ SimplicialCategoryProduct.map F₀ (NativeCoherentOpposite.opHom F₁) =
      kf ≫ eN := by
    dsimp only [eM, eN, kf, F₀, F₁]
    rw [productMap_comp, productMap_comp]
    congr 1
    · rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    · rw [← opHom_comp, ← opHom_comp, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let βIso : (SimplicialPresheafDiagram.restrict iM).obj
      ((SimplicialPresheafDiagram.restrict eM).obj
        ((SimplicialPresheafDiagram.restrict
          (SimplicialCategoryProduct.map F₀ (NativeCoherentOpposite.opHom F₁))).obj
          ⟨mixedHomPresheaf (kanOverInterval (overInterval N.projection))⟩)) ⟶
      (SimplicialPresheafDiagram.restrict
        (coherentRealization.map (SSet.opFunctor.map (SSet.opFunctor.map f₀ ⊗ₘ f₁)))).obj
        ((SimplicialPresheafDiagram.restrict iN).obj (correspondenceMixedPresheaf N)) :=
    (SimplicialPresheafDiagram.restrict iM).map
        ((restrictCompIso eM _ _).hom ≫ eqToHom (by rw [hfac_prod]) ≫
          (restrictCompIso kf eN _).inv) ≫
      (restrictCompIso iM kf _).hom ≫
      eqToHom (by dsimp only [iM, iN, eN, kf, correspondenceMixedPresheaf]; rw [← gamma_naturality f₀ f₁]) ≫
      (restrictCompIso _ iN _).inv
  let β : (SimplicialPresheafDiagram.restrict iM).obj (correspondenceMixedPresheaf M) ⟶
      (SimplicialPresheafDiagram.restrict
        (coherentRealization.map (SSet.opFunctor.map (SSet.opFunctor.map f₀ ⊗ₘ f₁)))).obj
        ((SimplicialPresheafDiagram.restrict iN).obj (correspondenceMixedPresheaf N)) :=
    (SimplicialPresheafDiagram.restrict iM).map ((SimplicialPresheafDiagram.restrict eM).map α₀) ≫ βIso
  have hβ : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component β x) := by
    intro x
    have h1 : simplicialGeometricWeakEquivalences
        (SimplicialPresheafDiagram.component
          ((SimplicialPresheafDiagram.restrict iM).map ((SimplicialPresheafDiagram.restrict eM).map α₀)) x) :=
      mixedHomMapOfOver_component_weakEquiv _ hKOver F₀ hF₀ F₁ hF₁ hKeq _
    have hiso : IsIso (SimplicialPresheafDiagram.component βIso x) :=
      isIso_component_of_isIso βIso x
    rw [SimplicialPresheafDiagram.component_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h1
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have hraw : AreHomotopic (rawSpacesFunctor M)
      (U.map (SSet.opFunctor.map f₀ ⊗ₘ f₁) ≫ rawSpacesFunctor N) := by
    have h := presheafToDiagram_areHomotopic_of_weakEquiv
      (fun _ ↦ correspondenceMixedPresheaf_kan M _)
      (fun _ ↦ correspondenceMixedPresheaf_kan N _) β hβ
    have heq : presheafToDiagram
        ((SimplicialPresheafDiagram.restrict
          (coherentRealization.map (SSet.opFunctor.map (SSet.opFunctor.map f₀ ⊗ₘ f₁)))).obj
          ((SimplicialPresheafDiagram.restrict iN).obj (correspondenceMixedPresheaf N)))
        (fun _ ↦ correspondenceMixedPresheaf_kan N _) =
        U.map (SSet.opFunctor.map f₀ ⊗ₘ f₁) ≫ rawSpacesFunctor N :=
      presheafToDiagram_restrict (SSet.opFunctor.map f₀ ⊗ₘ f₁)
        ((SimplicialPresheafDiagram.restrict iN).obj (correspondenceMixedPresheaf N))
        (fun _ ↦ correspondenceMixedPresheaf_kan N _)
    exact heq ▸ h
  have hstep1 : AreHomotopic (toSpacesFunctorAux M)
      (U.map (SSet.opFunctor.map (M.sourceIdentification ≫ f₀) ⊗ₘ
        (M.targetIdentification ≫ f₁)) ≫ rawSpacesFunctor N) := by
    have := AreHomotopic.comp_left
      (U.map (SSet.opFunctor.map M.sourceIdentification ⊗ₘ M.targetIdentification)) hraw
    simpa only [toSpacesFunctorAux, ← Category.assoc, ← U.map_comp,
      tensorHom_comp_tensorHom, Functor.map_comp] using this
  let : (correspondenceFiber N.projection 0).op.Quasicategory := quasicategory_op
  let : ((correspondenceFiber N.projection 0).op ⊗ correspondenceFiber N.projection 1).Quasicategory :=
    quasicategory_tensor
  have hstep2 : AreHomotopic
      (U.map (SSet.opFunctor.map (M.sourceIdentification ≫ f₀) ⊗ₘ
        (M.targetIdentification ≫ f₁)))
      (U.map (SSet.opFunctor.map N.sourceIdentification ⊗ₘ N.targetIdentification)) :=
    areHomotopic_ulift (areHomotopic_tensorHom (areHomotopic_op e.source_comm) e.target_comm)
  exact hstep1.trans (AreHomotopic.comp_right (rawSpacesFunctor N) hstep2)

end ForwardMap

/-! ## Section 6: Backward map from functors `Cᵒᵖ × D ⟶ S` to correspondences -/

section BackwardMap

set_option backward.isDefEq.respectTransparency false

private theorem nerve_quasicategory_of_locallyKan (B : SmallSimplicialCategory.{u})
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) :
    (simplicialNerveFunctor.obj B).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} B) _ _
    (fun x y ↦ hB (ForgetEnrichment.to SSet x) (ForgetEnrichment.to SSet y))

/-- The derived unit `X ⟶ N(K(C[X]))`, a categorical equivalence for every `X`. -/
private def derivedUnit (X : SSet.{u}) :
    X ⟶ simplicialNerveFunctor.obj (kanCatObj (coherentRealization.obj X)) :=
  coherentRealizationAdjunction.unit.app X ≫
    simplicialNerveFunctor.map (kanCatUnit (coherentRealization.obj X))

private theorem isCategoricalEquivalence_derivedUnit (X : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (derivedUnit X) := by
  let := joyalModelCategory.{u}
  have : ∀ x y : kanCatObj (coherentRealization.obj X), (x ⟶[SSet.{u}] y).KanComplex :=
    kanCatObj_locallyKan _
  have hw := JoyalBergner.derivedUnit_weakEquivalence (kanCatUnit (coherentRealization.obj X))
    ((JoyalBergner.bergnerWeakEquivalences_iff _).2 (cgEnrichmentUnit_isGeometricEquivalence _))
  exact (joyalModelCategory_weakEquivalences_iff _).1 hw

private theorem derivedUnit_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ derivedUnit Y =
      derivedUnit X ≫ simplicialNerveFunctor.map (kanCatMap (coherentRealization.map f)) := by
  dsimp only [derivedUnit]
  have hnat : f ≫ coherentRealizationAdjunction.unit.app Y =
      coherentRealizationAdjunction.unit.app X ≫
        simplicialNerveFunctor.map (coherentRealization.map f) :=
    coherentRealizationAdjunction.unit.naturality f
  rw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← simplicialNerveFunctor.map_comp,
    ← simplicialNerveFunctor.map_comp]
  exact congrArg (coherentRealizationAdjunction.unit.app X ≫ simplicialNerveFunctor.map ·)
    (cgEnrichmentUnit_naturality (coherentRealization.map f)).symm

/-- Build a `SimplicialCorrespondence C D` from a pointwise-Kan simplicial presheaf on
`K(C[C]) × K(C[D])ᵒᵖ`. -/
private def collageCorrespondence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (Ψ : SimplicialPresheafDiagram
      (SimplicialCategoryProduct.obj
        (kanCatObj (coherentRealization.obj C))
        (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D)))))
    (hΨ : ∀ xy, (Ψ.presheaf.value xy).KanComplex) :
    SimplicialCorrespondence C D where
  total := simplicialNerveFunctor.obj (BimoduleCollage.cat Ψ.presheaf)
  total_quasicategory := nerve_quasicategory_of_locallyKan _
    (BimoduleCollage.locallyKan Ψ.presheaf (kanCatObj_locallyKan _) (kanCatObj_locallyKan _)
      (fun x y ↦ hΨ (x, Opposite.op y)))
  projection := BimoduleCollage.nerveProj Ψ.presheaf
  sourceIdentification := derivedUnit C ≫ (BimoduleCollage.fiberZeroIso Ψ.presheaf).hom
  sourceEquivalence :=
    (isCategoricalEquivalence_derivedUnit C).comp (.of_isIso _)
  targetIdentification := derivedUnit D ≫ (BimoduleCollage.fiberOneIso Ψ.presheaf).hom
  targetEquivalence :=
    (isCategoricalEquivalence_derivedUnit D).comp (.of_isIso _)

/-- A pointwise weak equivalence of pointwise-Kan presheaves on `K(C[C]) × K(C[D])ᵒᵖ`
induces a strict `SimplicialCorrespondence.Equivalence` of their bimodule collages. -/
private theorem collageCorrespondence_equivalent_of_weakEquiv
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {Ψ₁ Ψ₂ : SimplicialPresheafDiagram
      (SimplicialCategoryProduct.obj
        (kanCatObj (coherentRealization.obj C))
        (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D))))}
    (hΨ₁ : ∀ xy, (Ψ₁.presheaf.value xy).KanComplex)
    (hΨ₂ : ∀ xy, (Ψ₂.presheaf.value xy).KanComplex)
    (α : Ψ₁ ⟶ Ψ₂)
    (hα : ∀ xy, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α xy)) :
    (collageCorrespondence Ψ₁ hΨ₁).Equivalent (collageCorrespondence Ψ₂ hΨ₂) := by
  let α' : SimplicialPresheafDiagram.mk Ψ₁.presheaf ⟶
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map (𝟙 _) (NativeCoherentOpposite.opHom (𝟙 _)))).obj
        ⟨Ψ₂.presheaf⟩ :=
    α ≫ (restrictIdIso Ψ₂).inv
  let F : BimoduleCollage.cat Ψ₁.presheaf ⟶ BimoduleCollage.cat Ψ₂.presheaf :=
    BimoduleCollage.map Ψ₁.presheaf (𝟙 _) (𝟙 _) α'
  have hF_ge : SimplicialFunctor.IsGeometricEquivalence F :=
    BimoduleCollage.isGeometricEquivalence_map Ψ₁.presheaf (𝟙 _) (𝟙 _) α'
      (isGeometricEquivalence_of_isIso _) (isGeometricEquivalence_of_isIso _)
      (fun a b ↦ by
        have hcomp : SimplicialPresheafDiagram.component α' (a, Opposite.op b) =
            SimplicialPresheafDiagram.component α (a, Opposite.op b) ≫ 𝟙 _ := by
          dsimp only [α']
          rw [SimplicialPresheafDiagram.component_comp]
          rfl
        rw [hcomp, Category.comp_id]
        exact hα (a, Opposite.op b))
  have hK₁ : ∀ x y : BimoduleCollage.cat Ψ₁.presheaf, (x ⟶[SSet.{u}] y).KanComplex :=
    BimoduleCollage.locallyKan Ψ₁.presheaf (kanCatObj_locallyKan _) (kanCatObj_locallyKan _)
      (fun x y ↦ hΨ₁ (x, Opposite.op y))
  have hK₂ : ∀ x y : BimoduleCollage.cat Ψ₂.presheaf, (x ⟶[SSet.{u}] y).KanComplex :=
    BimoduleCollage.locallyKan Ψ₂.presheaf (kanCatObj_locallyKan _) (kanCatObj_locallyKan _)
      (fun x y ↦ hΨ₂ (x, Opposite.op y))
  have hN_eq : SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map F) :=
    (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve F).1 hF_ge
  have hcomm : simplicialNerveFunctor.map F ≫ BimoduleCollage.nerveProj Ψ₂.presheaf =
      BimoduleCollage.nerveProj Ψ₁.presheaf := by
    dsimp only [BimoduleCollage.nerveProj]
    rw [← Category.assoc, ← simplicialNerveFunctor.map_comp, BimoduleCollage.map_proj]
  refine ⟨⟨simplicialNerveFunctor.map F, hcomm, hN_eq, ?_, ?_⟩⟩
  · have hstrict : (collageCorrespondence Ψ₁ hΨ₁).sourceIdentification ≫
        SimplicialCorrespondence.fiberMap (simplicialNerveFunctor.map F) hcomm 0 =
        (collageCorrespondence Ψ₂ hΨ₂).sourceIdentification := by
      apply pullback.hom_ext
      · dsimp only [collageCorrespondence, SimplicialCorrespondence.fiberMap]
        rw [Category.assoc, pullback.lift_fst, Category.assoc (derivedUnit C),
          Category.assoc (derivedUnit C),
          ← Category.assoc (BimoduleCollage.fiberZeroIso Ψ₁.presheaf).hom,
          BimoduleCollage.fiberZeroIso_hom_fst,
          ← simplicialNerveFunctor.map_comp,
          BimoduleCollage.fiberZeroIso_hom_fst]
        congr 2
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hstrict]; exact AreHomotopic.refl _
  · have hstrict : (collageCorrespondence Ψ₁ hΨ₁).targetIdentification ≫
        SimplicialCorrespondence.fiberMap (simplicialNerveFunctor.map F) hcomm 1 =
        (collageCorrespondence Ψ₂ hΨ₂).targetIdentification := by
      apply pullback.hom_ext
      · dsimp only [collageCorrespondence, SimplicialCorrespondence.fiberMap]
        rw [Category.assoc, pullback.lift_fst, Category.assoc (derivedUnit D),
          Category.assoc (derivedUnit D),
          ← Category.assoc (BimoduleCollage.fiberOneIso Ψ₁.presheaf).hom,
          BimoduleCollage.fiberOneIso_hom_fst,
          ← simplicialNerveFunctor.map_comp,
          BimoduleCollage.fiberOneIso_hom_fst]
        congr 2
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hstrict]; exact AreHomotopic.refl _

/-- Projective weak-equivalence zigzags of simplicial presheaves on `B`. -/
private abbrev ProjectiveZigzag {B : SmallSimplicialCategory.{u}} :
    SimplicialPresheafDiagram B → SimplicialPresheafDiagram B → Prop :=
  Relation.EqvGen fun Φ Ψ : SimplicialPresheafDiagram B ↦
    ∃ α : Φ ⟶ Ψ, ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α x)

private theorem ProjectiveZigzag.refl {B : SmallSimplicialCategory.{u}}
    (Φ : SimplicialPresheafDiagram B) : ProjectiveZigzag Φ Φ :=
  Relation.EqvGen.refl Φ

private theorem ProjectiveZigzag.fwd {B : SmallSimplicialCategory.{u}}
    {Φ Ψ : SimplicialPresheafDiagram B} (α : Φ ⟶ Ψ)
    (hα : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α x)) :
    ProjectiveZigzag Φ Ψ :=
  Relation.EqvGen.rel Φ Ψ ⟨α, hα⟩

private theorem ProjectiveZigzag.bwd {B : SmallSimplicialCategory.{u}}
    {Φ Ψ : SimplicialPresheafDiagram B} (α : Ψ ⟶ Φ)
    (hα : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α x)) :
    ProjectiveZigzag Φ Ψ :=
  (Relation.EqvGen.rel Ψ Φ ⟨α, hα⟩).symm

private theorem ProjectiveZigzag.trans {B : SmallSimplicialCategory.{u}}
    {Φ Ψ Χ : SimplicialPresheafDiagram B}
    (h₁ : ProjectiveZigzag Φ Ψ) (h₂ : ProjectiveZigzag Ψ Χ) : ProjectiveZigzag Φ Χ :=
  Relation.EqvGen.trans Φ Ψ Χ h₁ h₂

private theorem ProjectiveZigzag.symm {B : SmallSimplicialCategory.{u}}
    {Φ Ψ : SimplicialPresheafDiagram B} (h : ProjectiveZigzag Φ Ψ) : ProjectiveZigzag Ψ Φ :=
  Relation.EqvGen.symm Φ Ψ h

private theorem ProjectiveZigzag.ofIso {B : SmallSimplicialCategory.{u}}
    {Φ Ψ : SimplicialPresheafDiagram B} (e : Φ ≅ Ψ) : ProjectiveZigzag Φ Ψ :=
  .fwd e.hom (fun x ↦ by
    have : IsIso (SimplicialPresheafDiagram.component e.hom x) :=
      isIso_component_of_isIso e.hom x
    exact simplicialGeometricWeakEquivalences.of_isIso _)

private theorem ProjectiveZigzag.restrict {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    {Φ Ψ : SimplicialPresheafDiagram D} (h : ProjectiveZigzag Φ Ψ) :
    ProjectiveZigzag ((SimplicialPresheafDiagram.restrict i).obj Φ)
      ((SimplicialPresheafDiagram.restrict i).obj Ψ) := by
  induction h with
  | refl => exact .refl _
  | rel _ _ hα =>
    obtain ⟨α, hα⟩ := hα
    exact .fwd ((SimplicialPresheafDiagram.restrict i).map α) (fun x ↦ hα (i.obj x))
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Lemma 6.1**: Two pointwise-Kan presheaves on `C[Sᵒᵖ]` presenting the same diagram
`F : U(S) ⟶ spaces.{u}` are connected by a 2-step projective weak-equivalence zigzag. -/
private theorem projectiveZigzag_of_same_diagram {S : SSet.{u}}
    {Φ₁ Φ₂ : SimplicialPresheafDiagram (coherentRealization.obj S.op)}
    (hΦ₁ : ∀ x, (Φ₁.presheaf.value x).KanComplex)
    (hΦ₂ : ∀ x, (Φ₂.presheaf.value x).KanComplex)
    (hEq : presheafToDiagram Φ₁ hΦ₁ = presheafToDiagram Φ₂ hΦ₂) :
    ProjectiveZigzag Φ₁ Φ₂ := by
  let F := presheafToDiagram Φ₁ hΦ₁
  have hF₁ : coherentKanOppositeSpacesDiagram (𝟙 _) Φ₁ hΦ₁ = SSet.opFunctor.{u + 1}.map F :=
    (presheafToDiagram_op Φ₁ hΦ₁).symm
  have hF₂ : coherentKanOppositeSpacesDiagram (𝟙 _) Φ₂ hΦ₂ = SSet.opFunctor.{u + 1}.map F :=
    (presheafToDiagram_op Φ₂ hΦ₂).symm.trans (congrArg SSet.opFunctor.{u + 1}.map hEq.symm)
  let eL : (reverseLift S).obj ((coherentUnstraighteningFunctor (𝟙 _)).obj Φ₁) ≅
      (reverseLift S).obj ((coherentUnstraighteningFunctor (𝟙 _)).obj Φ₂) :=
    pointedPullbackIso F Φ₁ hΦ₁ hF₁ ≪≫ (pointedPullbackIso F Φ₂ hΦ₂ hF₂).symm
  obtain ⟨m, hm⟩ := reverseLift_full eL.hom
  obtain ⟨mInv, hmInv⟩ := reverseLift_full eL.inv
  have hm_iso : IsIso m := by
    have hUinj : ∀ {A B : SSet.{u}} {g₁ g₂ : A ⟶ B}, U.map g₁ = U.map g₂ → g₁ = g₂ :=
      fun hg ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        exact congrArg ULift.down
          (congrArg (fun k : U.obj _ ⟶ U.obj _ ↦ k.app d (ULift.up x)) hg)
    have hFaith : (reverseLift S).Faithful := by
      constructor
      intro X Y f₁ f₂ hf
      apply Over.OverMorphism.ext
      exact SSet.opFunctor.{u}.map_injective (hUinj (congrArg CommaMorphism.left hf))
    refine ⟨⟨mInv, ?_, ?_⟩⟩
    · apply (reverseLift S).map_injective
      rw [(reverseLift S).map_comp, hm, hmInv, eL.hom_inv_id]
      exact ((reverseLift S).map_id _).symm
    · apply (reverseLift S).map_injective
      rw [(reverseLift S).map_comp, hmInv, hm, eL.inv_hom_id]
      exact ((reverseLift S).map_id _).symm
  let X₁ := (coherentUnstraighteningFunctor (𝟙 (coherentRealization.obj S.op))).obj Φ₁
  have hq : rightFibrations X₁.hom := by
    have : ∀ b, (Φ₁.presheaf.value b).KanComplex := hΦ₁
    exact (isRightFibration_iff_rightFibrations _).1
      (coherentUnstraighteningFunctor_isRightFibration (𝟙 _) Φ₁)
  let A := coherentStraighteningAdjunction (𝟙 (coherentRealization.obj S.op))
  let α₁ : (coherentStraighteningFunctor (𝟙 _)).obj X₁ ⟶ Φ₁ :=
    (A.homEquiv X₁ Φ₁).symm (𝟙 X₁)
  let α₂ : (coherentStraighteningFunctor (𝟙 _)).obj X₁ ⟶ Φ₂ :=
    (A.homEquiv X₁ Φ₂).symm m
  have hα₁ : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α₁ x) := by
    intro x
    obtain ⟨s, rfl⟩ := label_surjective x
    apply adjunct_weakEquivalence X₁.hom hq Φ₁ hΦ₁ α₁ s
    have hη : (coherentStraighteningAdjunction (𝟙 (coherentRealization.obj S.op))).homEquiv
        (Over.mk X₁.hom) Φ₁ α₁ = 𝟙 X₁ := Equiv.apply_symm_apply _ _
    rw [hη]
    have : IsIso (coherentFirstFiberMap s (𝟙 X₁)) := by
      have : coherentFirstFiberMap s (𝟙 X₁) = 𝟙 _ := by
        apply pullback.hom_ext <;> simp [coherentFirstFiberMap]
      rw [this]; infer_instance
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have hα₂ : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α₂ x) := by
    intro x
    obtain ⟨s, rfl⟩ := label_surjective x
    apply adjunct_weakEquivalence X₁.hom hq Φ₂ hΦ₂ α₂ s
    have hη : (coherentStraighteningAdjunction (𝟙 (coherentRealization.obj S.op))).homEquiv
        (Over.mk X₁.hom) Φ₂ α₂ = m := Equiv.apply_symm_apply _ _
    rw [hη]
    have hIsoFib : IsIso (coherentFirstFiberMap s m) := by
      change IsIso (((Over.pullback (SSet.const s)).map m).left)
      infer_instance
    exact simplicialGeometricWeakEquivalences.of_isIso _
  exact (ProjectiveZigzag.bwd α₁ hα₁).trans (ProjectiveZigzag.fwd α₂ hα₂)

/-- Chosen projective cofibrant replacement of a simplicial presheaf on `B`. -/
private theorem exists_cofibrantReplacement {B : SmallSimplicialCategory.{u}}
    (Φ : SimplicialPresheafDiagram B) :
    ∃ (Q : SimplicialPresheafDiagram B) (w : Q ⟶ Φ),
      (∀ (M : ModelCategory (SimplicialPresheafDiagram B)),
        letI := M
        cofibrations (SimplicialPresheafDiagram B) =
          SimplicialPresheafDiagram.projectiveCofibrations B →
        IsCofibrant Q) ∧
      (∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component w x)) ∧
      SimplicialPresheafDiagram.projectiveFibrations B w := by
  obtain ⟨M, hC, hW, hF⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B
  let := M
  let fac := factorizationData (cofibrations (SimplicialPresheafDiagram B))
    (trivialFibrations (SimplicialPresheafDiagram B)) (initial.to Φ)
  have hfac_cof : SimplicialPresheafDiagram.projectiveCofibrations B fac.i := by
    have hi : cofibrations (SimplicialPresheafDiagram B) fac.i := fac.hi
    exact hC ▸ hi
  have hQ_cof : ∀ (M' : ModelCategory (SimplicialPresheafDiagram B)),
      letI := M'
      cofibrations (SimplicialPresheafDiagram B) =
        SimplicialPresheafDiagram.projectiveCofibrations B →
      IsCofibrant fac.Z := by
    intro M' hC'
    let := M'
    rw [isCofibrant_iff, cofibration_iff, hC', initialIsInitial.hom_ext (initial.to fac.Z) fac.i]
    exact hfac_cof
  have hp_w : ∀ x, simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component fac.p x) := by
    have hw : weakEquivalences (SimplicialPresheafDiagram B) fac.p := fac.hp.2
    rwa [hW] at hw
  have hp_f : SimplicialPresheafDiagram.projectiveFibrations B fac.p := by
    have hf : fibrations (SimplicialPresheafDiagram B) fac.p := fac.hp.1
    rwa [hF] at hf
  exact ⟨fac.Z, fac.p, hQ_cof, hp_w, hp_f⟩

/-- **Lemma 6.2**: Homotopic diagrams `F₁ ~ F₂ : U(S) ⟶ spaces.{u}` have projective-zigzag
equivalent presenting presheaves on `C[Sᵒᵖ]`. -/
private theorem projectiveZigzag_of_areHomotopic {S : SSet.{u}}
    {F₁ F₂ : U.obj S ⟶ spaces.{u}} (hF : AreHomotopic F₁ F₂)
    {Φ₁ Φ₂ : SimplicialPresheafDiagram (coherentRealization.obj S.op)}
    (hΦ₁ : ∀ x, (Φ₁.presheaf.value x).KanComplex)
    (hΦ₂ : ∀ x, (Φ₂.presheaf.value x).KanComplex)
    (hEq₁ : presheafToDiagram Φ₁ hΦ₁ = F₁)
    (hEq₂ : presheafToDiagram Φ₂ hΦ₂ = F₂) :
    ProjectiveZigzag Φ₁ Φ₂ := by
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  have : (U.obj SSet.coherentIso.{u}).KanComplex :=
    (kanComplex_ulift_iff SSet.coherentIso.{u}).2 inferInstance
  have hC : IsWeaklyContractible (U.obj SSet.coherentIso.{u}) :=
    (isWeaklyContractible_ulift_iff SSet.coherentIso.{u}).2 coherentIso_isWeaklyContractible
  have hne : (ULift.up SSet.coherentIso.x₀ : (U.obj SSet.coherentIso.{u}) _⦋0⦌) ≠
      ULift.up SSet.coherentIso.x₁ := fun heq ↦ coherentIso_x₀_ne_x₁ (congrArg ULift.down heq)
  obtain ⟨H', hH'₀, hH'₁⟩ :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom hC hne F₁ F₂).1 hF
  let H : U.obj (S ⊗ SSet.coherentIso.{u}) ⟶ spaces.{u} :=
    (uliftProdIso S SSet.coherentIso.{u}).hom ≫ H'
  let i₀ : S ⟶ S ⊗ SSet.coherentIso.{u} := lift (𝟙 S) (SSet.const SSet.coherentIso.x₀)
  let i₁ : S ⟶ S ⊗ SSet.coherentIso.{u} := lift (𝟙 S) (SSet.const SSet.coherentIso.x₁)
  let r : S ⊗ SSet.coherentIso.{u} ⟶ S := fst S SSet.coherentIso.{u}
  have hr₀ : i₀ ≫ r = 𝟙 S := lift_fst _ _
  have hr₁ : i₁ ≫ r = 𝟙 S := lift_fst _ _
  have hH₀ : U.map i₀ ≫ H = F₁ := by
    dsimp only [H]
    have hl : U.map i₀ ≫ (uliftProdIso S SSet.coherentIso.{u}).hom =
        lift (𝟙 (U.obj S)) (SSet.const (ULift.up SSet.coherentIso.x₀)) := rfl
    rw [← Category.assoc, hl, hH'₀]
  have hH₁ : U.map i₁ ≫ H = F₂ := by
    dsimp only [H]
    have hl : U.map i₁ ≫ (uliftProdIso S SSet.coherentIso.{u}).hom =
        lift (𝟙 (U.obj S)) (SSet.const (ULift.up SSet.coherentIso.x₁)) := rfl
    rw [← Category.assoc, hl, hH'₁]
  obtain ⟨ΦH, hΦH, hΦH_eq⟩ := exists_presheaf H
  have hΦH_diag : presheafToDiagram ΦH hΦH = H :=
    SSet.opFunctor.{u + 1}.map_injective ((presheafToDiagram_op ΦH hΦH).trans hΦH_eq)
  have hz₀ : ProjectiveZigzag Φ₁
      ((SimplicialPresheafDiagram.restrict (coherentRealization.map (SSet.opFunctor.map i₀))).obj ΦH) :=
    projectiveZigzag_of_same_diagram hΦ₁ (fun _ ↦ hΦH _) (by
      rw [hEq₁, presheafToDiagram_restrict, hΦH_diag, hH₀])
  have hz₁ : ProjectiveZigzag
      ((SimplicialPresheafDiagram.restrict (coherentRealization.map (SSet.opFunctor.map i₁))).obj ΦH)
      Φ₂ :=
    projectiveZigzag_of_same_diagram (fun _ ↦ hΦH _) hΦ₂ (by
      rw [hEq₂, presheafToDiagram_restrict, hΦH_diag, hH₁])
  -- Now compare `restrict C[i₀ᵒᵖ] ΦH` and `restrict C[i₁ᵒᵖ] ΦH` via `extend C[rᵒᵖ]`.
  have hr_eq : SimplicialMap.IsCategoricalEquivalence r :=
    (coherentIsoCylinder S).isCategoricalEquivalence_r
  have hr_op_eq : SimplicialMap.IsCategoricalEquivalence (SSet.opFunctor.map r) :=
    isCategoricalEquivalence_op hr_eq
  have hCr_ge : SimplicialFunctor.IsGeometricEquivalence
      (coherentRealization.map (SSet.opFunctor.map r)) :=
    (SimplicialMap.isCategoricalEquivalence_iff_simplicial _).1 hr_op_eq
  let B₁ := coherentRealization.obj (S ⊗ SSet.coherentIso.{u}).op
  let B₂ := coherentRealization.obj S.op
  let gr : B₁ ⟶ B₂ := coherentRealization.map (SSet.opFunctor.map r)
  obtain ⟨M₁, hC₁, hW₁, hF₁⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B₁
  obtain ⟨M₂, hC₂, hW₂, hF₂⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B₂
  let := M₁; let := M₂
  obtain ⟨Q, w, hQ_cof, hw_w, _⟩ := exists_cofibrantReplacement ΦH
  have : IsCofibrant Q := hQ_cof M₁ hC₁
  let Ψ := ((SimplicialPresheafDiagram.extend gr).obj Q).kanReplacement
  have : IsFibrant Ψ :=
    (SimplicialPresheafDiagram.isFibrant_iff_kanComplex B₂ hF₂ Ψ).2
      ((SimplicialPresheafDiagram.extend gr).obj Q).kanReplacement_value_kanComplex
  let η : (SimplicialPresheafDiagram.extend gr).obj Q ⟶ Ψ :=
    ((SimplicialPresheafDiagram.extend gr).obj Q).kanReplacementUnit
  have hη_w : WeakEquivalence η :=
    (weakEquivalence_iff η).2 (by
      rw [hW₂]; exact ((SimplicialPresheafDiagram.extend gr).obj Q).kanReplacementUnit_component_weakEquivalence)
  let β : Q ⟶ (SimplicialPresheafDiagram.restrict gr).obj Ψ :=
    (SimplicialPresheafDiagram.extendAdjunction gr).homEquiv Q Ψ η
  have hcrit := SimplicialPresheafDiagram.extendAdjunction_weakEquivalenceCriterion
    gr hCr_ge hC₁ hW₁ hF₁ hC₂ hW₂ hF₂ Q Ψ β
  have hβ_w : ∀ x, simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component β x) := by
    have hη_eq : ((SimplicialPresheafDiagram.extendAdjunction gr).homEquiv Q Ψ).symm β = η :=
      Equiv.symm_apply_apply _ η
    have hw' : WeakEquivalence β := hcrit.2 (by rwa [hη_eq])
    have hw'' := (weakEquivalence_iff _).1 hw'
    rwa [hW₁] at hw''
  have hQ_to_Ψ : ProjectiveZigzag ΦH ((SimplicialPresheafDiagram.restrict gr).obj Ψ) :=
    (ProjectiveZigzag.bwd w hw_w).trans (ProjectiveZigzag.fwd β hβ_w)
  have hcomp₀ : coherentRealization.map (SSet.opFunctor.map i₀) ≫ gr = 𝟙 B₂ := by
    rw [← coherentRealization.map_comp, ← SSet.opFunctor.map_comp, hr₀,
      SSet.opFunctor.map_id, coherentRealization.map_id]
  have hcomp₁ : coherentRealization.map (SSet.opFunctor.map i₁) ≫ gr = 𝟙 B₂ := by
    rw [← coherentRealization.map_comp, ← SSet.opFunctor.map_comp, hr₁,
      SSet.opFunctor.map_id, coherentRealization.map_id]
  have hmid₀ : ProjectiveZigzag
      ((SimplicialPresheafDiagram.restrict (coherentRealization.map (SSet.opFunctor.map i₀))).obj ΦH) Ψ :=
    (hQ_to_Ψ.restrict _).trans
      ((ProjectiveZigzag.ofIso (restrictCompIso _ gr Ψ)).trans
        ((ProjectiveZigzag.ofIso (eqToIso (by rw [hcomp₀]))).trans
          (ProjectiveZigzag.ofIso (restrictIdIso Ψ))))
  have hmid₁ : ProjectiveZigzag
      ((SimplicialPresheafDiagram.restrict (coherentRealization.map (SSet.opFunctor.map i₁))).obj ΦH) Ψ :=
    (hQ_to_Ψ.restrict _).trans
      ((ProjectiveZigzag.ofIso (restrictCompIso _ gr Ψ)).trans
        ((ProjectiveZigzag.ofIso (eqToIso (by rw [hcomp₁]))).trans
          (ProjectiveZigzag.ofIso (restrictIdIso Ψ))))
  exact hz₀.trans (hmid₀.trans (hmid₁.symm.trans hz₁))

/-- Derived left Kan extension + pointwise Kan replacement along a geometric equivalence `i : B ⟶ D`. -/
private def pushPresheaf {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (Φ : SimplicialPresheafDiagram B) : SimplicialPresheafDiagram D :=
  ((SimplicialPresheafDiagram.extend i).obj (exists_cofibrantReplacement Φ).choose).kanReplacement

private theorem pushPresheaf_kan {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (Φ : SimplicialPresheafDiagram B) (x : D) :
    ((pushPresheaf i Φ).presheaf.value x).KanComplex :=
  SimplicialPresheafDiagram.kanReplacement_value_kanComplex _ x

/-- **Lemma 6.3**: Pushing a projective weak-equivalence zigzag along a geometric equivalence
`i : B ⟶ D` via `pushPresheaf i` produces a projective weak-equivalence zigzag of pointwise-Kan
presheaves on `D`. -/
private theorem projectiveZigzag_pushPresheaf {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (hi : SimplicialFunctor.IsGeometricEquivalence i)
    {Φ₁ Φ₂ : SimplicialPresheafDiagram B} (h : ProjectiveZigzag Φ₁ Φ₂) :
    ProjectiveZigzag (pushPresheaf i Φ₁) (pushPresheaf i Φ₂) := by
  have hstep : ∀ {X Y : SimplicialPresheafDiagram B} (α : X ⟶ Y),
      (∀ b, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α b)) →
      ProjectiveZigzag (pushPresheaf i X) (pushPresheaf i Y) := by
    intro X Y α hα
    obtain ⟨MB, hCB, hWB, hFB⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B
    obtain ⟨MD, hCD, hWD, hFD⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory D
    let := MB; let := MD
    let QX := (exists_cofibrantReplacement X).choose
    let wX : QX ⟶ X := (exists_cofibrantReplacement X).choose_spec.choose
    let hQX_cof : IsCofibrant QX := (exists_cofibrantReplacement X).choose_spec.choose_spec.1 MB hCB
    let hwX_w := (exists_cofibrantReplacement X).choose_spec.choose_spec.2.1
    let QY := (exists_cofibrantReplacement Y).choose
    let wY : QY ⟶ Y := (exists_cofibrantReplacement Y).choose_spec.choose
    let hQY_cof : IsCofibrant QY := (exists_cofibrantReplacement Y).choose_spec.choose_spec.1 MB hCB
    let hwY_w := (exists_cofibrantReplacement Y).choose_spec.choose_spec.2.1
    let hwY_f := (exists_cofibrantReplacement Y).choose_spec.choose_spec.2.2
    have htriv : trivialFibrations (SimplicialPresheafDiagram B) wY := by
      rw [trivialFibrations, hFB, hWB]; exact ⟨hwY_f, hwY_w⟩
    have hlift_prop : HasLiftingProperty (initial.to QX) wY :=
      (trivialFibrations_llp (SimplicialPresheafDiagram B) ▸
        ((cofibration_iff _).1 ((isCofibrant_iff QX).1 hQX_cof))) wY htriv
    let sq : CommSq (initial.to QY) (initial.to QX) wY (wX ≫ α) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    obtain ⟨liftData⟩ := (hlift_prop.sq_hasLift sq).exists_lift
    let αc : QX ⟶ QY := liftData.l
    have hαc_w : ∀ b, simplicialGeometricWeakEquivalences
        (SimplicialPresheafDiagram.component αc b) := by
      intro b
      have hfac := congrArg (fun k ↦ SimplicialPresheafDiagram.component k b) liftData.fac_right
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp] at hfac
      exact simplicialGeometricWeakEquivalences.of_postcomp _ _ (hwY_w b)
        (hfac.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ (hwX_w b) (hα b))
    -- Ken Brown via `extendAdjunction_weakEquivalenceCriterion`!
    let PY := pushPresheaf i Y
    have hPY_fib : IsFibrant PY :=
      (SimplicialPresheafDiagram.isFibrant_iff_kanComplex D hFD PY).2 (pushPresheaf_kan i Y)
    let ηY : (SimplicialPresheafDiagram.extend i).obj QY ⟶ PY :=
      ((SimplicialPresheafDiagram.extend i).obj QY).kanReplacementUnit
    have hηY_w : WeakEquivalence ηY :=
      (weakEquivalence_iff ηY).2 (by
        rw [hWD]; exact ((SimplicialPresheafDiagram.extend i).obj QY).kanReplacementUnit_component_weakEquivalence)
    have hcrit := SimplicialPresheafDiagram.extendAdjunction_weakEquivalenceCriterion
      i hi hCB hWB hFB hCD hWD hFD
    let βY : QY ⟶ (SimplicialPresheafDiagram.restrict i).obj PY :=
      (SimplicialPresheafDiagram.extendAdjunction i).homEquiv QY PY ηY
    have hadjY_w : WeakEquivalence βY :=
      (hcrit QY PY βY).2 (by
        have hEq : ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv QY PY).symm βY = ηY :=
          Equiv.symm_apply_apply _ ηY
        rwa [hEq])
    let βComp : QX ⟶ (SimplicialPresheafDiagram.restrict i).obj PY :=
      (SimplicialPresheafDiagram.extendAdjunction i).homEquiv QX PY
        ((SimplicialPresheafDiagram.extend i).map αc ≫ ηY)
    have hadjComp_eq : βComp = αc ≫ βY :=
      (SimplicialPresheafDiagram.extendAdjunction i).homEquiv_naturality_left αc ηY
    have hαc_we : WeakEquivalence αc := (weakEquivalence_iff αc).2 (by rw [hWB]; exact hαc_w)
    have hadjComp_w : WeakEquivalence βComp := by
      rw [hadjComp_eq]
      exact (weakEquivalence_iff _).2
        ((weakEquivalences _).comp_mem αc βY ((weakEquivalence_iff _).1 hαc_we)
          ((weakEquivalence_iff _).1 hadjY_w))
    have hExtComp_w : WeakEquivalence ((SimplicialPresheafDiagram.extend i).map αc ≫ ηY) := by
      have hEq : ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv QX PY).symm βComp =
          (SimplicialPresheafDiagram.extend i).map αc ≫ ηY :=
        Equiv.symm_apply_apply _ _
      rw [← hEq]
      exact (hcrit QX PY βComp).1 hadjComp_w
    have hExt_w : ∀ d, simplicialGeometricWeakEquivalences
        (SimplicialPresheafDiagram.component ((SimplicialPresheafDiagram.extend i).map αc) d) := by
      have hw' : WeakEquivalence ((SimplicialPresheafDiagram.extend i).map αc) :=
        (weakEquivalence_iff _).2
          ((weakEquivalences _).of_postcomp _ ηY ((weakEquivalence_iff _).1 hηY_w)
            ((weakEquivalence_iff _).1 hExtComp_w))
      have hw'' := (weakEquivalence_iff _).1 hw'
      rwa [hWD] at hw''
    exact ProjectiveZigzag.fwd (replacementMap ((SimplicialPresheafDiagram.extend i).map αc))
      (fun d ↦ replacementMap_weakEquivalence _ d (hExt_w d))
  induction h with
  | refl => exact .refl _
  | rel _ _ hα =>
    obtain ⟨α, hα⟩ := hα
    exact hstep α hα
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any projective weak-equivalence zigzag of pointwise-Kan presheaves on `K(C[C]) × K(C[D])ᵒᵖ`
induces `SimplicialCorrespondence.Equivalent` on their bimodule collages. -/
private theorem collageCorrespondence_equivalent_of_zigzag
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {Ψ₁ Ψ₂ : SimplicialPresheafDiagram
      (SimplicialCategoryProduct.obj
        (kanCatObj (coherentRealization.obj C))
        (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D))))}
    (hΨ₁ : ∀ xy, (Ψ₁.presheaf.value xy).KanComplex)
    (hΨ₂ : ∀ xy, (Ψ₂.presheaf.value xy).KanComplex)
    (h : ProjectiveZigzag Ψ₁ Ψ₂) :
    (collageCorrespondence Ψ₁ hΨ₁).Equivalent (collageCorrespondence Ψ₂ hΨ₂) := by
  let B := SimplicialCategoryProduct.obj
    (kanCatObj (coherentRealization.obj C))
    (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D)))
  have hkan : ∀ {A₁ A₂ : SimplicialPresheafDiagram B}, ProjectiveZigzag A₁ A₂ →
      (collageCorrespondence A₁.kanReplacement A₁.kanReplacement_value_kanComplex).Equivalent
        (collageCorrespondence A₂.kanReplacement A₂.kanReplacement_value_kanComplex) := by
    intro A₁ A₂ hz
    induction hz with
    | refl => exact SimplicialCorrespondence.Equivalent.refl _
    | rel _ _ hα =>
      obtain ⟨α, hα⟩ := hα
      exact collageCorrespondence_equivalent_of_weakEquiv _ _ (replacementMap α)
        (fun xy ↦ replacementMap_weakEquivalence α xy (hα xy))
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h1 := collageCorrespondence_equivalent_of_weakEquiv hΨ₁
    Ψ₁.kanReplacement_value_kanComplex Ψ₁.kanReplacementUnit
    Ψ₁.kanReplacementUnit_component_weakEquivalence
  have h2 := collageCorrespondence_equivalent_of_weakEquiv hΨ₂
    Ψ₂.kanReplacement_value_kanComplex Ψ₂.kanReplacementUnit
    Ψ₂.kanReplacementUnit_component_weakEquivalence
  exact h1.trans ((hkan h).trans h2.symm)

/-- Backward map of HTT Remark 2.3.1.4: assigns to a functor `F : Cᵒᵖ × D ⟶ S` a
correspondence from `C` to `D`. -/
private def ofSpacesFunctorAux {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : U.obj (C.op ⊗ D) ⟶ spaces.{u}) : SimplicialCorrespondence C D :=
  collageCorrespondence
    (pushPresheaf (gamma C D) (exists_presheaf F).choose)
    (pushPresheaf_kan (gamma C D) (exists_presheaf F).choose)

private theorem equivalent_ofSpacesFunctorAux {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F₁ F₂ : U.obj (C.op ⊗ D) ⟶ spaces.{u}} (hF : AreHomotopic F₁ F₂) :
    (ofSpacesFunctorAux F₁).Equivalent (ofSpacesFunctorAux F₂) := by
  let Φ₁ := (exists_presheaf F₁).choose
  let hΦ₁ := (exists_presheaf F₁).choose_spec.choose
  have hEq₁ : presheafToDiagram Φ₁ hΦ₁ = F₁ :=
    SSet.opFunctor.{u + 1}.map_injective
      ((presheafToDiagram_op Φ₁ hΦ₁).trans (exists_presheaf F₁).choose_spec.choose_spec)
  let Φ₂ := (exists_presheaf F₂).choose
  let hΦ₂ := (exists_presheaf F₂).choose_spec.choose
  have hEq₂ : presheafToDiagram Φ₂ hΦ₂ = F₂ :=
    SSet.opFunctor.{u + 1}.map_injective
      ((presheafToDiagram_op Φ₂ hΦ₂).trans (exists_presheaf F₂).choose_spec.choose_spec)
  have hz := projectiveZigzag_of_areHomotopic hF hΦ₁ hΦ₂ hEq₁ hEq₂
  have hz₂ := projectiveZigzag_pushPresheaf (gamma C D) (isGeometricEquivalence_gamma C D) hz
  exact collageCorrespondence_equivalent_of_zigzag _ _ hz₂

end BackwardMap

/-! ## Section 7: Both inverse laws and the canonical bijection (HTT Remark 2.3.1.4) -/

section InverseLaws

set_option backward.isDefEq.respectTransparency false

/-- Canonical inclusion of `A` into the `0`-fiber of `BimoduleCollage.cat P`. -/
private def collageFiberInl {A B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B))) :
    A ⟶ fiberCat (BimoduleCollage.proj P) 0 where
  obj x := ⟨.inl x, rfl⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- Canonical inclusion of `B` into the `1`-fiber of `BimoduleCollage.cat P`. -/
private def collageFiberInr {A B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B))) :
    B ⟶ fiberCat (BimoduleCollage.proj P) 1 where
  obj y := ⟨.inr y, rfl⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- Helper isomorphism identifying `Ψ` with the restriction of `mixedHomPresheaf (BimoduleCollage.proj Ψ)`
along the canonical fiber inclusions of `BimoduleCollage.cat Ψ`. -/
private def collageMixedPresheafIso {A B : SmallSimplicialCategory.{u}}
    (Ψ : SimplicialPresheafDiagram (SimplicialCategoryProduct.obj A (NativeCoherentOpposite.O B))) :
    Ψ ≅ (SimplicialPresheafDiagram.restrict
      (SimplicialCategoryProduct.map (collageFiberInl Ψ.presheaf)
        (NativeCoherentOpposite.opHom (collageFiberInr Ψ.presheaf)))).obj
      ⟨mixedHomPresheaf (BimoduleCollage.proj Ψ.presheaf)⟩ where
  hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    have hact := SimplicialPresheafDiagram.restrict_action
      (SimplicialCategoryProduct.map (collageFiberInl Ψ.presheaf)
        (NativeCoherentOpposite.opHom (collageFiberInr Ψ.presheaf)))
      ⟨mixedHomPresheaf (BimoduleCollage.proj Ψ.presheaf)⟩ x y
    refine (?_ : Ψ.presheaf.action x y = _).trans hact.symm
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, g⟩, h⟩
    change (Ψ.presheaf.action x y).app d ((f, g), h) =
      ((mixedHomPresheaf (BimoduleCollage.proj Ψ.presheaf)).action
        ((collageFiberInl Ψ.presheaf).obj x.1, Opposite.op ((collageFiberInr Ψ.presheaf).obj x.2.unop))
        ((collageFiberInl Ψ.presheaf).obj y.1, Opposite.op ((collageFiberInr Ψ.presheaf).obj y.2.unop))).app d
        ((f, g), h)
    rw [mixedHomPresheaf_action_app]
    change (Ψ.presheaf.action x y).app d ((f, g), h) =
      (Ψ.presheaf.action x (y.1, x.2)).app d
        ((f, (eId SSet.{u} x.2.unop).app d PUnit.unit),
          (Ψ.presheaf.action (y.1, x.2) y).app d (((eId SSet.{u} y.1).app d PUnit.unit, g), h))
    rw [← BimoduleCollage.action_app_comp]
    congr 2
    exact Prod.ext (BimoduleCollage.comp_eId_app f).symm (BimoduleCollage.eId_comp_app g).symm)
  inv := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    have hact := SimplicialPresheafDiagram.restrict_action
      (SimplicialCategoryProduct.map (collageFiberInl Ψ.presheaf)
        (NativeCoherentOpposite.opHom (collageFiberInr Ψ.presheaf)))
      ⟨mixedHomPresheaf (BimoduleCollage.proj Ψ.presheaf)⟩ x y
    refine hact.trans ?_
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, g⟩, h⟩
    change ((mixedHomPresheaf (BimoduleCollage.proj Ψ.presheaf)).action
        ((collageFiberInl Ψ.presheaf).obj x.1, Opposite.op ((collageFiberInr Ψ.presheaf).obj x.2.unop))
        ((collageFiberInl Ψ.presheaf).obj y.1, Opposite.op ((collageFiberInr Ψ.presheaf).obj y.2.unop))).app d
        ((f, g), h) = (Ψ.presheaf.action x y).app d ((f, g), h)
    rw [mixedHomPresheaf_action_app]
    change (Ψ.presheaf.action x (y.1, x.2)).app d
        ((f, (eId SSet.{u} x.2.unop).app d PUnit.unit),
          (Ψ.presheaf.action (y.1, x.2) y).app d (((eId SSet.{u} y.1).app d PUnit.unit, g), h)) = _
    rw [← BimoduleCollage.action_app_comp]
    congr 2
    exact Prod.ext (BimoduleCollage.comp_eId_app f) (BimoduleCollage.eId_comp_app g))
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

/-- Right inverse on any bimodule collage: `toSpacesFunctorAux (collageCorrespondence Ψ hΨ)`
is homotopic to `presheafToDiagram (restrict (gamma C D) Ψ)`. -/
private theorem areHomotopic_toSpacesFunctor_collageCorrespondence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (Ψ : SimplicialPresheafDiagram
      (SimplicialCategoryProduct.obj
        (kanCatObj (coherentRealization.obj C))
        (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D)))))
    (hΨ : ∀ xy, (Ψ.presheaf.value xy).KanComplex) :
    AreHomotopic (toSpacesFunctorAux (collageCorrespondence Ψ hΨ))
      (presheafToDiagram ((SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ)
        (fun _ ↦ hΨ _)) := by
  let M := collageCorrespondence Ψ hΨ
  let E := BimoduleCollage.cat Ψ.presheaf
  let qE := BimoduleCollage.proj Ψ.presheaf
  let qM := overInterval M.projection
  let ε : coherentRealization.obj (simplicialNerveFunctor.obj E) ⟶ E :=
    coherentRealizationAdjunction.counit.app E
  have hE_kan : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex :=
    BimoduleCollage.locallyKan Ψ.presheaf (kanCatObj_locallyKan _) (kanCatObj_locallyKan _)
      (fun x y ↦ hΨ (x, Opposite.op y))
  have hε_ge : SimplicialFunctor.IsGeometricEquivalence ε :=
    (JoyalBergner.bergnerWeakEquivalences_iff ε).1 (JoyalBergner.derivedCounit_weakEquivalence E)
  have hε_over : ε ≫ qE = qM := counit_proj_eq_overInterval Ψ.presheaf
  have hKε_ge : SimplicialFunctor.IsGeometricEquivalence (kanCatMap ε) :=
    kanCatMap_isGeometricEquivalence ε hε_ge
  have hKε_over : kanCatMap ε ≫ kanOverInterval qE = kanOverInterval qM :=
    kanCatMap_comp_kanOverInterval ε hε_over
  -- Fiber projections of `E` and `kanCatObj E`:
  let inlE₀ : kanCatObj (coherentRealization.obj C) ⟶ fiberCat qE 0 := collageFiberInl Ψ.presheaf
  let inrE₁ : kanCatObj (coherentRealization.obj D) ⟶ fiberCat qE 1 := collageFiberInr Ψ.presheaf
  have hinlE₀ : inlE₀ ≫ fiberIncl qE 0 = BimoduleCollage.inl Ψ.presheaf :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp only [Category.comp_id])
  have hinrE₁ : inrE₁ ≫ fiberIncl qE 1 = BimoduleCollage.inr Ψ.presheaf :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp only [Category.comp_id])
  -- Compute `C[M.sourceIdentification] ≫ C[fst] ≫ ε = uC ≫ inl Ψ.presheaf` by triangle identity!
  have hsrc_tri : coherentRealization.map M.sourceIdentification ≫
      coherentRealization.map
        (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
      ε = kanCatUnit (coherentRealization.obj C) ≫ BimoduleCollage.inl Ψ.presheaf := by
    rw [← Category.assoc, ← coherentRealization.map_comp]
    have hcomp : M.sourceIdentification ≫
        pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        coherentRealizationAdjunction.unit.app C ≫
          simplicialNerveFunctor.map (kanCatUnit (coherentRealization.obj C) ≫
            BimoduleCollage.inl Ψ.presheaf) := by
      dsimp only [M, collageCorrespondence, derivedUnit]
      rw [Category.assoc, BimoduleCollage.fiberZeroIso_hom_fst, Category.assoc,
        ← simplicialNerveFunctor.map_comp]
    rw [hcomp, coherentRealization.map_comp, Category.assoc]
    change coherentRealization.map (coherentRealizationAdjunction.unit.app C) ≫
        ((simplicialNerveFunctor ⋙ coherentRealization).map
            (kanCatUnit (coherentRealization.obj C) ≫ BimoduleCollage.inl Ψ.presheaf) ≫
          coherentRealizationAdjunction.counit.app E) = _
    rw [coherentRealizationAdjunction.counit.naturality, ← Category.assoc]
    have htri : coherentRealization.map (coherentRealizationAdjunction.unit.app C) ≫
        coherentRealizationAdjunction.counit.app (coherentRealization.obj C) = 𝟙 _ :=
      coherentRealizationAdjunction.left_triangle_components C
    rw [htri, Category.id_comp]; rfl
  have htgt_tri : coherentRealization.map M.targetIdentification ≫
      coherentRealization.map
        (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
      ε = kanCatUnit (coherentRealization.obj D) ≫ BimoduleCollage.inr Ψ.presheaf := by
    rw [← Category.assoc, ← coherentRealization.map_comp]
    have hcomp : M.targetIdentification ≫
        pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        coherentRealizationAdjunction.unit.app D ≫
          simplicialNerveFunctor.map (kanCatUnit (coherentRealization.obj D) ≫
            BimoduleCollage.inr Ψ.presheaf) := by
      dsimp only [M, collageCorrespondence, derivedUnit]
      rw [Category.assoc, BimoduleCollage.fiberOneIso_hom_fst, Category.assoc,
        ← simplicialNerveFunctor.map_comp]
    rw [hcomp, coherentRealization.map_comp, Category.assoc]
    change coherentRealization.map (coherentRealizationAdjunction.unit.app D) ≫
        ((simplicialNerveFunctor ⋙ coherentRealization).map
            (kanCatUnit (coherentRealization.obj D) ≫ BimoduleCollage.inr Ψ.presheaf) ≫
          coherentRealizationAdjunction.counit.app E) = _
    rw [coherentRealizationAdjunction.counit.naturality, ← Category.assoc]
    have htri : coherentRealization.map (coherentRealizationAdjunction.unit.app D) ≫
        coherentRealizationAdjunction.counit.app (coherentRealization.obj D) = 𝟙 _ :=
      coherentRealizationAdjunction.left_triangle_components D
    rw [htri, Category.id_comp]; rfl
  -- Define fiber functors `Kε₀, Kε₁` induced by `kanCatMap ε`, and `uE₀, uE₁` induced by `kanCatUnit E`:
  let Kε₀ : fiberCat (kanOverInterval qM) 0 ⟶ fiberCat (kanOverInterval qE) 0 :=
    { obj := fun x ↦ ⟨(kanCatMap ε).obj x.val, by
        have h := congrArg (fun k : kanCatObj (coherentRealization.obj M.total) ⟶ intervalCat.{u} ↦
          (k.obj x.val).down) hKε_over
        exact h.trans x.property⟩
      map := fun x y ↦ (kanCatMap ε).map x.val y.val
      map_id := fun x ↦ (kanCatMap ε).map_id x.val
      map_comp := fun x y z ↦ (kanCatMap ε).map_comp x.val y.val z.val }
  let Kε₁ : fiberCat (kanOverInterval qM) 1 ⟶ fiberCat (kanOverInterval qE) 1 :=
    { obj := fun x ↦ ⟨(kanCatMap ε).obj x.val, by
        have h := congrArg (fun k : kanCatObj (coherentRealization.obj M.total) ⟶ intervalCat.{u} ↦
          (k.obj x.val).down) hKε_over
        exact h.trans x.property⟩
      map := fun x y ↦ (kanCatMap ε).map x.val y.val
      map_id := fun x ↦ (kanCatMap ε).map_id x.val
      map_comp := fun x y z ↦ (kanCatMap ε).map_comp x.val y.val z.val }
  have hKε₀ : Kε₀ ≫ fiberIncl (kanOverInterval qE) 0 =
      fiberIncl (kanOverInterval qM) 0 ≫ kanCatMap ε :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      change (_ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ _; simp only [Category.comp_id, Category.id_comp]; rfl)
  have hKε₁ : Kε₁ ≫ fiberIncl (kanOverInterval qE) 1 =
      fiberIncl (kanOverInterval qM) 1 ≫ kanCatMap ε :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      change (_ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ _; simp only [Category.comp_id, Category.id_comp]; rfl)
  let uE₀ : fiberCat qE 0 ⟶ fiberCat (kanOverInterval qE) 0 :=
    { obj := fun x ↦ ⟨(kanCatUnit E).obj x.val, x.property⟩
      map := fun x y ↦ (kanCatUnit E).map x.val y.val
      map_id := fun x ↦ (kanCatUnit E).map_id x.val
      map_comp := fun x y z ↦ (kanCatUnit E).map_comp x.val y.val z.val }
  let uE₁ : fiberCat qE 1 ⟶ fiberCat (kanOverInterval qE) 1 :=
    { obj := fun x ↦ ⟨(kanCatUnit E).obj x.val, x.property⟩
      map := fun x y ↦ (kanCatUnit E).map x.val y.val
      map_id := fun x ↦ (kanCatUnit E).map_id x.val
      map_comp := fun x y z ↦ (kanCatUnit E).map_comp x.val y.val z.val }
  have huE₀ : uE₀ ≫ fiberIncl (kanOverInterval qE) 0 =
      fiberIncl qE 0 ≫ kanCatUnit E :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      change (_ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ _; simp only [Category.comp_id, Category.id_comp]; rfl)
  have huE₁ : uE₁ ≫ fiberIncl (kanOverInterval qE) 1 =
      fiberIncl qE 1 ≫ kanCatUnit E :=
    EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      change (_ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ _; simp only [Category.comp_id, Category.id_comp]; rfl)
  -- The two composite functors `B₁ ⟶ fiberCat (kanOverInterval qE) 0 × O (fiberCat (kanOverInterval qE) 1)`
  -- are STRICTLY EQUAL by `hsrc_tri` / `htgt_tri` + `cgEnrichmentUnit_naturality`!
  have hpath₀ : kanCatUnit (coherentRealization.obj C) ≫
      kanCatMap (coherentRealization.map M.sourceIdentification) ≫
      (fiberKanZeroIso M.projection).hom ≫ Kε₀ =
      kanCatUnit (coherentRealization.obj C) ≫ inlE₀ ≫ uE₀ := by
    have hincl : (kanCatUnit (coherentRealization.obj C) ≫
        kanCatMap (coherentRealization.map M.sourceIdentification) ≫
        (fiberKanZeroIso M.projection).hom ≫ Kε₀) ≫ fiberIncl (kanOverInterval qE) 0 =
        (kanCatUnit (coherentRealization.obj C) ≫ inlE₀ ≫ uE₀) ≫ fiberIncl (kanOverInterval qE) 0 := by
      rw [Category.assoc, Category.assoc, Category.assoc, hKε₀, ← Category.assoc (fiberKanZeroIso _).hom,
        fiberKanZeroIso_hom_incl, ← kanCatMap_comp, ← kanCatMap_comp, hsrc_tri,
        kanCatMap_comp, ← Category.assoc,
        show kanCatUnit (coherentRealization.obj C) ≫ kanCatMap (kanCatUnit (coherentRealization.obj C)) =
          kanCatUnit (coherentRealization.obj C) ≫ kanCatUnit (kanCatObj (coherentRealization.obj C)) from
          cgEnrichmentUnit_naturality (kanCatUnit (coherentRealization.obj C)),
        Category.assoc,
        show kanCatUnit (kanCatObj (coherentRealization.obj C)) ≫ kanCatMap (BimoduleCollage.inl Ψ.presheaf) =
          BimoduleCollage.inl Ψ.presheaf ≫ kanCatUnit E from
          cgEnrichmentUnit_naturality (BimoduleCollage.inl Ψ.presheaf),
        ← hinlE₀, Category.assoc, ← huE₀, ← Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    refine EnrichedFunctor.ext _ (fun x ↦ Subtype.ext (congrArg (fun k ↦ k.obj x) hincl))
      (fun x y ↦ ?_)
    have hm := enrichedFunctor_congr_map hincl x y
    change (_ ≫ 𝟙 _) ≫ eqToHom _ = _ ≫ 𝟙 _ at hm
    simpa only [Category.comp_id] using hm
  have hpath₁ : kanCatUnit (coherentRealization.obj D) ≫
      kanCatMap (coherentRealization.map M.targetIdentification) ≫
      (fiberKanOneIso M.projection).hom ≫ Kε₁ =
      kanCatUnit (coherentRealization.obj D) ≫ inrE₁ ≫ uE₁ := by
    have hincl : (kanCatUnit (coherentRealization.obj D) ≫
        kanCatMap (coherentRealization.map M.targetIdentification) ≫
        (fiberKanOneIso M.projection).hom ≫ Kε₁) ≫ fiberIncl (kanOverInterval qE) 1 =
        (kanCatUnit (coherentRealization.obj D) ≫ inrE₁ ≫ uE₁) ≫ fiberIncl (kanOverInterval qE) 1 := by
      rw [Category.assoc, Category.assoc, Category.assoc, hKε₁, ← Category.assoc (fiberKanOneIso _).hom,
        fiberKanOneIso_hom_incl, ← kanCatMap_comp, ← kanCatMap_comp, htgt_tri,
        kanCatMap_comp, ← Category.assoc,
        show kanCatUnit (coherentRealization.obj D) ≫ kanCatMap (kanCatUnit (coherentRealization.obj D)) =
          kanCatUnit (coherentRealization.obj D) ≫ kanCatUnit (kanCatObj (coherentRealization.obj D)) from
          cgEnrichmentUnit_naturality (kanCatUnit (coherentRealization.obj D)),
        Category.assoc,
        show kanCatUnit (kanCatObj (coherentRealization.obj D)) ≫ kanCatMap (BimoduleCollage.inr Ψ.presheaf) =
          BimoduleCollage.inr Ψ.presheaf ≫ kanCatUnit E from
          cgEnrichmentUnit_naturality (BimoduleCollage.inr Ψ.presheaf),
        ← hinrE₁, Category.assoc, ← huE₁, ← Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    refine EnrichedFunctor.ext _ (fun x ↦ Subtype.ext (congrArg (fun k ↦ k.obj x) hincl))
      (fun x y ↦ ?_)
    have hm := enrichedFunctor_congr_map hincl x y
    change (_ ≫ 𝟙 _) ≫ eqToHom _ = _ ≫ 𝟙 _ at hm
    simpa only [Category.comp_id] using hm
  -- Assemble the common target functor `j : C[(Cᵒᵖ × D)ᵒᵖ] ⟶ fiberCat (kanOverInterval qE) 0 × O (...)`:
  let st : C.op ⊗ D ⟶ (correspondenceFiber M.projection 0).op ⊗ correspondenceFiber M.projection 1 :=
    SSet.opFunctor.map M.sourceIdentification ⊗ₘ M.targetIdentification
  let eM := SimplicialCategoryProduct.map (fiberKanZeroIso M.projection).hom
    (NativeCoherentOpposite.opHom (fiberKanOneIso M.projection).hom)
  let kε := SimplicialCategoryProduct.map Kε₀ (NativeCoherentOpposite.opHom Kε₁)
  let inE := SimplicialCategoryProduct.map inlE₀ (NativeCoherentOpposite.opHom inrE₁)
  let uE := SimplicialCategoryProduct.map uE₀ (NativeCoherentOpposite.opHom uE₁)
  have hpaths : coherentRealization.map (SSet.opFunctor.map st) ≫
      gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1) ≫ eM ≫ kε =
      gamma C D ≫ inE ≫ uE := by
    rw [← Category.assoc, gamma_naturality M.sourceIdentification M.targetIdentification]
    dsimp only [gamma, eM, kε, inE, uE]
    simp only [Category.assoc, productMap_comp]
    congr 2
    refine congrArg₂ SimplicialCategoryProduct.map hpath₀ ?_
    rw [← opHom_comp, ← opHom_comp, ← opHom_comp, ← opHom_comp, ← opHom_comp, hpath₁]
  -- Path 1: `toSpacesFunctorAux M` ~ `presheafToDiagram (restrict (gamma C D ≫ inE ≫ uE) (mixedHomPresheaf (kanOverInterval qE)))`
  let α₁ := mixedHomMapOfOver (kanCatMap ε) hKε_over Kε₀ hKε₀ Kε₁ hKε₁
  let ΦL := (SimplicialPresheafDiagram.restrict (coherentRealization.map (SSet.opFunctor.map st))).obj
    ((SimplicialPresheafDiagram.restrict
      (gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1))).obj
      (correspondenceMixedPresheaf M))
  let ΦMid := (SimplicialPresheafDiagram.restrict (gamma C D ≫ inE ≫ uE)).obj
    ⟨mixedHomPresheaf (kanOverInterval qE)⟩
  have hL_to_Mid : AreHomotopic (toSpacesFunctorAux M)
      (presheafToDiagram ΦMid (fun _ ↦ kanCatObj_locallyKan _ _ _)) := by
    let gM := gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1)
    let fSt := coherentRealization.map (SSet.opFunctor.map st)
    let β₁Iso : (SimplicialPresheafDiagram.restrict fSt).obj
        ((SimplicialPresheafDiagram.restrict gM).obj
          ((SimplicialPresheafDiagram.restrict eM).obj
            ((SimplicialPresheafDiagram.restrict kε).obj
              ⟨mixedHomPresheaf (kanOverInterval qE)⟩))) ⟶ ΦMid :=
      (SimplicialPresheafDiagram.restrict fSt).map
          ((SimplicialPresheafDiagram.restrict gM).map
              (restrictCompIso eM kε ⟨mixedHomPresheaf (kanOverInterval qE)⟩).hom ≫
            (restrictCompIso gM (eM ≫ kε) ⟨mixedHomPresheaf (kanOverInterval qE)⟩).hom) ≫
        (restrictCompIso fSt (gM ≫ eM ≫ kε) ⟨mixedHomPresheaf (kanOverInterval qE)⟩).hom ≫
        eqToHom (by rw [hpaths])
    let β₁ : ΦL ⟶ ΦMid :=
      (SimplicialPresheafDiagram.restrict fSt).map
        ((SimplicialPresheafDiagram.restrict gM).map
          ((SimplicialPresheafDiagram.restrict eM).map α₁)) ≫ β₁Iso
    have hβ₁ : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component β₁ x) := by
      intro x
      let xy := eM.obj (gM.obj (fSt.obj x))
      have h1 := mixedHomMapOfOver_component_weakEquiv (kanCatMap ε) hKε_over Kε₀ hKε₀ Kε₁ hKε₁ hKε_ge xy
      have hiso : IsIso (SimplicialPresheafDiagram.component β₁Iso x) :=
        isIso_component_of_isIso β₁Iso x
      rw [SimplicialPresheafDiagram.component_comp]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ h1
        (simplicialGeometricWeakEquivalences.of_isIso _)
    have h := presheafToDiagram_areHomotopic_of_weakEquiv
      (fun _ ↦ correspondenceMixedPresheaf_kan M _) (fun _ ↦ kanCatObj_locallyKan _ _ _) β₁ hβ₁
    have heq : presheafToDiagram ΦL (fun _ ↦ correspondenceMixedPresheaf_kan M _) =
        toSpacesFunctorAux M :=
      presheafToDiagram_restrict st
        ((SimplicialPresheafDiagram.restrict
          (gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1))).obj
          (correspondenceMixedPresheaf M))
        (fun _ ↦ correspondenceMixedPresheaf_kan M _)
    exact heq ▸ h
  -- Path 2: `presheafToDiagram (restrict (gamma C D) Ψ)` ~ `presheafToDiagram ΦMid`
  let α₂ := mixedHomMapOfOver (kanCatUnit E) (kanCatUnit_comp_kanOverInterval qE) uE₀ huE₀ uE₁ huE₁
  let eΨ : Ψ ≅ (SimplicialPresheafDiagram.restrict inE).obj ⟨mixedHomPresheaf qE⟩ :=
    collageMixedPresheafIso Ψ
  let β₂Pre : (SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ ⟶
      (SimplicialPresheafDiagram.restrict (gamma C D)).obj
        ((SimplicialPresheafDiagram.restrict inE).obj ⟨mixedHomPresheaf qE⟩) :=
    (SimplicialPresheafDiagram.restrict (gamma C D)).map eΨ.hom
  let β₂Mid : (SimplicialPresheafDiagram.restrict (gamma C D)).obj
        ((SimplicialPresheafDiagram.restrict inE).obj ⟨mixedHomPresheaf qE⟩) ⟶
      (SimplicialPresheafDiagram.restrict (gamma C D)).obj
        ((SimplicialPresheafDiagram.restrict inE).obj
          ((SimplicialPresheafDiagram.restrict uE).obj ⟨mixedHomPresheaf (kanOverInterval qE)⟩)) :=
    (SimplicialPresheafDiagram.restrict (gamma C D)).map
      ((SimplicialPresheafDiagram.restrict inE).map α₂)
  let β₂Post : (SimplicialPresheafDiagram.restrict (gamma C D)).obj
        ((SimplicialPresheafDiagram.restrict inE).obj
          ((SimplicialPresheafDiagram.restrict uE).obj ⟨mixedHomPresheaf (kanOverInterval qE)⟩)) ⟶
      ΦMid :=
    (SimplicialPresheafDiagram.restrict (gamma C D)).map
        (restrictCompIso inE uE ⟨mixedHomPresheaf (kanOverInterval qE)⟩).hom ≫
      (restrictCompIso (gamma C D) (inE ≫ uE) ⟨mixedHomPresheaf (kanOverInterval qE)⟩).hom
  let β₂ : (SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ ⟶ ΦMid :=
    β₂Pre ≫ β₂Mid ≫ β₂Post
  have hβ₂ : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component β₂ x) := by
    intro x
    let xy := inE.obj ((gamma C D).obj x)
    have h1 := mixedHomMapOfOver_component_weakEquiv (kanCatUnit E)
      (kanCatUnit_comp_kanOverInterval qE) uE₀ huE₀ uE₁ huE₁
      (cgEnrichmentUnit_isGeometricEquivalence E) xy
    have hiso₁ : IsIso (SimplicialPresheafDiagram.component β₂Pre x) :=
      isIso_component_of_isIso β₂Pre x
    have hiso₂ : IsIso (SimplicialPresheafDiagram.component β₂Post x) :=
      isIso_component_of_isIso β₂Post x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ h1
        (simplicialGeometricWeakEquivalences.of_isIso _))
  have hR_to_Mid := presheafToDiagram_areHomotopic_of_weakEquiv
    (fun _ ↦ hΨ _) (fun _ ↦ kanCatObj_locallyKan _ _ _) β₂ hβ₂
  exact hL_to_Mid.trans hR_to_Mid.symm

/-- **Right inverse law**: `toSpacesFunctorAux (ofSpacesFunctorAux F)` is homotopic to `F`. -/
private theorem areHomotopic_toSpacesFunctor_ofSpacesFunctor
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : U.obj (C.op ⊗ D) ⟶ spaces.{u}) :
    AreHomotopic (toSpacesFunctorAux (ofSpacesFunctorAux F)) F := by
  let Φ := (exists_presheaf F).choose
  let hΦ := (exists_presheaf F).choose_spec.choose
  have hEq : presheafToDiagram Φ hΦ = F :=
    SSet.opFunctor.{u + 1}.map_injective
      ((presheafToDiagram_op Φ hΦ).trans (exists_presheaf F).choose_spec.choose_spec)
  let Ψ := pushPresheaf (gamma C D) Φ
  have h1 := areHomotopic_toSpacesFunctor_collageCorrespondence Ψ (pushPresheaf_kan (gamma C D) Φ)
  -- Compare `(restrict (gamma C D)).obj Ψ` with `Φ` via `extendAdjunction_weakEquivalenceCriterion`:
  let B₁ := coherentRealization.obj (C.op ⊗ D).op
  let B₂ := SimplicialCategoryProduct.obj (kanCatObj (coherentRealization.obj C))
    (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D)))
  obtain ⟨M₁, hC₁, hW₁, hF₁⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B₁
  obtain ⟨M₂, hC₂, hW₂, hF₂⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B₂
  let := M₁; let := M₂
  let Q := (exists_cofibrantReplacement Φ).choose
  let w : Q ⟶ Φ := (exists_cofibrantReplacement Φ).choose_spec.choose
  have hQ_cof : IsCofibrant Q := (exists_cofibrantReplacement Φ).choose_spec.choose_spec.1 M₁ hC₁
  have hw_w := (exists_cofibrantReplacement Φ).choose_spec.choose_spec.2.1
  have hΨ_fib : IsFibrant Ψ :=
    (SimplicialPresheafDiagram.isFibrant_iff_kanComplex B₂ hF₂ Ψ).2 (pushPresheaf_kan (gamma C D) Φ)
  let η : (SimplicialPresheafDiagram.extend (gamma C D)).obj Q ⟶ Ψ :=
    ((SimplicialPresheafDiagram.extend (gamma C D)).obj Q).kanReplacementUnit
  have hη_w : WeakEquivalence η :=
    (weakEquivalence_iff η).2 (by
      rw [hW₂]; exact ((SimplicialPresheafDiagram.extend (gamma C D)).obj Q).kanReplacementUnit_component_weakEquivalence)
  let β : Q ⟶ (SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ :=
    (SimplicialPresheafDiagram.extendAdjunction (gamma C D)).homEquiv Q Ψ η
  have hcrit := SimplicialPresheafDiagram.extendAdjunction_weakEquivalenceCriterion
    (gamma C D) (isGeometricEquivalence_gamma C D) hC₁ hW₁ hF₁ hC₂ hW₂ hF₂ Q Ψ β
  have hβ_w : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component β x) := by
    have hη_eq : ((SimplicialPresheafDiagram.extendAdjunction (gamma C D)).homEquiv Q Ψ).symm β = η :=
      Equiv.symm_apply_apply _ η
    have hw' := (weakEquivalence_iff β).1 (hcrit.2 (by rwa [hη_eq]))
    rwa [hW₁] at hw'
  -- Pass through `Q.kanReplacement` so both arrows connect pointwise-Kan presheaves:
  have h2 := presheafToDiagram_areHomotopic_of_weakEquiv
    Q.kanReplacement_value_kanComplex
    ((SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ).kanReplacement_value_kanComplex
    (replacementMap β) (fun x ↦ replacementMap_weakEquivalence β x (hβ_w x))
  have h3 := presheafToDiagram_areHomotopic_of_weakEquiv
    (fun _ ↦ pushPresheaf_kan (gamma C D) Φ _)
    ((SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ).kanReplacement_value_kanComplex
    ((SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ).kanReplacementUnit
    ((SimplicialPresheafDiagram.restrict (gamma C D)).obj Ψ).kanReplacementUnit_component_weakEquivalence
  have h4 := presheafToDiagram_areHomotopic_of_weakEquiv
    Q.kanReplacement_value_kanComplex Φ.kanReplacement_value_kanComplex
    (replacementMap w) (fun x ↦ replacementMap_weakEquivalence w x (hw_w x))
  have h5 := presheafToDiagram_areHomotopic_of_weakEquiv
    hΦ Φ.kanReplacement_value_kanComplex
    Φ.kanReplacementUnit Φ.kanReplacementUnit_component_weakEquivalence
  have h6 : AreHomotopic (presheafToDiagram Φ hΦ) F := by
    rw [hEq]; exact AreHomotopic.refl F
  exact h1.trans (h3.trans (h2.symm.trans (h4.trans (h5.symm.trans h6))))

private def overFiberMap {X Y : SSet.{u}} {p : X ⟶ (Δ[1] : SSet.{u})} {q : Y ⟶ (Δ[1] : SSet.{u})}
    (f : X ⟶ Y) (w : f ≫ q = p) (i : Fin 2) :
    correspondenceFiber p i ⟶ correspondenceFiber q i :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, w, pullback.condition])

/-- **Left inverse law, Step A**: Every correspondence `M` is equivalent to the bimodule collage
of its extracted mixed-Hom presheaf restricted along `s, t`. -/
private theorem equivalent_collageCorrespondence_of_correspondence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) :
    let H'M : SimplicialPresheafDiagram
      (SimplicialCategoryProduct.obj
        (kanCatObj (coherentRealization.obj C))
        (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D)))) :=
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map
          (kanCatMap (coherentRealization.map M.sourceIdentification))
          (NativeCoherentOpposite.opHom
            (kanCatMap (coherentRealization.map M.targetIdentification))))).obj
        (correspondenceMixedPresheaf M)
    M.Equivalent (collageCorrespondence H'M (fun _ ↦ correspondenceMixedPresheaf_kan M _)) := by
  intro H'M
  let qM := overInterval M.projection
  let qKM := kanOverInterval qM
  let K := kanCatObj (coherentRealization.obj M.total)
  let pK : simplicialNerveFunctor.obj K ⟶ (Δ[1] : SSet.{u}) :=
    simplicialNerveFunctor.map qKM ≫ intervalNerveIso.hom
  have hunit_comm : derivedUnit M.total ≫ pK = M.projection := by
    dsimp only [derivedUnit, pK]
    rw [Category.assoc, ← Category.assoc (simplicialNerveFunctor.map (kanCatUnit _)),
      ← simplicialNerveFunctor.map_comp, kanCatUnit_comp_kanOverInterval]
    have h := (comp_eq_overInterval_iff M.projection qM (𝟙 _)).1 (Category.id_comp qM)
    rw [Adjunction.homEquiv_unit, simplicialNerveFunctor.map_id] at h
    change (coherentRealizationAdjunction.unit.app M.total ≫ 𝟙 _) ≫
      simplicialNerveFunctor.map qM ≫ intervalNerveIso.hom = M.projection at h
    rw [Category.comp_id] at h
    exact h
  have hK_cat : (simplicialNerveFunctor.obj K).Quasicategory :=
    nerve_quasicategory_of_locallyKan K (kanCatObj_locallyKan _)
  let f₀_K := overFiberMap (derivedUnit M.total) hunit_comm 0
  let f₁_K := overFiberMap (derivedUnit M.total) hunit_comm 1
  -- Identify `correspondenceFiber pK 0` with `N(fiberCat qKM 0)` via `splitIso qKM`:
  have hsplit_comm : simplicialNerveFunctor.map (splitIso qKM).inv ≫ pK =
      BimoduleCollage.nerveProj (mixedHomPresheaf qKM) := by
    dsimp only [pK, BimoduleCollage.nerveProj]
    rw [← Category.assoc, ← simplicialNerveFunctor.map_comp, splitIso_inv_proj]
  have hsplit_hom_comm : simplicialNerveFunctor.map (splitIso qKM).hom ≫
      BimoduleCollage.nerveProj (mixedHomPresheaf qKM) = pK := by
    dsimp only [pK, BimoduleCollage.nerveProj]
    rw [← Category.assoc, ← simplicialNerveFunctor.map_comp, splitIso_hom_proj]
  let fibIso₀ : simplicialNerveFunctor.obj (fiberCat qKM 0) ≅ correspondenceFiber pK 0 :=
    BimoduleCollage.fiberZeroIso (mixedHomPresheaf qKM) ≪≫
      { hom := overFiberMap (simplicialNerveFunctor.map (splitIso qKM).inv) hsplit_comm 0
        inv := overFiberMap (simplicialNerveFunctor.map (splitIso qKM).hom) hsplit_hom_comm 0
        hom_inv_id := by
          apply pullback.hom_ext
          · simp [overFiberMap, ← simplicialNerveFunctor.map_comp, Iso.inv_hom_id]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · simp [overFiberMap, ← simplicialNerveFunctor.map_comp, Iso.hom_inv_id]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let fibIso₁ : simplicialNerveFunctor.obj (fiberCat qKM 1) ≅ correspondenceFiber pK 1 :=
    BimoduleCollage.fiberOneIso (mixedHomPresheaf qKM) ≪≫
      { hom := overFiberMap (simplicialNerveFunctor.map (splitIso qKM).inv) hsplit_comm 1
        inv := overFiberMap (simplicialNerveFunctor.map (splitIso qKM).hom) hsplit_hom_comm 1
        hom_inv_id := by
          apply pullback.hom_ext
          · simp [overFiberMap, ← simplicialNerveFunctor.map_comp, Iso.inv_hom_id]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · simp [overFiberMap, ← simplicialNerveFunctor.map_comp, Iso.hom_inv_id]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hfibIso₀_fst : fibIso₀.hom ≫ pullback.fst pK _ =
      simplicialNerveFunctor.map (fiberIncl qKM 0) := by
    change (BimoduleCollage.fiberZeroIso (mixedHomPresheaf qKM)).hom ≫
        overFiberMap (simplicialNerveFunctor.map (splitIso qKM).inv) hsplit_comm 0 ≫
        pullback.fst pK _ = _
    rw [← Category.assoc]
    dsimp only [overFiberMap]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, BimoduleCollage.fiberZeroIso_hom_fst,
      ← simplicialNerveFunctor.map_comp]
    congr 1
  have hfibIso₁_fst : fibIso₁.hom ≫ pullback.fst pK _ =
      simplicialNerveFunctor.map (fiberIncl qKM 1) := by
    change (BimoduleCollage.fiberOneIso (mixedHomPresheaf qKM)).hom ≫
        overFiberMap (simplicialNerveFunctor.map (splitIso qKM).inv) hsplit_comm 1 ≫
        pullback.fst pK _ = _
    rw [← Category.assoc]
    dsimp only [overFiberMap]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, BimoduleCollage.fiberOneIso_hom_fst,
      ← simplicialNerveFunctor.map_comp]
    congr 1
  have hf₀_eq : f₀_K =
      derivedUnit (correspondenceFiber M.projection 0) ≫
        simplicialNerveFunctor.map (fiberKanZeroIso M.projection).hom ≫ fibIso₀.hom := by
    apply pullback.hom_ext
    · dsimp only [f₀_K, overFiberMap]
      rw [pullback.lift_fst, Category.assoc, Category.assoc, hfibIso₀_fst,
        ← simplicialNerveFunctor.map_comp, fiberKanZeroIso_hom_incl]
      exact derivedUnit_naturality _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hf₁_eq : f₁_K =
      derivedUnit (correspondenceFiber M.projection 1) ≫
        simplicialNerveFunctor.map (fiberKanOneIso M.projection).hom ≫ fibIso₁.hom := by
    apply pullback.hom_ext
    · dsimp only [f₁_K, overFiberMap]
      rw [pullback.lift_fst, Category.assoc, Category.assoc, hfibIso₁_fst,
        ← simplicialNerveFunctor.map_comp, fiberKanOneIso_hom_incl]
      exact derivedUnit_naturality _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hf₀_equiv : SimplicialMap.IsCategoricalEquivalence f₀_K := by
    rw [hf₀_eq]
    exact (isCategoricalEquivalence_derivedUnit _).comp
      ((SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp (.of_isIso _))
  have hf₁_equiv : SimplicialMap.IsCategoricalEquivalence f₁_K := by
    rw [hf₁_eq]
    exact (isCategoricalEquivalence_derivedUnit _).comp
      ((SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp (.of_isIso _))
  -- Intermediate correspondence `M_kan` with total space `N(K)`:
  let M_kan : SimplicialCorrespondence C D :=
    { total := simplicialNerveFunctor.obj K
      total_quasicategory := hK_cat
      projection := pK
      sourceIdentification := M.sourceIdentification ≫ f₀_K
      sourceEquivalence := M.sourceEquivalence.comp hf₀_equiv
      targetIdentification := M.targetIdentification ≫ f₁_K
      targetEquivalence := M.targetEquivalence.comp hf₁_equiv }
  have hM_to_K : M.Equivalent M_kan :=
    ⟨⟨derivedUnit M.total, hunit_comm, isCategoricalEquivalence_derivedUnit M.total,
      AreHomotopic.refl _, AreHomotopic.refl _⟩⟩
  -- Compare `collageCorrespondence H'M _` with `M_kan` via `BimoduleCollage.map`:
  let G₀ : kanCatObj (coherentRealization.obj C) ⟶ fiberCat qKM 0 :=
    kanCatMap (coherentRealization.map M.sourceIdentification) ≫ (fiberKanZeroIso M.projection).hom
  let G₁ : kanCatObj (coherentRealization.obj D) ⟶ fiberCat qKM 1 :=
    kanCatMap (coherentRealization.map M.targetIdentification) ≫ (fiberKanOneIso M.projection).hom
  have hG₀_ge : SimplicialFunctor.IsGeometricEquivalence G₀ :=
    isGeometricEquivalence_comp
      (kanCatMap_isGeometricEquivalence _
        ((SimplicialMap.isCategoricalEquivalence_iff_simplicial _).1 M.sourceEquivalence))
      (isGeometricEquivalence_of_isIso _)
  have hG₁_ge : SimplicialFunctor.IsGeometricEquivalence G₁ :=
    isGeometricEquivalence_comp
      (kanCatMap_isGeometricEquivalence _
        ((SimplicialMap.isCategoricalEquivalence_iff_simplicial _).1 M.targetEquivalence))
      (isGeometricEquivalence_of_isIso _)
  let αH : H'M ⟶
      (SimplicialPresheafDiagram.restrict
        (SimplicialCategoryProduct.map G₀ (NativeCoherentOpposite.opHom G₁))).obj
        ⟨mixedHomPresheaf qKM⟩ :=
    (restrictCompIso _ _ _).hom ≫ eqToHom (by
      dsimp only [G₀, G₁]; rw [productMap_comp, opHom_comp])
  let Φ_M : BimoduleCollage.cat H'M.presheaf ⟶ K :=
    BimoduleCollage.map H'M.presheaf G₀ G₁ αH ≫ (splitIso qKM).inv
  have hΦ_ge : SimplicialFunctor.IsGeometricEquivalence Φ_M :=
    isGeometricEquivalence_comp
      (BimoduleCollage.isGeometricEquivalence_map H'M.presheaf G₀ G₁ αH hG₀_ge hG₁_ge (fun a b ↦ by
        have : IsIso (SimplicialPresheafDiagram.component αH (a, Opposite.op b)) :=
          isIso_component_of_isIso αH (a, Opposite.op b)
        exact simplicialGeometricWeakEquivalences.of_isIso _))
      (isGeometricEquivalence_of_isIso _)
  have hH'M_kan : ∀ x y : BimoduleCollage.cat H'M.presheaf, (x ⟶[SSet.{u}] y).KanComplex :=
    BimoduleCollage.locallyKan H'M.presheaf (kanCatObj_locallyKan _) (kanCatObj_locallyKan _)
      (fun _ _ ↦ correspondenceMixedPresheaf_kan M _)
  have : ∀ x y : K, (x ⟶[SSet.{u}] y).KanComplex := kanCatObj_locallyKan _
  have hNΦ_equiv : SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map Φ_M) :=
    (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve Φ_M).1 hΦ_ge
  have hΦ_comm : simplicialNerveFunctor.map Φ_M ≫ pK = BimoduleCollage.nerveProj H'M.presheaf := by
    dsimp only [Φ_M, pK, BimoduleCollage.nerveProj]
    rw [simplicialNerveFunctor.map_comp, Category.assoc, ← Category.assoc (simplicialNerveFunctor.map (splitIso qKM).inv),
      ← simplicialNerveFunctor.map_comp, splitIso_inv_proj, ← Category.assoc,
      ← simplicialNerveFunctor.map_comp, BimoduleCollage.map_proj]
  have hCol_to_K : (collageCorrespondence H'M (fun _ ↦ correspondenceMixedPresheaf_kan M _)).Equivalent M_kan := by
    refine ⟨⟨simplicialNerveFunctor.map Φ_M, hΦ_comm, hNΦ_equiv, ?_, ?_⟩⟩
    · have hstrict :
          (collageCorrespondence H'M (fun _ ↦ correspondenceMixedPresheaf_kan M _)).sourceIdentification ≫
            SimplicialCorrespondence.fiberMap (simplicialNerveFunctor.map Φ_M) hΦ_comm 0 =
          M_kan.sourceIdentification := by
        apply pullback.hom_ext
        · dsimp only [collageCorrespondence, M_kan, SimplicialCorrespondence.fiberMap]
          rw [Category.assoc, pullback.lift_fst, Category.assoc (derivedUnit C),
            ← Category.assoc (BimoduleCollage.fiberZeroIso H'M.presheaf).hom,
            BimoduleCollage.fiberZeroIso_hom_fst,
            ← simplicialNerveFunctor.map_comp, hf₀_eq, Category.assoc, Category.assoc,
            Category.assoc, hfibIso₀_fst, ← Category.assoc (M.sourceIdentification), derivedUnit_naturality,
            Category.assoc, ← simplicialNerveFunctor.map_comp, ← simplicialNerveFunctor.map_comp]
          congr 2
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hstrict]; exact AreHomotopic.refl _
    · have hstrict :
          (collageCorrespondence H'M (fun _ ↦ correspondenceMixedPresheaf_kan M _)).targetIdentification ≫
            SimplicialCorrespondence.fiberMap (simplicialNerveFunctor.map Φ_M) hΦ_comm 1 =
          M_kan.targetIdentification := by
        apply pullback.hom_ext
        · dsimp only [collageCorrespondence, M_kan, SimplicialCorrespondence.fiberMap]
          rw [Category.assoc, pullback.lift_fst, Category.assoc (derivedUnit D),
            ← Category.assoc (BimoduleCollage.fiberOneIso H'M.presheaf).hom,
            BimoduleCollage.fiberOneIso_hom_fst,
            ← simplicialNerveFunctor.map_comp, hf₁_eq, Category.assoc, Category.assoc,
            Category.assoc, hfibIso₁_fst, ← Category.assoc (M.targetIdentification), derivedUnit_naturality,
            Category.assoc, ← simplicialNerveFunctor.map_comp, ← simplicialNerveFunctor.map_comp]
          congr 2
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hstrict]; exact AreHomotopic.refl _
  exact hM_to_K.trans hCol_to_K.symm

/-- **Left inverse law**: `ofSpacesFunctorAux (toSpacesFunctorAux M)` is equivalent to `M`. -/
private theorem equivalent_ofSpacesFunctor_toSpacesFunctor
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) :
    (ofSpacesFunctorAux (toSpacesFunctorAux M)).Equivalent M := by
  let H'M : SimplicialPresheafDiagram
    (SimplicialCategoryProduct.obj
      (kanCatObj (coherentRealization.obj C))
      (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D)))) :=
    (SimplicialPresheafDiagram.restrict
      (SimplicialCategoryProduct.map
        (kanCatMap (coherentRealization.map M.sourceIdentification))
        (NativeCoherentOpposite.opHom
          (kanCatMap (coherentRealization.map M.targetIdentification))))).obj
      (correspondenceMixedPresheaf M)
  have hH'M_kan : ∀ xy, (H'M.presheaf.value xy).KanComplex :=
    fun _ ↦ correspondenceMixedPresheaf_kan M _
  -- Step 1: Identify `toSpacesFunctorAux M` with `presheafToDiagram (restrict (gamma C D) H'M)`.
  let R := (SimplicialPresheafDiagram.restrict (gamma C D)).obj H'M
  have hR_kan : ∀ x, (R.presheaf.value x).KanComplex := fun _ ↦ hH'M_kan _
  have hF_diag : toSpacesFunctorAux M = presheafToDiagram R hR_kan := by
    dsimp only [toSpacesFunctorAux, rawSpacesFunctor]
    rw [← presheafToDiagram_restrict]
    apply SSet.opFunctor.{u + 1}.map_injective
    apply (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
    rw [presheafToDiagram_op, presheafToDiagram_op, diagram_label, diagram_label]
    congr 1
    apply congrArg liftedSimplicialNerveMap
    have hcomp_assoc : ∀ {A B E : SmallSimplicialCategory.{u}} (f : A ⟶ B) (g : B ⟶ E)
        (k : EnrichedFunctor SSet.{u} E KanCat.{u}ᵒᵖ),
        f.comp SSet.{u} (g.comp SSet.{u} k) = (f ≫ g).comp SSet.{u} k := fun f g k ↦
      EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
        change (f.map _ _ ≫ g.map _ _ ≫ k.map _ _) ≫ 𝟙 _ = (f.map _ _ ≫ g.map _ _) ≫ k.map _ _
        rw [Category.comp_id, Category.assoc])
    have hL1 := coherentKanPresheafLabel_restrict
      (coherentRealization.map (SSet.opFunctor.map (SSet.opFunctor.map M.sourceIdentification ⊗ₘ M.targetIdentification)))
      ((SimplicialPresheafDiagram.restrict
        (gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1))).obj
        (correspondenceMixedPresheaf M))
      (fun _ ↦ correspondenceMixedPresheaf_kan M _)
    have hL2 := coherentKanPresheafLabel_restrict
      (gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1))
      (correspondenceMixedPresheaf M)
      (fun _ ↦ correspondenceMixedPresheaf_kan M _)
    have hR1 := coherentKanPresheafLabel_restrict (gamma C D) H'M hH'M_kan
    have hR2 := coherentKanPresheafLabel_restrict
      (SimplicialCategoryProduct.map
        (kanCatMap (coherentRealization.map M.sourceIdentification))
        (NativeCoherentOpposite.opHom (kanCatMap (coherentRealization.map M.targetIdentification))))
      (correspondenceMixedPresheaf M)
      (fun _ ↦ correspondenceMixedPresheaf_kan M _)
    have hmid : (coherentRealization.map
          (SSet.opFunctor.map (SSet.opFunctor.map M.sourceIdentification ⊗ₘ M.targetIdentification)) ≫
          gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1)).comp SSet.{u}
          (coherentKanPresheafLabel (correspondenceMixedPresheaf M).presheaf
            (fun _ ↦ correspondenceMixedPresheaf_kan M _)) =
        (gamma C D ≫ SimplicialCategoryProduct.map
          (kanCatMap (coherentRealization.map M.sourceIdentification))
          (NativeCoherentOpposite.opHom (kanCatMap (coherentRealization.map M.targetIdentification)))).comp SSet.{u}
          (coherentKanPresheafLabel (correspondenceMixedPresheaf M).presheaf
            (fun _ ↦ correspondenceMixedPresheaf_kan M _)) := by
      rw [gamma_naturality M.sourceIdentification M.targetIdentification]
    exact hL1.trans ((congrArg _ hL2).trans ((hcomp_assoc _ _ _).trans
      (hmid.trans ((hcomp_assoc _ _ _).symm.trans ((congrArg _ hR2).symm.trans hR1.symm)))))
  -- Step 2: Connect the chosen presheaf `Φ` for `toSpacesFunctorAux M` to `R` via a zigzag!
  let Φ := (exists_presheaf (toSpacesFunctorAux M)).choose
  let hΦ := (exists_presheaf (toSpacesFunctorAux M)).choose_spec.choose
  have hΦ_diag : presheafToDiagram Φ hΦ = presheafToDiagram R hR_kan :=
    (SSet.opFunctor.{u + 1}.map_injective
      ((presheafToDiagram_op Φ hΦ).trans
        (exists_presheaf (toSpacesFunctorAux M)).choose_spec.choose_spec)).trans hF_diag
  have hz₁ : ProjectiveZigzag Φ R := projectiveZigzag_of_same_diagram hΦ hR_kan hΦ_diag
  have hz₂ : ProjectiveZigzag (pushPresheaf (gamma C D) Φ) (pushPresheaf (gamma C D) R) :=
    projectiveZigzag_pushPresheaf (gamma C D) (isGeometricEquivalence_gamma C D) hz₁
  -- Step 3: Compare `pushPresheaf (gamma C D) R` with `H'M` via `extendAdjunction_weakEquivalenceCriterion`!
  let B₁ := coherentRealization.obj (C.op ⊗ D).op
  let B₂ := SimplicialCategoryProduct.obj (kanCatObj (coherentRealization.obj C))
    (NativeCoherentOpposite.O (kanCatObj (coherentRealization.obj D)))
  obtain ⟨M₁, hC₁, hW₁, hF₁⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B₁
  obtain ⟨M₂, hC₂, hW₂, hF₂⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B₂
  let := M₁; let := M₂
  let QR := (exists_cofibrantReplacement R).choose
  let wR : QR ⟶ R := (exists_cofibrantReplacement R).choose_spec.choose
  have hQR_cof : IsCofibrant QR := (exists_cofibrantReplacement R).choose_spec.choose_spec.1 M₁ hC₁
  have hwR_w := (exists_cofibrantReplacement R).choose_spec.choose_spec.2.1
  have hH'M_fib : IsFibrant H'M :=
    (SimplicialPresheafDiagram.isFibrant_iff_kanComplex B₂ hF₂ H'M).2 hH'M_kan
  let εR : (SimplicialPresheafDiagram.extend (gamma C D)).obj QR ⟶ H'M :=
    ((SimplicialPresheafDiagram.extendAdjunction (gamma C D)).homEquiv QR H'M).symm wR
  have hεR_w : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component εR x) := by
    have hcrit := SimplicialPresheafDiagram.extendAdjunction_weakEquivalenceCriterion
      (gamma C D) (isGeometricEquivalence_gamma C D) hC₁ hW₁ hF₁ hC₂ hW₂ hF₂ QR H'M wR
    have hwR_we : WeakEquivalence wR := (weakEquivalence_iff wR).2 (by rw [hW₁]; exact hwR_w)
    have hwe := (weakEquivalence_iff εR).1 (hcrit.1 hwR_we)
    rwa [hW₂] at hwe
  have hz₃ : ProjectiveZigzag (pushPresheaf (gamma C D) R) H'M :=
    (ProjectiveZigzag.fwd (replacementMap εR)
      (fun x ↦ replacementMap_weakEquivalence εR x (hεR_w x))).trans
      (ProjectiveZigzag.bwd H'M.kanReplacementUnit H'M.kanReplacementUnit_component_weakEquivalence)
  have hCol_equiv := collageCorrespondence_equivalent_of_zigzag
    (pushPresheaf_kan (gamma C D) Φ) hH'M_kan (hz₂.trans hz₃)
  exact hCol_equiv.trans (equivalent_collageCorrespondence_of_correspondence M).symm

end InverseLaws

section MappingSpaceIdentification

set_option backward.isDefEq.respectTransparency false

private theorem unitVertex_eq_inv {X : SSet.{u}} (x : X _⦋0⦌) :
    EndpointChain.unitVertex x = coherentRealizationObjectsIso.inv.app X x := by
  have h := congrArg (coherentRealizationObjectsIso.inv.app X) (EndpointChain.unitVertex_eq x)
  have hid := ConcreteCategory.congr_hom
    (NatTrans.congr_app coherentRealizationObjectsIso.hom_inv_id X)
    (EndpointChain.unitVertex x)
  exact hid.symm.trans h

private theorem presheafToDiagram_vertex {S : SSet.{u}}
    (Φ : SimplicialPresheafDiagram (coherentRealization.obj S.op))
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) (s : S _⦋0⦌) :
    (spaces.vertexEquiv ((presheafToDiagram Φ hΦ).app (op ⦋0⦌) (ULift.up s))).obj =
      Φ.presheaf.value (EndpointChain.unitVertex (SSet.opObjEquiv.symm s)) := by
  have hdiag : presheafToDiagram Φ hΦ =
      U.map (index S) ≫ liftedSimplicialNerveMap (kanLabel Φ.presheaf hΦ) :=
    SSet.opFunctor.{u + 1}.map_injective
      ((presheafToDiagram_op Φ hΦ).trans (preimage_diagram Φ hΦ).symm)
  rw [hdiag]
  rfl

private theorem gamma_unitVertex (X Y : SSet.{u}) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (gamma X Y).obj
        (EndpointChain.unitVertex (X := (X.op ⊗ Y).op)
          (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x, y))) =
      (EndpointChain.unitVertex x, Opposite.op (EndpointChain.unitVertex y)) := by
  dsimp only [gamma]
  change ((SimplicialCategoryProduct.map (kanCatUnit (coherentRealization.obj X))
      (NativeCoherentOpposite.coherentRealizationOpIso.hom.app Y ≫
        NativeCoherentOpposite.opHom (kanCatUnit (coherentRealization.obj Y)))).obj
      ((coherentRealizationProductComparison X Y.op).obj
        ((coherentRealization.map (opTensorIso X Y).hom).obj
          (EndpointChain.unitVertex (X := (X.op ⊗ Y).op)
            (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x, y)))))) = _
  have h1 : (coherentRealization.map (opTensorIso X Y).hom).obj
      (EndpointChain.unitVertex (X := (X.op ⊗ Y).op)
        (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x, y))) =
      EndpointChain.unitVertex (X := X ⊗ Y.op) (x, SSet.opObjEquiv.symm y) :=
    (EndpointChain.unitVertex_naturality (opTensorIso X Y).hom
      (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x, y))).symm
  rw [h1]
  have h2a : (coherentRealization.map (fst X Y.op)).obj
      (EndpointChain.unitVertex (X := X ⊗ Y.op) (x, SSet.opObjEquiv.symm y)) =
      EndpointChain.unitVertex x :=
    (EndpointChain.unitVertex_naturality (fst X Y.op) (x, SSet.opObjEquiv.symm y)).symm
  have h2b : (coherentRealization.map (snd X Y.op)).obj
      (EndpointChain.unitVertex (X := X ⊗ Y.op) (x, SSet.opObjEquiv.symm y)) =
      EndpointChain.unitVertex (SSet.opObjEquiv.symm y) :=
    (EndpointChain.unitVertex_naturality (snd X Y.op) (x, SSet.opObjEquiv.symm y)).symm
  have hprod : (coherentRealizationProductComparison X Y.op).obj
      (EndpointChain.unitVertex (X := X ⊗ Y.op) (x, SSet.opObjEquiv.symm y)) =
      (EndpointChain.unitVertex x, EndpointChain.unitVertex (SSet.opObjEquiv.symm y)) :=
    Prod.ext h2a h2b
  rw [hprod]
  refine Prod.ext rfl ?_
  change Opposite.op ((kanCatUnit (coherentRealization.obj Y)).obj
    ((NativeCoherentOpposite.coherentRealizationOpIso.hom.app Y).obj
      (EndpointChain.unitVertex (SSet.opObjEquiv.symm y))).unop) = _
  rw [unitVertex_eq_inv (SSet.opObjEquiv.symm y), unitVertex_eq_inv y]
  exact congrArg (fun z : NativeCoherentOpposite.O (coherentRealization.obj Y) ↦
      Opposite.op ((kanCatUnit (coherentRealization.obj Y)).obj z.unop))
    (coherentRealizationOpIso_hom_vertex y)

private theorem toSpacesFunctorAux_vertex_eq
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) (c : C _⦋0⦌) (d : D _⦋0⦌) :
    (spaces.vertexEquiv
        ((toSpacesFunctorAux M).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c, d)))).obj =
      ((kanCatUnit (coherentRealization.obj M.total)).obj
          (coherentRealizationObjectsIso.inv.app M.total
            ((M.sourceIdentification ≫
              pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) c))
        ⟶[SSet.{u}]
        (kanCatUnit (coherentRealization.obj M.total)).obj
          (coherentRealizationObjectsIso.inv.app M.total
            ((M.targetIdentification ≫
              pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) d))) := by
  let c₀ : (correspondenceFiber M.projection 0) _⦋0⦌ := M.sourceIdentification.app (op ⦋0⦌) c
  let d₁ : (correspondenceFiber M.projection 1) _⦋0⦌ := M.targetIdentification.app (op ⦋0⦌) d
  have heval : (toSpacesFunctorAux M).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c, d)) =
      (rawSpacesFunctor M).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c₀, d₁)) := rfl
  rw [heval, rawSpacesFunctor, presheafToDiagram_vertex]
  change (correspondenceMixedPresheaf M).presheaf.value
      ((gamma (correspondenceFiber M.projection 0) (correspondenceFiber M.projection 1)).obj
        (EndpointChain.unitVertex (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm c₀, d₁)))) = _
  rw [gamma_unitVertex]
  have hc₀ : ((fiberKanZeroIso M.projection).hom.obj (EndpointChain.unitVertex c₀)).val =
      (kanCatUnit (coherentRealization.obj M.total)).obj
        (coherentRealizationObjectsIso.inv.app M.total
          ((M.sourceIdentification ≫
            pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) c)) := by
    have h1 := congrArg (fun F : kanCatObj (coherentRealization.obj (correspondenceFiber M.projection 0)) ⟶
        kanCatObj (coherentRealization.obj M.total) ↦ F.obj (EndpointChain.unitVertex c₀))
      (fiberKanZeroIso_hom_incl M.projection)
    have h2 : (coherentRealization.map
        (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).obj
          (EndpointChain.unitVertex c₀) =
        EndpointChain.unitVertex
          ((M.sourceIdentification ≫
            pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) c) :=
      (EndpointChain.unitVertex_naturality
        (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) c₀).symm
    exact h1.trans (h2.trans (unitVertex_eq_inv _))
  have hd₁ : ((fiberKanOneIso M.projection).hom.obj (EndpointChain.unitVertex d₁)).val =
      (kanCatUnit (coherentRealization.obj M.total)).obj
        (coherentRealizationObjectsIso.inv.app M.total
          ((M.targetIdentification ≫
            pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) d)) := by
    have h1 := congrArg (fun F : kanCatObj (coherentRealization.obj (correspondenceFiber M.projection 1)) ⟶
        kanCatObj (coherentRealization.obj M.total) ↦ F.obj (EndpointChain.unitVertex d₁))
      (fiberKanOneIso_hom_incl M.projection)
    have h2 : (coherentRealization.map
        (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).obj
          (EndpointChain.unitVertex d₁) =
        EndpointChain.unitVertex
          ((M.targetIdentification ≫
            pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) d) :=
      (EndpointChain.unitVertex_naturality
        (pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) d₁).symm
    exact h1.trans (h2.trans (unitVertex_eq_inv _))
  change (((fiberKanZeroIso M.projection).hom.obj (EndpointChain.unitVertex c₀)).val ⟶[SSet.{u}]
      ((fiberKanOneIso M.projection).hom.obj (EndpointChain.unitVertex d₁)).val) = _
  rw [hc₀, hd₁]

private theorem toSpacesFunctorAux_mappingSpace_weakEquiv
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) (c : C _⦋0⦌) (d : D _⦋0⦌) :
    let x : coherentRealization.obj M.total :=
      coherentRealizationObjectsIso.inv.app M.total
        ((M.sourceIdentification ≫
          pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) c)
    let y : coherentRealization.obj M.total :=
      coherentRealizationObjectsIso.inv.app M.total
        ((M.targetIdentification ≫
          pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) d)
    ∃ w : (x ⟶[SSet.{u}] y) ⟶
      (spaces.vertexEquiv
        ((toSpacesFunctorAux M).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c, d)))).obj,
      simplicialGeometricWeakEquivalences w := by
  intro x y
  refine ⟨(kanCatUnit (coherentRealization.obj M.total)).map x y ≫
      eqToHom (toSpacesFunctorAux_vertex_eq M c d).symm, ?_⟩
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (((JoyalBergner.bergnerWeakEquivalences_iff _).2
      (cgEnrichmentUnit_isGeometricEquivalence (coherentRealization.obj M.total))).1 x y)
    (simplicialGeometricWeakEquivalences.of_isIso _)

end MappingSpaceIdentification

end
end HigherToposTheory
end

/-! ## Section 8: Public API (HTT Remark 2.3.1.4) -/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-- The forward map of [HTT Remark 2.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115)
(April 9, 2017, printed p. 97): sends an equivalence class of correspondences from `C` to `D`
to the equivalence class of the associated functor `Cᵒᵖ × D ⟶ S`. -/
def correspondenceToSpacesFunctor (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    CorrespondenceClass C D → SpacesFunctorClass C D :=
  Quotient.lift (fun M ↦ Quotient.mk (spacesFunctorSetoid C D) (toSpacesFunctorAux M))
    (fun _ _ h ↦ h.elim fun e ↦ Quotient.sound (areHomotopic_toSpacesFunctorAux e))

/-- The backward map of [HTT Remark 2.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115)
(April 9, 2017, printed p. 97): sends an equivalence class of functors `Cᵒᵖ × D ⟶ S` to the
equivalence class of the associated correspondence from `C` to `D`. -/
def spacesFunctorToCorrespondence (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    SpacesFunctorClass C D → CorrespondenceClass C D :=
  Quotient.lift (fun F ↦ Quotient.mk (SimplicialCorrespondence.setoid C D) (ofSpacesFunctorAux F))
    (fun _ _ h ↦ Quotient.sound (equivalent_ofSpacesFunctorAux h))

/-- Left-inverse law for [HTT Remark 2.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115). -/
@[simp]
theorem spacesFunctorToCorrespondence_correspondenceToSpacesFunctor
    (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (q : CorrespondenceClass C D) :
    spacesFunctorToCorrespondence C D (correspondenceToSpacesFunctor C D q) = q :=
  Quotient.inductionOn q fun M ↦ Quotient.sound (equivalent_ofSpacesFunctor_toSpacesFunctor M)

/-- Right-inverse law for [HTT Remark 2.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115). -/
@[simp]
theorem correspondenceToSpacesFunctor_spacesFunctorToCorrespondence
    (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (q : SpacesFunctorClass C D) :
    correspondenceToSpacesFunctor C D (spacesFunctorToCorrespondence C D q) = q :=
  Quotient.inductionOn q fun F ↦ Quotient.sound (areHomotopic_toSpacesFunctor_ofSpacesFunctor F)

/-- **Mapping-space identification for HTT Remark 2.3.1.4 (generalizing Fact 2.3.1.2).**
For any correspondence `M` from `C` to `D`, the class `correspondenceToSpacesFunctor C D ⟦M⟧`
has a representative `F : (SSet.uliftFunctor.{u + 1, u}).obj (C.op ⊗ D) ⟶ spaces.{u}` such that,
for all vertices `c : C _⦋0⦌` and `d : D _⦋0⦌`, there is a weak homotopy equivalence
(`simplicialGeometricWeakEquivalences`) from the simplicial set of morphisms from `c` to `d` in
`coherentRealization.obj M.total` (transported along `M.sourceIdentification` and
`M.targetIdentification`) to the Kan complex `F(c, d)`. -/
theorem correspondenceToSpacesFunctor_exists_mappingSpace_weakEquiv
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : SimplicialCorrespondence C D) :
    ∃ F : (SSet.uliftFunctor.{u + 1, u}).obj (C.op ⊗ D) ⟶ spaces.{u},
      correspondenceToSpacesFunctor C D (Quotient.mk (SimplicialCorrespondence.setoid C D) M) =
          Quotient.mk (spacesFunctorSetoid C D) F ∧
        ∀ (c : C _⦋0⦌) (d : D _⦋0⦌),
          let x : coherentRealization.obj M.total :=
            coherentRealizationObjectsIso.inv.app M.total
              ((M.sourceIdentification ≫
                pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) c)
          let y : coherentRealization.obj M.total :=
            coherentRealizationObjectsIso.inv.app M.total
              ((M.targetIdentification ≫
                pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1))).app (op ⦋0⦌) d)
          ∃ w : (x ⟶[SSet.{u}] y) ⟶
            (spaces.vertexEquiv
              (F.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm c, d)))).obj,
            simplicialGeometricWeakEquivalences w :=
  ⟨toSpacesFunctorAux M, rfl, fun c d ↦ toSpacesFunctorAux_mappingSpace_weakEquiv M c d⟩

/-- **HTT Remark 2.3.1.4 (April 9, 2017, printed p. 97, PDF p. 115).**
For any small ∞-categories `C` and `D`, there is a canonical bijection between equivalence classes
of correspondences from `C` to `D` (`SimplicialCorrespondence C D` up to categorical equivalence
over `Δ¹` commuting with both endpoint identifications up to equivalence) and equivalence classes
of functors `Cᵒᵖ × D ⟶ S` (`AreHomotopic` classes of maps `L(Cᵒᵖ × D) ⟶ spaces.{u}`).
The final sentence of Remark 2.3.1.4 (that a more precise Quillen equivalence between certain model
categories can be proved) is not formalized. -/
@[expose]
def correspondenceEquivSpacesFunctor (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    CorrespondenceClass C D ≃ SpacesFunctorClass C D where
  toFun := correspondenceToSpacesFunctor C D
  invFun := spacesFunctorToCorrespondence C D
  left_inv := spacesFunctorToCorrespondence_correspondenceToSpacesFunctor C D
  right_inv := correspondenceToSpacesFunctor_spacesFunctorToCorrespondence C D

@[simp]
theorem correspondenceEquivSpacesFunctor_apply (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] (x : CorrespondenceClass C D) :
    correspondenceEquivSpacesFunctor C D x = correspondenceToSpacesFunctor C D x :=
  rfl

@[simp]
theorem correspondenceEquivSpacesFunctor_symm_apply (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] (y : SpacesFunctorClass C D) :
    (correspondenceEquivSpacesFunctor C D).symm y = spacesFunctorToCorrespondence C D y :=
  rfl

/-- Corollary identifying equivalence classes of correspondences from `C` to `D` with isomorphism
classes in the homotopy category `hFun(Cᵒᵖ × D, S)` of functors `Cᵒᵖ × D ⟶ S`
(combining [HTT Remark 2.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115) with
[HTT Proposition 2.2.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=111)). -/
@[expose]
def correspondenceEquivFunctorIsoClasses (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    CorrespondenceClass C D ≃
      (hoFunctor ⋙ isomorphismClasses).obj
        (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (C.op ⊗ D)) spaces.{u}) :=
  (correspondenceEquivSpacesFunctor C D).trans
    ((Quotient.congr (Equiv.refl _) (fun f g ↦ areHomotopic_iff_areLeftHomotopic f g)).trans
      (leftHomotopyClassesEquivIsoClasses
        ((SSet.uliftFunctor.{u + 1, u}).obj (C.op ⊗ D)) spaces.{u}))

end
end HigherToposTheory
end
