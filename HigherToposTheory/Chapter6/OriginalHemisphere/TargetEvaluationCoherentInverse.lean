module

public import HigherToposTheory.Chapter6.OriginalHemisphere.NativeFatBoundaryFactorization
import all HigherToposTheory.Chapter6.OriginalHemisphere.NativeFatBoundaryFactorization
public import HigherToposTheory.Chapter6.OriginalHemisphere.FatJoinComparisonMono
import all HigherToposTheory.Chapter6.OriginalHemisphere.FatJoinComparisonMono
public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import all LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary

/-!
The inverse to the target comparison with its prescribed homotopy over the
last-vertex evaluation.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev endInclusion (A : SSet.{u}) (i : SSet.coherentIso.{u} _⦋0⦌) :
    A ⟶ A ⊗ SSet.coherentIso.{u} :=
  lift (𝟙 A) (SSet.const i)

private theorem endInclusion_natural {A B : SSet.{u}} (m : A ⟶ B)
    (i : SSet.coherentIso.{u} _⦋0⦌) :
    endInclusion A i ≫ (m ▷ SSet.coherentIso.{u}) = m ≫ endInclusion B i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- Choose the inverse over the same base together with the homotopy
from its composite on the source to the identity. The homotopy fixes the
base on the entire coherent interval. -/
theorem exists_coherentInverseOverRightFibration {S : SSet.{u}} [S.Quasicategory]
    {A B : Over S} [B.left.Quasicategory] (f : A ⟶ B) (h : categoricalEquivalences f.left)
    (hp : IsRightFibration A.hom) :
    ∃ (r : B ⟶ A) (H : A.left ⊗ SSet.coherentIso.{u} ⟶ A.left),
      categoricalEquivalences r.left ∧
      endInclusion A.left SSet.coherentIso.x₀ ≫ H = (f ≫ r).left ∧
      endInclusion A.left SSet.coherentIso.x₁ ≫ H = 𝟙 A.left ∧
      H ≫ A.hom = fst _ _ ≫ A.hom := by
  let F := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations f.left
  have hi := quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ F.hi
  have hp' : categoricalEquivalences F.p :=
    categoricalEquivalences.of_precomp F.i F.p hi.2 (by rw [F.fac]; exact h)
  have ht : (monomorphisms SSet.{u}).rlp F.p := by
    rw [← categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨(categoricalFibrations_iff_quasicategoryIsofibrations _).2 F.hp, hp'⟩
  obtain ⟨s, K, hs, hK₀, hK₁, hKb⟩ := exists_coherentSection_of_rlp_monomorphisms ht
  let sq : CommSq (𝟙 A.left) F.i A.hom (F.p ≫ B.hom) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, F.fac, CategoryTheory.Over.w]⟩
  let : sq.HasLift := (F.hi _ (quasicategoryIsofibrations_of_isRightFibration hp)).sq_hasLift sq
  let r : B ⟶ A := Over.homMk (s ≫ sq.lift) (by
    rw [Category.assoc, sq.fac_right, ← Category.assoc, hs, Category.id_comp])
  refine ⟨r, (F.i ▷ SSet.coherentIso.{u}) ≫ K ≫ sq.lift, ?_, ?_, ?_, ?_⟩
  · exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_postcomp s F.p hp' (hs.symm ▸ categoricalEquivalences.id_mem _))
      (categoricalEquivalences.of_precomp F.i sq.lift hi.2 (sq.fac_left.symm ▸ categoricalEquivalences.id_mem _))
  · change _ = f.left ≫ s ≫ sq.lift
    rw [← Category.assoc, endInclusion_natural, Category.assoc, ← Category.assoc (endInclusion F.Z _),
      show endInclusion F.Z SSet.coherentIso.x₀ ≫ K = F.p ≫ s from hK₀,
      Category.assoc, reassoc_of% F.fac]
  · rw [← Category.assoc, endInclusion_natural, Category.assoc, ← Category.assoc (endInclusion F.Z _),
      show endInclusion F.Z SSet.coherentIso.x₁ ≫ K = 𝟙 _ from hK₁, Category.id_comp, sq.fac_left]
  · simp only [Category.assoc]
    rw [sq.fac_right, reassoc_of% hKb, whiskerRight_fst_assoc,
      reassoc_of% F.fac, CategoryTheory.Over.w]

private theorem epi_collapseUpper (i : ℕ) :
    Epi (collapseUpper (equatorUpper.{u} i)) := by
  let a := (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ Δ[1])
  let j := equatorUpper.{u} i
  let c := collapseUpper j
  let t := pointMap (Upper.{u} i)
  let : Epi t := epi_of_epi_fac (SSet.stdSimplex.isTerminalObj₀.hom_ext
    ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Upper i) ≫ t) (𝟙 _))
  refine ⟨fun {D} f g h ↦ ?_⟩
  change c ≫ f = c ≫ g at h
  refine (fatPoint_isPushout (Equator.{u} i)).hom_ext ?_ ?_
  · have hf : pushout.inl a j ≫ c = fatPointCylinder (Equator.{u} i) := pushout.inl_desc _ _ _
    calc
      _ = (pushout.inl a j ≫ c) ≫ f := by rw [hf]
      _ = (pushout.inl a j ≫ c) ≫ g := by simp only [Category.assoc, h]
      _ = _ := by rw [hf]
  · apply (cancel_epi t).1
    have hf : pushout.inr a j ≫ c = t ≫ fatJoinInr (Equator.{u} i) point := pushout.inr_desc _ _ _
    calc
      _ = (pushout.inr a j ≫ c) ≫ f := by rw [hf, Category.assoc]
      _ = (pushout.inr a j ≫ c) ≫ g := by simp only [Category.assoc, h]
      _ = _ := by rw [hf, Category.assoc]

private theorem mono_nativeTargetComparison {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : Edge x y) (i : ℕ) : Mono (nativeTargetComparison e i) := by
  let : Epi (fatJoinComparison (Equator.{u} i) point) := epi_fatJoinComparison _ _
  let : Epi (collapseUpper (equatorUpper.{u} i)) := epi_collapseUpper i
  let : Mono (simplicialOvercategoryRestrict (p := rightConeDiagram e (Equator i))
      (fatJoinComparison (Equator.{u} i) point) rfl) :=
    mono_simplicialOvercategoryRestrict_of_epi _ rfl
  let : Mono (simplicialOvercategoryRestrict (collapseUpper (equatorUpper.{u} i))
      (collapseUpper_diagram e _)) := mono_simplicialOvercategoryRestrict_of_epi _ _
  unfold nativeTargetComparison hemisphereTargetComparison
  infer_instance

public abbrev nativeTargetCones {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ) :
    Over (boundarySlice e) :=
  Over.mk (coneEvaluation (overcategoryVertex e) (SSet.const (boundaryLastVertex i)))

public def nativeTargetIncl {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ) :
    nativeTargetCones e i ⟶ targetOver e i :=
  Over.homMk (nativeTargetComparison e i) (by
    change nativeTargetComparison e i ≫ (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) = _
    rw [← Category.assoc, nativeTargetComparison_evaluation, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl)

attribute [local instance] quasicategory_simplicialOvercategory

/-- The evaluation of the literal joined equator admits a retraction over
the unchanged iterated slice. Its left inverse equation is strict. -/
theorem exists_nativeTargetRetract {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (i : ℕ) :
    ∃ k : targetOver e i ⟶ nativeTargetCones e i,
      nativeTargetIncl e i ≫ k = 𝟙 _ ∧ categoricalEquivalences k.left := by
  let r := nativeTargetIncl e i
  let R := nativeTargetCones e i
  have hR : IsRightFibration R.hom := by
    let : Mono (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) :=
      stdSimplex.isTerminalObj₀.mono_from _
    exact isRightFibration_simplicialOvercategoryRestrict _ _
  have hFib : categoricalFibrations R.hom :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration hR)
  let sq : CommSq (𝟙 R.left) r.left R.hom (targetOver e i).hom :=
    ⟨by rw [Category.id_comp, CategoryTheory.Over.w]⟩
  have hr : categoricalEquivalences r.left := nativeTargetComparison_categoricalEquivalences e i
  let : sq.HasLift := (hFib _ ⟨mono_nativeTargetComparison e i, hr⟩).sq_hasLift sq
  refine ⟨Over.homMk sq.lift sq.fac_right, Over.OverMorphism.ext sq.fac_left, ?_⟩
  change categoricalEquivalences sq.lift
  apply categoricalEquivalences.of_precomp _ _ hr
  rw [sq.fac_left]
  exact categoricalEquivalences.id_mem _

public def evaluatedSphereToRepresentable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (i : ℕ) (υ : SphereTruncation (overcategoryVertex e) i) :
    nativeTargetCones e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation) :=
  let r : Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom) ⟶ nativeTargetCones e i :=
    Over.homMk (sphereConeRestriction υ) rfl
  (overSection r (sphereConeRestriction_trivialKanFibrations υ)).val ≫
    Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ)

/-- There is a target comparison that agrees strictly with reading the
supplied sphere cone at its actual last vertex along the joined-equator
inclusion. Its choice of retraction includes the inverse equation. -/
theorem exists_nativeTargetComparison_preservingEvaluation
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ t : targetOver e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation),
      nativeTargetIncl e i ≫ t = evaluatedSphereToRepresentable e i υ ∧
      categoricalEquivalences t.left := by
  obtain ⟨k, hk, hEq⟩ := exists_nativeTargetRetract e i
  refine ⟨k ≫ evaluatedSphereToRepresentable e i υ, ?_, ?_⟩
  · rw [← Category.assoc, hk, Category.id_comp]
  · apply categoricalEquivalences.comp_mem _ _ hEq
    unfold evaluatedSphereToRepresentable
    exact categoricalEquivalences.comp_mem _ _
      (overSection_categorical _ (sphereConeRestriction_trivialKanFibrations υ))
      (categorical_of_trivial (sphereConeToRepresentable_trivialKanFibrations υ))

set_option maxHeartbeats 800000 in
/-- The two extensions of a joined family are coherently homotopic,
fixing both the joined family and the whole base. -/
private theorem exists_relativeCoherentHomotopyOver {S : SSet.{u}} {A B R : Over S}
    (j : A ⟶ B) [Mono j.left] (hj : categoricalEquivalences j.left)
    (hp : categoricalFibrations R.hom) (f g : B ⟶ R) (hfg : j ≫ f = j ≫ g) :
    ∃ H : B.left ⊗ SSet.coherentIso.{u} ⟶ R.left,
      endInclusion B.left SSet.coherentIso.x₀ ≫ H = f.left ∧
      endInclusion B.left SSet.coherentIso.x₁ ≫ H = g.left ∧
      (j.left ▷ SSet.coherentIso.{u}) ≫ H = fst _ _ ≫ (j ≫ f).left ∧
      H ≫ R.hom = fst _ _ ≫ B.hom := by
  let k := coherentEndpoints.{u}
  let : Mono k := coherentEndpoints_mono
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j.left k
  let b : B.left ⊗ twoPoints.{u} ⟶ R.left :=
    { app d := ↾fun uv ↦ if uv.2.down then g.left.app d uv.1 else f.left.app d uv.1
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, ⟨v⟩⟩
        cases v
        · exact ConcreteCategory.congr_hom (f.left.naturality φ) a
        · exact ConcreteCategory.congr_hom (g.left.naturality φ) a }
  let a : A.left ⊗ SSet.coherentIso.{u} ⟶ R.left := fst _ _ ≫ (j ≫ f).left
  have hab : (j.left ▷ twoPoints.{u}) ≫ b = (A.left ◁ k) ≫ a := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨v⟩⟩
    cases v
    · rfl
    · exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg Over.Hom.left hfg) d) x).symm
  let c := P.isPushout.desc b a hab
  have hc₁ : P.inl ≫ c = b := P.isPushout.inl_desc _ _ _
  have hc₂ : P.inr ≫ c = a := P.isPushout.inr_desc _ _ _
  have hPi₁ : P.inl ≫ P.ι = B.left ◁ k := P.inl_ι
  have hPi₂ : P.inr ≫ P.ι = j.left ▷ SSet.coherentIso.{u} := P.inr_ι
  let sq : CommSq c P.ι R.hom (fst _ _ ≫ B.hom) := ⟨by
    apply P.isPushout.hom_ext
    · rw [reassoc_of% hc₁, reassoc_of% hPi₁, whiskerLeft_fst_assoc]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨x, ⟨v⟩⟩
      cases v
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Over.w f) d) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Over.w g) d) x
    · rw [reassoc_of% hc₂, reassoc_of% hPi₂, whiskerRight_fst_assoc]
      change (fst _ _ ≫ (j ≫ f).left) ≫ R.hom = fst _ _ ≫ j.left ≫ B.hom
      rw [Category.assoc, CategoryTheory.Over.w (j ≫ f), CategoryTheory.Over.w j]⟩
  let : sq.HasLift := (hp _ (categoricalAnodyneExtensions_pushoutObjObjι P
    (Or.inl hj))).sq_hasLift sq
  have h₁ : (B.left ◁ k) ≫ sq.lift = b := by rw [← hPi₁, Category.assoc, sq.fac_left, hc₁]
  have h₂ : (j.left ▷ SSet.coherentIso.{u}) ≫ sq.lift = a := by
    rw [← hPi₂, Category.assoc, sq.fac_left, hc₂]
  have hb (v : Bool) : endInclusion B.left (if v then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) ≫
      sq.lift = (if v then g.left else f.left) := by
    let l : B.left ⟶ B.left ⊗ twoPoints.{u} := lift (𝟙 B.left) { app _ := ↾fun _ ↦ ULift.up v }
    have hl : l ≫ (B.left ◁ k) = endInclusion B.left
        (if v then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [l]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        cases v <;> rfl
    rw [← hl, Category.assoc, h₁]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    cases v <;> rfl
  exact ⟨sq.lift, hb false, hb true, h₂, sq.fac_right⟩

/-- Isolate the categorical self-equivalence of the joined cone classifier
induced by the fixed native target comparison. The homotopy of
comparisons preserves the entire original base and joined equator. -/
theorem exists_nativeTarget_fixedChoiceTransport
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ (k : targetOver e i ⟶ nativeTargetCones e i)
      (a : nativeTargetCones e i ⟶ nativeTargetCones e i)
      (H : (targetOver e i).left ⊗ SSet.coherentIso.{u} ⟶ _),
      nativeTargetIncl e i ≫ k = 𝟙 _ ∧ categoricalEquivalences a.left ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ H =
        (k ≫ a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ H = (targetRepresentableComparisonData e i υ).val.left ∧
      (nativeTargetIncl e i).left ▷ SSet.coherentIso.{u} ≫ H =
        fst _ _ ≫ (a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      H ≫ (pointRepresentable (overcategoryVertex υ.evaluation)).hom =
        fst _ _ ≫ (targetOver e i).hom := by
  obtain ⟨k, hk, _⟩ := exists_nativeTargetRetract e i
  let j := nativeTargetIncl e i
  have hj : categoricalEquivalences j.left := nativeTargetComparison_categoricalEquivalences e i
  let : Mono j.left := mono_nativeTargetComparison e i
  let R := pointRepresentable (overcategoryVertex υ.evaluation)
  let g := (targetRepresentableComparisonData e i υ).val
  let l := evaluatedSphereToRepresentable e i υ
  let : (targetOver e i).left.Quasicategory := targetOver_quasicategory e i
  have hRF : IsRightFibration (nativeTargetCones e i).hom := by
    let : Mono (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) :=
      SSet.stdSimplex.isTerminalObj₀.mono_from _
    exact isRightFibration_simplicialOvercategoryRestrict _ _
  let k₀ := overInverse j hj hRF
  have hk₀ : categoricalEquivalences k₀.left :=
    (exists_inverse_over_rightFibration j hj hRF).choose_spec
  let a := j ≫ k₀
  have hg : g = k₀ ≫ l := rfl
  have ha : j ≫ (k ≫ a ≫ l) = a ≫ l := by rw [← Category.assoc, hk, Category.id_comp]
  have hfg : j ≫ (k ≫ a ≫ l) = j ≫ g := by rw [ha, hg, Category.assoc]
  have hp : categoricalFibrations R.hom :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection _))
  obtain ⟨H, h₀, h₁, hrel, hbase⟩ := exists_relativeCoherentHomotopyOver j hj hp _ _ hfg
  exact ⟨k, a, H, hk, categoricalEquivalences.comp_mem _ _ hj hk₀,
    h₀, h₁, hrel.trans (congrArg (fun m ↦ fst _ _ ≫ m.left) ha), hbase⟩

/-- The fixed native map has a coherent homotopy over the original
iterated slice to restriction followed by the strict retraction, the
recorded change of choice and the supplied last-vertex evaluation. -/
theorem exists_nativeBoundary_fixedChoiceTransport
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (τ : SphereTruncation y (i + 1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ (k : targetOver e i ⟶ nativeTargetCones e i)
      (a : nativeTargetCones e i ⟶ nativeTargetCones e i)
      (H : (pointRepresentable (overcategoryVertex P.evaluation)).left ⊗ SSet.coherentIso.{u} ⟶ _),
      nativeTargetIncl e i ≫ k = 𝟙 _ ∧ categoricalEquivalences a.left ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ H =
        ((sourceRepresentableComparisonData e i τ P).val ≫ nativeHemisphereRestriction e i ≫
          k ≫ a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ H = (nativeBoundaryRepresentableMap e i τ P υ).left ∧
      H ≫ (pointRepresentable (overcategoryVertex υ.evaluation)).hom =
        fst _ _ ≫ (pointRepresentable (overcategoryVertex P.evaluation)).hom := by
  let m := (sourceRepresentableComparisonData e i τ P).val ≫ nativeHemisphereRestriction e i
  obtain ⟨k, a, K, hk, ha, h₀, h₁, _, hbase⟩ := exists_nativeTarget_fixedChoiceTransport e i υ
  refine ⟨k, a, (m.left ▷ SSet.coherentIso.{u}) ≫ K, hk, ha, ?_, ?_, ?_⟩
  · rw [← Category.assoc, endInclusion_natural, Category.assoc, h₀]
    simp only [m, Over.comp_left, Category.assoc]
  · rw [← Category.assoc, endInclusion_natural, Category.assoc, h₁]
    simp only [m, nativeBoundaryRepresentableMap, Category.assoc, Over.comp_left]
    rfl
  · rw [Category.assoc, hbase, whiskerRight_fst_assoc, CategoryTheory.Over.w m]

end

end HigherToposTheory.RelativeHomotopyBoundary
