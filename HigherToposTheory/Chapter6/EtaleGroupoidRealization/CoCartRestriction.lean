module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.OneFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalFamily
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionMap
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionSlice
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter6.ToposFibrations

/-!
# CoCartesian transport on the sections of the zero face

HTT Theorem 6.3.5.13 (b″), pp. 625–626. Evaluate the vertical family of
the relative slice before forgetting to the ambient functor category.
The terminal shift convention follows Keima Akasaka (@Yonoha),
Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open ShiftSlice PointwiseKanExtension

set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev sectionInclusion {A : SSet.{u}} (a : A ⟶ Base) :=
  (cartesianSections a).ι ≫
    pullback.fst ((ihom Base).map a) (functionSpaceDiagramPoint (𝟙 Base))

/-- Evaluate K at a varying section, keeping the time parameter unchanged. -/
private theorem cocartesianShiftRestriction {A Z : SSet.{u}} (a : A ⟶ Base)
    (q : Z ⟶ Base) (hq : IsCocartesianFibration q) (K : A ⊗ Δ[1] ⟶ Z)
    (hK : K ≫ q = a ▷ Δ[1] ≫ baseCylinder)
    (hv : ∀ x : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ K)) :
    let C := (cartesianSections a : SSet.{u})
    ∃ H : C ⊗ Δ[1] ⟶ (ihom Base).obj Z,
      H ≫ (ihom Base).map q = snd C Δ[1] ≫ curry baseCylinder ∧
      SSet.ι₀ ≫ H = sectionInclusion a ≫ (ihom Base).map (SSet.ι₀ ≫ K) ∧
      SSet.ι₁ ≫ H = sectionInclusion a ≫ (ihom Base).map (SSet.ι₁ ≫ K) ∧
      ∀ s : C _⦋0⦌, IsCocartesianEdge ((ihom Base).map q)
        (lift (SSet.const s) (𝟙 Δ[1]) ≫ H) := by
  intro C
  let F := uncurry (sectionInclusion a)
  let w : Base ⊗ (C ⊗ Δ[1]) ⟶ A ⊗ Δ[1] :=
    lift (Base ◁ fst C Δ[1] ≫ F) (snd _ _ ≫ snd C Δ[1])
  refine ⟨curry (w ≫ K), ?_, ?_, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      Category.assoc, hK, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · have hF : F ≫ a = fst Base C ≫ 𝟙 Base :=
        (sectionSpaceHomEquiv a (𝟙 Base) C (cartesianSections a).ι).property
      rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst,
        Category.assoc, hF, Category.comp_id, whiskerLeft_fst, whiskerLeft_fst]
    · rfl
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, ← Category.assoc]
    rfl
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, ← Category.assoc]
    rfl
  · intro s
    apply AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hq
    intro j
    rw [comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    have he : lift (SSet.const j) (𝟙 Δ[1]) ≫
        Base ◁ lift (SSet.const s) (𝟙 Δ[1]) ≫ w =
        lift (SSet.const (F.app (op ⦋0⦌) (j, s))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, ← SSet.const_comp]
        rfl
      · rfl
    rw [Category.assoc _ _ w, he]
    exact hv _

/-- The same lift L that defines the face map F gives the coCartesian
cylinder H on sections. Keep the defining equations of F so that the
equivalence criterion can be applied to this particular transport. -/
private theorem verticalFamilyRestriction {Z : SSet.{u}} (q : Z ⟶ Base)
    (hq : IsCocartesianFibration q) (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (hp : IsCocartesianFibration (sliceMap q β h)) :
    let s := lifted q β h
    let p := sliceMap q β h
    let A := zeroFace q baseCylinder s
    let a := zeroProjection q baseCylinder s
    let C := (cartesianSections a : SSet.{u})
    ∃ (L : A ⊗ Δ[1] ⟶ total q baseCylinder s) (F : A ⟶ oneFace q baseCylinder s)
      (H : C ⊗ Δ[1] ⟶ (ihom Base).obj Z),
      let K := L ≫ ShiftSlice.forget q baseCylinder s ≫ pullback.fst q baseCylinder
      SSet.ι₀ ≫ L = pullback.fst p SSet.ι₀ ∧
      L ≫ p = a ▷ Δ[1] ∧
      (∀ x : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ L)) ∧
      F ≫ pullback.fst p SSet.ι₁ = SSet.ι₁ ≫ L ∧
      F ≫ oneProjection q baseCylinder s = a ∧
      SSet.ι₀ ≫ K = zeroForget q baseCylinder s shift zeroBase ≫ pullback.fst q shift ∧
      SSet.ι₁ ≫ K = F ≫ oneForget q baseCylinder s ∧
      H ≫ (ihom Base).map q = snd C Δ[1] ≫ curry baseCylinder ∧
      SSet.ι₀ ≫ H = sectionInclusion a ≫ (ihom Base).map (SSet.ι₀ ≫ K) ∧
      SSet.ι₁ ≫ H = sectionInclusion a ≫ (ihom Base).map (SSet.ι₁ ≫ K) ∧
      ∀ t : C _⦋0⦌, IsCocartesianEdge ((ihom Base).map q)
        (lift (SSet.const t) (𝟙 Δ[1]) ≫ H) := by
  intro s p A a C
  obtain ⟨L, F, h₀, hL, hv, h₁, hF, hK, k₀, k₁, hk⟩ := verticalFamily q hq β h hp
  obtain ⟨H, hH⟩ := cocartesianShiftRestriction a q hq _ hK hk
  exact ⟨L, F, H, h₀, hL, hv, h₁, hF, k₀, k₁, hH⟩

open BicartesianDualClassification

/-- Express both ends in section coordinates. At time zero the comparison
lands in the sections of the shifted pullback. At time one the comparison
lands in the sections of the one face, where forgetting agrees strictly
with projection from the slice over U. Only this change of coordinates
requires the equivalence of the particular face map F. -/
private theorem cocartesianRestrictionComparison {Z : SSet.{u}} (q : Z ⟶ Base)
    (hq : IsBicartesianFibration q) (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U)
    (hp : IsCocartesianFibration (sliceMap q β h))
    (hf : categoricalEquivalences (zeroForget q baseCylinder (lifted q β h) shift zeroBase)) :
    let s := lifted q β h
    let p := sliceMap q β h
    let A := zeroFace q baseCylinder s
    let a := zeroProjection q baseCylinder s
    let b := oneProjection q baseCylinder s
    let r := pullback.snd q shift
    let C := (cartesianSections a : SSet.{u})
    let forget₁ := cartesianSectionsOneForget q hq.1 β h U hU
    let cmp := cartesianSectionOneFaceComparison q hq.1 β h U hU
    ∃ (L : A ⊗ Δ[1] ⟶ total q baseCylinder s) (F : A ⟶ oneFace q baseCylinder s)
      (H : C ⊗ Δ[1] ⟶ (ihom Base).obj Z),
      SSet.ι₀ ≫ L = pullback.fst p SSet.ι₀ ∧
      L ≫ p = a ▷ Δ[1] ∧
      (∀ x : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ L)) ∧
      F ≫ pullback.fst p SSet.ι₁ = SSet.ι₁ ≫ L ∧
      F ≫ b = a ∧
      H ≫ (ihom Base).map q = snd C Δ[1] ≫ curry baseCylinder ∧
      (∀ t : C _⦋0⦌, IsCocartesianEdge ((ihom Base).map q)
        (lift (SSet.const t) (𝟙 Δ[1]) ≫ H)) ∧
      (categoricalEquivalences F →
        ∃ (E₀ : C ⟶ (cartesianSections r : SSet.{u}))
          (E₁ : C ⟶ (cartesianSections b : SSet.{u})),
          categoricalEquivalences E₀ ∧ categoricalEquivalences E₁ ∧
          SSet.ι₀ ≫ H = E₀ ≫ sectionInclusion r ≫ (ihom Base).map (pullback.fst q shift) ∧
          SSet.ι₁ ≫ H = E₁ ≫ forget₁ ≫ sectionInclusion q ∧
          categoricalEquivalences cmp ∧
          cmp ≫ forget₁ = simplicialOvercategoryProjection (SSet.const U)) := by
  intro s p A a b r C forget₁ cmp
  obtain ⟨L, F, H, h₀, hL, hv, h₁, w, k₀, k₁, hH, e₀, e₁, he⟩ :=
    verticalFamilyRestriction q hq.2 β h hp
  refine ⟨L, F, H, h₀, hL, hv, h₁, w, hH, he, ?_⟩
  intro hF
  obtain ⟨ha, E₀, hE₀, hw₀, _⟩ := zeroFaceSectionMap q hq.1 β h hp hf
  have hb := (oneProjection_isBicartesian q hq β h U hU).1
  obtain ⟨E₁, hE₁, hw₁⟩ := sectionPostcomp ha hb F w hF
  refine ⟨E₀, E₁, hE₀, hE₁, ?_, ?_,
    cartesianSectionOneFaceComparison_categoricalEquivalence q hq.1 β h U hU,
    cartesianSectionOneFaceComparison_forget q hq.1 β h U hU⟩
  · rw [e₀, k₀, Functor.map_comp, ← Category.assoc E₀, hw₀]
    simp only [sectionInclusion, Category.assoc]
  · have hw : forget₁ ≫ sectionInclusion q =
        sectionInclusion b ≫ (ihom Base).map (oneForget q baseCylinder s) := by
      unfold forget₁ sectionInclusion
      rw [cartesianSectionsOneForget_ι_assoc, sectionSpacePostcompose, pullback.lift_fst,
        Category.assoc]
    change E₁ ≫ sectionInclusion b = sectionInclusion a ≫ (ihom Base).map F at hw₁
    rw [e₁, k₁, Functor.map_comp, hw, ← Category.assoc E₁, hw₁]
    simp only [sectionInclusion, Category.assoc, a, s]

/-- At [0] the projected edge moves from [1] to [0], for every section
of the zero face. -/
private theorem movingRestriction {Z : SSet.{u}} (q : Z ⟶ Base)
    (hq : IsCocartesianFibration q) (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (hp : IsCocartesianFibration (sliceMap q β h))
    (t : (cartesianSections (zeroProjection q baseCylinder (lifted q β h)) : SSet.{u}) _⦋0⦌) :
    ∃ e : Δ[1] ⟶ (ihom Base).obj Z, IsCocartesianEdge ((ihom Base).map q) e ∧
      e ≫ (ihom Base).map q = curry baseCylinder ∧
      SSet.ι₀ ≫ uncurry (e ≫ (ihom Base).map q) ≠
        SSet.ι₁ ≫ uncurry (e ≫ (ihom Base).map q) := by
  obtain ⟨_, _, H, _, _, _, _, _, _, _, hH, _, _, he⟩ :=
    verticalFamilyRestriction q hq β h hp
  refine ⟨_, he t, ?_⟩
  rw [Category.assoc, hH, ← Category.assoc, lift_snd, Category.id_comp, uncurry_curry,
    zeroBase, baseCylinder, ← Category.assoc SSet.ι₁, ι₁_braiding_eq_leftCylinderEndpoint,
    target]
  refine ⟨rfl, ?_⟩
  intro w
  rw [shift, SimplicialObjectIn.terminalShift_forget] at w
  have hw := congrArg (fun f ↦ TerminalShift.indexIso.hom ≫ f ≫ TerminalShift.indexIso.inv) w
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at hw
  erw [Category.id_comp, Iso.hom_inv_id, Category.comp_id] at hw
  let j : TerminalShift.Index.{u} := op (AsSmall.up.obj ⦋0⦌)
  have bad : 1 = (0 : ℕ) := congrArg (fun f : nerve TerminalShift.Index.{u} ⟶
      nerve TerminalShift.Index.{u} ↦
    (AsSmall.down.obj (nerveEquiv (f.app (op ⦋0⦌) (nerveVertex j))).unop).len) hw
  exact Nat.one_ne_zero bad

end HigherToposTheory.ShiftSection
