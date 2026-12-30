module

import HigherToposTheory.Chapter6.PresentableGroupoidResolutions
import Examples.GroupoidObjectsLocality
import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import HigherToposTheory.Chapter4.OrdinaryNerveCocones

/-!
# Examples and Sharpness Controls for Presentable Groupoid Resolutions (HTT Remark 6.1.4.4)

1. **Non-groupoid simplicial resolution in `spaces.{0}`**:
   Taking the genuinely non-constant, non-groupoid simplicial space `U_bad` (nerve of the
   2-element non-group monoid `(Bool, &&)`), presentability of `spaces.{0}` realizes `U_bad`
   to a simplicial resolution `U₊` satisfying `IsResolution U₊` and `¬ IsGroupoidResolution U₊`.
   Applying `exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable` produces its
   generated groupoid resolution `f : U₊ ⟶ V₊` with `IsGroupoidResolution V₊`, mapping-space
   invertibility into all augmented groupoid objects (HTT Lemma 6.1.4.5), equivalences
   `U_{-1} ≅ V_{-1}` and `U_0 ≅ V_0` (HTT Lemma 6.1.4.6), uniqueness up to homotopy, and an
   explicit localization edge inside `simplicialResolutions spaces.{0}` into the strongly
   reflective subcategory `groupoidResolutions spaces.{0}`.
2. **Strictly beyond `_of_effective` — the presentable `1`-category `nerve (Type 0)`**:
   In `SetCat = AsSmall.{1} (Type 0)` (`nerve SetCat ≅ nerve (Type 0)`), presentability gives
   unconditional `GeneratesGroupoidResolutions`, `HasSimplicialRealizations`,
   `HasZeroTruncationLimits`, and strong reflectivity of both `groupoidObjects` and
   `groupoidResolutions` — even though NOT every groupoid object in `nerve SetCat` is effective
   (witnessed by the delooping `B(ℤ/2ℤ)`, which satisfies `IsGroupoidObject` yet fails
   `IsEffectiveGroupoid` by HTT Proposition 6.4.3.4, so
   `exists_exhibitsGroupoidResolution_of_effective` does not apply).
3. **Sharpness counterexamples — presentability cannot be dropped**:
   - In the non-cocomplete category `TwoOrMoreSet` of small sets with at least two elements,
     `nerve TwoOrMoreSet : SSet.{1}` is a quasicategory for which `HasSimplicialRealizations`
     fails on the 1-simplex diagram `Δ[1]` (hence `AdmitsSmallColimits` and
     `IsPresentableQuasicategory` also fail).
   - In the finite discrete 2-point quasicategory `nerve (Discrete (ULift.{1} Bool)) : SSet.{1}`,
     `SSet.Finite` holds, yet binary coproducts and binary products fail to exist, refuting
     `AdmitsSmallColimits`, `AdmitsSmallLimits`, and `IsPresentableQuasicategory`.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.GroupoidResolutionReflectivity
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization
  (AdmitsSmallLimits IsStronglyReflectiveSubcategory)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.PresentableGroupoidResolutions

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Positive witness: non-groupoid resolution in `spaces.{0}` and its generated groupoid resolution -/

/-- A genuinely non-constant, non-groupoid simplicial resolution `Uaug` in `spaces.{0}` admits a
generated groupoid resolution `f : Uaug ⟶ Vaug` with `IsGroupoidResolution Vaug`, satisfying HTT
Lemmas 6.1.4.5 and 6.1.4.6 (`U_{-1} ≅ V_{-1}` and `U_0 ≅ V_0`), uniqueness up to homotopy, and
localization inside `simplicialResolutions spaces.{0}`. -/
theorem exists_nonGroupoidResolution_generated_in_spaces :
    ∃ (Uaug : AugmentedSimplicialObjectIn spaces.{0})
      (f : (Δ[1] : SSet.{1}) ⟶ augmentedSimplicialObjectCategory spaces.{0})
      (fRes : (Δ[1] : SSet.{1}) ⟶ (simplicialResolutions spaces.{0} : SSet.{1})),
      IsResolution Uaug ∧
      ¬ IsGroupoidResolution Uaug ∧
      (¬ Nonempty (HomotopyCategory.mk (yonedaEquiv (Uaug.forget.degree 0)) ≅
        HomotopyCategory.mk (yonedaEquiv (Uaug.forget.degree 1)))) ∧
      endpointDiagram f 1 = Uaug ∧
      ExhibitsGroupoidResolution f ∧
      IsGroupoidResolution (endpointDiagram f 0) ∧
      (∀ W : AugmentedSimplicialObjectIn spaces.{0}, IsGroupoidObject W.forget →
        IsIso (precomposition f (functionSpaceVertexEquiv _ spaces.{0} W))) ∧
      IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (componentAt f augmentedEmptyVertex)))) ∧
      IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv
        (componentAt f (augmentedSimplexVertex 0))))) ∧
      (∀ f' : (Δ[1] : SSet.{1}) ⟶ augmentedSimplicialObjectCategory spaces.{0},
        endpointDiagram f' 1 = Uaug → ExhibitsGroupoidResolution f' →
          AreHomotopic (endpointDiagram f 0) (endpointDiagram f' 0)) ∧
      ¬ groupoidResolutionProperty spaces.{0}
        (HomotopyCategory.mk (fRes.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ∧
      IsLocalizationMorphism (groupoidResolutionProperty spaces.{0}) fRes := by
  have hPres : IsPresentableQuasicategory.{0, 1} spaces.{0} := isPresentableQuasicategory_spaces
  obtain ⟨-, U_bad, -, -, hBadNc, hBad⟩ :=
    GroupoidObjectsLocalityExamples.exists_nonconstant_groupoid_and_nonGroupoid_spaces
  obtain ⟨Uaug, hForget, hRes⟩ := hasSimplicialRealizations_of_isPresentable hPres U_bad
  have hNotGpdRes : ¬ IsGroupoidResolution Uaug := fun h ↦ hBad (hForget ▸ h.2)
  have hNc : ¬ Nonempty (HomotopyCategory.mk (yonedaEquiv (Uaug.forget.degree 0)) ≅
      HomotopyCategory.mk (yonedaEquiv (Uaug.forget.degree 1))) := by
    rwa [hForget]
  obtain ⟨f, hf₁, hf, hLemma5, hAugIso, hZeroIso, hUnique⟩ :=
    exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable hPres hRes
  let uAug : (simplicialResolutions spaces.{0} : SSet.{1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ spaces.{0} Uaug, (mem_fullSubcategory_obj_zero _ _).2 (by
      change IsSimplicialResolution ((functionSpaceVertexEquiv _ spaces.{0}).symm
        (functionSpaceVertexEquiv _ spaces.{0} Uaug))
      rw [Equiv.symm_apply_apply]
      exact hRes)⟩
  obtain ⟨fRes, hfRes₀, hfResLoc⟩ := hasGroupoidResolutionLocalizations_of_isPresentable hPres uAug
  have hNotProp : ¬ groupoidResolutionProperty spaces.{0}
      (HomotopyCategory.mk (fRes.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
    rw [hfRes₀]
    change ¬ IsGroupoidResolution ((functionSpaceVertexEquiv _ spaces.{0}).symm
      (functionSpaceVertexEquiv _ spaces.{0} Uaug))
    rw [Equiv.symm_apply_apply]
    exact hNotGpdRes
  exact ⟨Uaug, f, fRes, hRes, hNotGpdRes, hNc, hf₁, hf, hf.target, hLemma5, hAugIso, hZeroIso,
    hUnique, hNotProp, hfResLoc⟩

/-! ### 2. Strictly beyond `_of_effective`: the presentable `1`-category of sets -/

/-- Small-category presentation `AsSmall.{1} (Type 0)` of the category of small sets. -/
abbrev SetCat : Type 1 := AsSmall.{1} (Type 0)

/-- Isomorphism `nerve SetCat ≅ nerve (Type 0)` in `SSet.{1}`. -/
def nerveSetIso : nerve SetCat ≅ (nerve (Type 0) : SSet.{1}) where
  hom := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }
  inv := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `nerve SetCat` is a presentable quasicategory (`IsPresentableQuasicategory.{0, 1}`). -/
theorem isPresentableQuasicategory_nerveSetCat :
    IsPresentableQuasicategory.{0, 1} (nerve SetCat) :=
  IsPresentableQuasicategory.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso nerveSetIso.inv)
    isPresentableQuasicategory_nerve_type.{0}

private abbrev z2SetCarrier (n : ℕ) : Type 0 :=
  { c : Fin (n + 1) → Bool // c 0 = false }

private def z2SetMap {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (c : z2SetCarrier k) : z2SetCarrier m :=
  ⟨fun i ↦ xor (c.1 (θ.toOrderHom 0)) (c.1 (θ.toOrderHom i)), Bool.xor_self _⟩

/-- The delooping `B(ℤ/2ℤ)` as an ordinary simplicial object in `SetCat`. -/
def deloopingZ2SetObj : SimplicialObject SetCat where
  obj m := AsSmall.up.obj (z2SetCarrier m.unop.len)
  map {m k} θ := AsSmall.up.map (TypeCat.ofHom fun c ↦
    ⟨fun i ↦ xor (c.1 (θ.unop.toOrderHom 0)) (c.1 (θ.unop.toOrderHom i)), Bool.xor_self _⟩)
  map_id m := by
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    funext i
    change xor (c.1 0) (c.1 i) = c.1 i
    rw [c.2, Bool.false_xor]
  map_comp {a b d} θ₁ θ₂ := by
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    funext i
    change xor (c.1 (θ₁.unop.toOrderHom (θ₂.unop.toOrderHom 0)))
        (c.1 (θ₁.unop.toOrderHom (θ₂.unop.toOrderHom i))) =
      xor (xor (c.1 (θ₁.unop.toOrderHom 0)) (c.1 (θ₁.unop.toOrderHom (θ₂.unop.toOrderHom 0))))
        (xor (c.1 (θ₁.unop.toOrderHom 0)) (c.1 (θ₁.unop.toOrderHom (θ₂.unop.toOrderHom i))))
    cases c.1 (θ₁.unop.toOrderHom 0) <;>
      cases c.1 (θ₁.unop.toOrderHom (θ₂.unop.toOrderHom 0)) <;>
      cases c.1 (θ₁.unop.toOrderHom (θ₂.unop.toOrderHom i)) <;> rfl

/-- `B(ℤ/2ℤ)` viewed as a simplicial object in `nerve SetCat`. -/
def deloopingZ2Set : SimplicialObjectIn (nerve SetCat) :=
  ordinarySimplicialObjectToNerve deloopingZ2SetObj

/-- `B(ℤ/2ℤ)` is a groupoid object in `nerve SetCat`. -/
theorem deloopingZ2Set_isGroupoidObject : IsGroupoidObject deloopingZ2Set := by
  intro n S T s hUnion hInter
  dsimp only [deloopingZ2Set]
  rw [isLimitDiagram_faceSquareDiagram_nerve_iff]
  have hs : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
  have ht : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
  have hS : S.Nonempty := ⟨s, hs⟩
  have hT : T.Nonempty := ⟨s, ht⟩
  have hs0 : ({s} : Finset (Fin (n + 1))).Nonempty := Finset.singleton_nonempty s
  have hU : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨s, Finset.mem_univ s⟩
  let fS := faceSubHom.{1} (Finset.subset_univ S) hS hU
  let fT := faceSubHom.{1} (Finset.subset_univ T) hT hU
  let gS := faceSubHom.{1} (Finset.singleton_subset_iff.2 hs) hs0 hS
  let gT := faceSubHom.{1} (Finset.singleton_subset_iff.2 ht) hs0 hT
  have hComm : deloopingZ2SetObj.map fS.op ≫ deloopingZ2SetObj.map gS.op =
      deloopingZ2SetObj.map fT.op ≫ deloopingZ2SetObj.map gT.op := by
    rw [← deloopingZ2SetObj.map_comp, ← deloopingZ2SetObj.map_comp, ← op_comp, ← op_comp,
      faceSubHom_comp, faceSubHom_comp]
  have hUcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
  have heqVal {a b : ℕ} (h : a = b) (k : Fin (a + 1)) :
      ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom k).val = k.val := by
    subst h; rfl
  have hfS_eval (j : Fin ((S.card - 1) + 1)) :
      (fS.toOrderHom j).val = ((faceHom.{1} S hS).toOrderHom j).val := by
    have hcomp := congrArg (fun k : ⦋S.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
      (faceSubHom_comp_faceHom.{1} (Finset.subset_univ S) hS hU)
    rw [faceHom_univ] at hcomp
    exact (heqVal hUcard (fS.toOrderHom j)).symm.trans hcomp
  have hfT_eval (j : Fin ((T.card - 1) + 1)) :
      (fT.toOrderHom j).val = ((faceHom.{1} T hT).toOrderHom j).val := by
    have hcomp := congrArg (fun k : ⦋T.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
      (faceSubHom_comp_faceHom.{1} (Finset.subset_univ T) hT hU)
    rw [faceHom_univ] at hcomp
    exact (heqVal hUcard (fT.toOrderHom j)).symm.trans hcomp
  let jS : Fin ((S.card - 1) + 1) := Classical.choose ((range_faceHom.{1} S hS).symm.subset hs)
  have hjS : (faceHom.{1} S hS).toOrderHom jS = s :=
    Classical.choose_spec ((range_faceHom.{1} S hS).symm.subset hs)
  let jT : Fin ((T.card - 1) + 1) := Classical.choose ((range_faceHom.{1} T hT).symm.subset ht)
  have hjT : (faceHom.{1} T hT).toOrderHom jT = s :=
    Classical.choose_spec ((range_faceHom.{1} T hT).symm.subset ht)
  let glueRaw (cS : z2SetCarrier (S.card - 1)) (cT : z2SetCarrier (T.card - 1))
      (i : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)) : Bool :=
    let i' : Fin (n + 1) := ⟨i.val, by omega⟩
    if hiS : i' ∈ S then
      xor (cS.1 jS) (cS.1 (Classical.choose ((range_faceHom.{1} S hS).symm.subset hiS)))
    else
      have hiT : i' ∈ T :=
        (Finset.mem_union.1 (hUnion.symm ▸ Finset.mem_univ i')).resolve_left hiS
      xor (cT.1 jT) (cT.1 (Classical.choose ((range_faceHom.{1} T hT).symm.subset hiT)))
  let glue (cS : z2SetCarrier (S.card - 1)) (cT : z2SetCarrier (T.card - 1)) :
      z2SetCarrier ((Finset.univ : Finset (Fin (n + 1))).card - 1) :=
    ⟨fun i ↦ xor (glueRaw cS cT 0) (glueRaw cS cT i), Bool.xor_self _⟩
  have hglueS (cS : z2SetCarrier (S.card - 1)) (cT : z2SetCarrier (T.card - 1))
      (j : Fin ((S.card - 1) + 1)) :
      glueRaw cS cT (fS.toOrderHom j) = xor (cS.1 jS) (cS.1 j) := by
    have hlt : (fS.toOrderHom j).val < n + 1 := by
      rw [hfS_eval j]; exact ((faceHom.{1} S hS).toOrderHom j).isLt
    have hEqIdx : (⟨(fS.toOrderHom j).val, hlt⟩ : Fin (n + 1)) = (faceHom.{1} S hS).toOrderHom j :=
      Fin.ext (hfS_eval j)
    have hmem : (⟨(fS.toOrderHom j).val, hlt⟩ : Fin (n + 1)) ∈ S := by
      rw [hEqIdx]; exact (range_faceHom.{1} S hS).subset ⟨j, rfl⟩
    dsimp only [glueRaw]
    simp only [hmem, ↓reduceDIte]
    have hchoose : Classical.choose ((range_faceHom.{1} S hS).symm.subset hmem) = j :=
      (strictMono_faceHom.{1} S hS).injective
        ((Classical.choose_spec ((range_faceHom.{1} S hS).symm.subset hmem)).trans hEqIdx)
    rw [hchoose]
  have hglueT (cS : z2SetCarrier (S.card - 1)) (cT : z2SetCarrier (T.card - 1))
      (j : Fin ((T.card - 1) + 1)) :
      glueRaw cS cT (fT.toOrderHom j) = xor (cT.1 jT) (cT.1 j) := by
    have hlt : (fT.toOrderHom j).val < n + 1 := by
      rw [hfT_eval j]; exact ((faceHom.{1} T hT).toOrderHom j).isLt
    have hEqIdx : (⟨(fT.toOrderHom j).val, hlt⟩ : Fin (n + 1)) = (faceHom.{1} T hT).toOrderHom j :=
      Fin.ext (hfT_eval j)
    have hmemT : (⟨(fT.toOrderHom j).val, hlt⟩ : Fin (n + 1)) ∈ T := by
      rw [hEqIdx]; exact (range_faceHom.{1} T hT).subset ⟨j, rfl⟩
    dsimp only [glueRaw]
    split_ifs with hmemS
    · have hInterMem : (⟨(fT.toOrderHom j).val, hlt⟩ : Fin (n + 1)) ∈ S ∩ T :=
        Finset.mem_inter.2 ⟨hmemS, hmemT⟩
      rw [hInter, Finset.mem_singleton] at hInterMem
      have hjT_eq : j = jT :=
        (strictMono_faceHom.{1} T hT).injective (hEqIdx.symm.trans (hInterMem.trans hjT.symm))
      have hchooseS : Classical.choose ((range_faceHom.{1} S hS).symm.subset hmemS) = jS :=
        (strictMono_faceHom.{1} S hS).injective
          ((Classical.choose_spec ((range_faceHom.{1} S hS).symm.subset hmemS)).trans
            (hInterMem.trans hjS.symm))
      rw [hchooseS, hjT_eq, Bool.xor_self, Bool.xor_self]
    · have hchooseT : Classical.choose ((range_faceHom.{1} T hT).symm.subset hmemT) = j :=
        (strictMono_faceHom.{1} T hT).injective
          ((Classical.choose_spec ((range_faceHom.{1} T hT).symm.subset hmemT)).trans hEqIdx)
      rw [hchooseT]
  have xor_cancel (b x y : Bool) : xor (xor b x) (xor b y) = xor x y := by
    cases b <;> cases x <;> cases y <;> rfl
  refine { w := hComm, isLimit' := ⟨PullbackCone.IsLimit.mk hComm
    (fun cone ↦ AsSmall.up.map (TypeCat.ofHom fun x ↦
      glue (cone.fst.down x) (cone.snd.down x)))
    (fun cone ↦ by
      apply ULift.ext
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      funext j
      change xor (xor (glueRaw _ _ 0) (glueRaw _ _ (fS.toOrderHom 0)))
          (xor (glueRaw _ _ 0) (glueRaw _ _ (fS.toOrderHom j))) = (cone.fst.down x).1 j
      rw [xor_cancel, hglueS, hglueS, xor_cancel, (cone.fst.down x).2, Bool.false_xor])
    (fun cone ↦ by
      apply ULift.ext
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      funext j
      change xor (xor (glueRaw _ _ 0) (glueRaw _ _ (fT.toOrderHom 0)))
          (xor (glueRaw _ _ 0) (glueRaw _ _ (fT.toOrderHom j))) = (cone.snd.down x).1 j
      rw [xor_cancel, hglueT, hglueT, xor_cancel, (cone.snd.down x).2, Bool.false_xor])
    (fun cone m hm₁ hm₂ ↦ by
      apply ULift.ext
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      funext i
      let cU : z2SetCarrier ((Finset.univ : Finset (Fin (n + 1))).card - 1) := m.down x
      have hs_lt : s.val < ((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1 := by
        rw [hUcard]; exact s.isLt
      have hmS : z2SetMap fS cU = cone.fst.down x :=
        congrArg (fun k ↦ k.down x) hm₁
      have hmT : z2SetMap fT cU = cone.snd.down x :=
        congrArg (fun k ↦ k.down x) hm₂
      have hRaw (k : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)) :
          glueRaw (cone.fst.down x) (cone.snd.down x) k = xor (cU.1 ⟨s.val, hs_lt⟩) (cU.1 k) := by
        rw [← hmS, ← hmT]
        have hk_lt : k.val < n + 1 := Nat.lt_of_lt_of_eq k.isLt (congrArg (· + 1) hUcard)
        let k' : Fin (n + 1) := ⟨k.val, hk_lt⟩
        dsimp only [glueRaw]
        split_ifs with hkS
        · let a := Classical.choose ((range_faceHom.{1} S hS).symm.subset hkS)
          have ha : (faceHom.{1} S hS).toOrderHom a = k' :=
            Classical.choose_spec ((range_faceHom.{1} S hS).symm.subset hkS)
          change xor (xor (cU.1 (fS.toOrderHom 0)) (cU.1 (fS.toOrderHom jS)))
              (xor (cU.1 (fS.toOrderHom 0)) (cU.1 (fS.toOrderHom a))) = _
          rw [xor_cancel]
          have h1 : fS.toOrderHom jS = ⟨s.val, hs_lt⟩ :=
            Fin.ext ((hfS_eval jS).trans (congrArg Fin.val hjS))
          have h2 : fS.toOrderHom a = k :=
            Fin.ext ((hfS_eval a).trans (congrArg Fin.val ha))
          rw [h1, h2]
        · have hkT : k' ∈ T :=
            (Finset.mem_union.1 (hUnion.symm ▸ Finset.mem_univ k')).resolve_left hkS
          let a := Classical.choose ((range_faceHom.{1} T hT).symm.subset hkT)
          have ha : (faceHom.{1} T hT).toOrderHom a = k' :=
            Classical.choose_spec ((range_faceHom.{1} T hT).symm.subset hkT)
          change xor (xor (cU.1 (fT.toOrderHom 0)) (cU.1 (fT.toOrderHom jT)))
              (xor (cU.1 (fT.toOrderHom 0)) (cU.1 (fT.toOrderHom a))) = _
          rw [xor_cancel]
          have h1 : fT.toOrderHom jT = ⟨s.val, hs_lt⟩ :=
            Fin.ext ((hfT_eval jT).trans (congrArg Fin.val hjT))
          have h2 : fT.toOrderHom a = k :=
            Fin.ext ((hfT_eval a).trans (congrArg Fin.val ha))
          rw [h1, h2]
      change cU.1 i = xor (glueRaw (cone.fst.down x) (cone.snd.down x) 0)
        (glueRaw (cone.fst.down x) (cone.snd.down x) i)
      rw [hRaw 0, hRaw i, xor_cancel, cU.2, Bool.false_xor])⟩ }

/-- `B(ℤ/2ℤ)` is NOT an effective groupoid in `nerve SetCat`: in a `1`-category every effective
groupoid is `1`-efficient (HTT Proposition 6.4.3.4), whereas `(d₁, d₀) : ℤ/2ℤ ⇉ {*}` fails
`JointlyMono₂`. -/
theorem deloopingZ2Set_not_isEffectiveGroupoid : ¬ IsEffectiveGroupoid deloopingZ2Set := by
  intro hEff
  have hOneEff : IsNEfficientGroupoid 1 deloopingZ2Set :=
    (categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient
      (C := nerve SetCat) 1).1
      ⟨nerve SetCat, 𝟙 _, isNCategory_one_nerve SetCat,
        SimplicialMap.IsCategoricalEquivalence.of_isIso _⟩
      deloopingZ2Set hEff
  have hMono : JointlyMono₂ (deloopingZ2SetObj.δ (1 : Fin 2)) (deloopingZ2SetObj.δ (0 : Fin 2)) :=
    (isTruncatedObject_groupoidPairVertex_nerve_iff deloopingZ2SetObj).1 hOneEff.2
  let c₀ : z2SetCarrier 1 := ⟨fun _ ↦ false, rfl⟩
  let c₁ : z2SetCarrier 1 := ⟨fun i ↦ decide (i = 1), rfl⟩
  let f₀ : AsSmall.up.obj PUnit ⟶ deloopingZ2SetObj _⦋1⦌ :=
    AsSmall.up.map (TypeCat.ofHom fun _ ↦ c₀)
  let f₁ : AsSmall.up.obj PUnit ⟶ deloopingZ2SetObj _⦋1⦌ :=
    AsSmall.up.map (TypeCat.ofHom fun _ ↦ c₁)
  have hSub0 : ∀ a b : z2SetCarrier 0, a = b := by
    intro a b
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact a.2.trans b.2.symm
  have heq : f₀ = f₁ := hMono.right_cancellation f₀ f₁
    (by apply ULift.ext; apply ConcreteCategory.hom_ext; intro u; exact hSub0 _ _)
    (by apply ULift.ext; apply ConcreteCategory.hom_ext; intro u; exact hSub0 _ _)
  have hval : (f₀.down PUnit.unit).1 1 = (f₁.down PUnit.unit).1 1 :=
    congrArg (fun k ↦ (k.down PUnit.unit).1 1) heq
  exact Bool.false_ne_true hval

/-- `nerve SetCat` satisfies all unconditional conclusions of HTT Remark 6.1.4.4 (`GeneratesGroupoidResolutions`,
strong reflectivity of `groupoidObjects` and `groupoidResolutions`), while violating the global
effectiveness hypothesis required by `exists_exhibitsGroupoidResolution_of_effective`. -/
theorem nerveSetCat_unconditional_without_effectiveness :
    IsPresentableQuasicategory.{0, 1} (nerve SetCat) ∧
    GeneratesGroupoidResolutions (nerve SetCat) ∧
    IsStronglyReflectiveSubcategory.{0, 1} (groupoidObjectProperty (nerve SetCat)) ∧
    IsStronglyReflectiveSubcategory.{0, 1} (groupoidResolutionProperty (nerve SetCat)) ∧
    ¬ ∀ W : SimplicialObjectIn (nerve SetCat), IsGroupoidObject W → IsEffectiveGroupoid W :=
  ⟨isPresentableQuasicategory_nerveSetCat,
   generatesGroupoidResolutions_of_isPresentable isPresentableQuasicategory_nerveSetCat,
   isStronglyReflectiveSubcategory_groupoidObjectProperty isPresentableQuasicategory_nerveSetCat,
   isStronglyReflectiveSubcategory_groupoidResolutionProperty
     isPresentableQuasicategory_nerveSetCat,
   fun h ↦ deloopingZ2Set_not_isEffectiveGroupoid (h deloopingZ2Set deloopingZ2Set_isGroupoidObject)⟩

/-! ### 3. Sharpness counterexamples: dropping presentability -/

/-- Object property on `SetCat` selecting small sets with at least two distinct elements. -/
def hasTwoDistinctElements : ObjectProperty SetCat :=
  fun A ↦ ∃ x y : AsSmall.down.obj A, x ≠ y

/-- Full subcategory of `SetCat` spanned by sets with at least two distinct elements. -/
abbrev TwoOrMoreSet : Type 1 := hasTwoDistinctElements.FullSubcategory

/-- The standard 1-simplex `Δ[1]` (`n ↦ (⦋n⦌ ⟶ ⦋1⦌)`) as a simplicial object in `TwoOrMoreSet`. -/
def intervalInTwoOrMoreSet : SimplicialObject TwoOrMoreSet where
  obj m :=
    ⟨AsSmall.up.obj (m.unop ⟶ ⦋1⦌),
      SimplexCategory.const m.unop ⦋1⦌ 0, SimplexCategory.const m.unop ⦋1⦌ 1, fun h ↦
        Nat.zero_ne_one (congrArg (fun φ : m.unop ⟶ ⦋1⦌ ↦ (φ.toOrderHom 0).val) h)⟩
  map θ := ObjectProperty.homMk (AsSmall.up.map (TypeCat.ofHom fun α ↦ θ.unop ≫ α))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro α
    exact Category.id_comp α
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro α
    exact (Category.assoc _ _ α).symm

/-- **Sharpness 1 (`HasSimplicialRealizations` fails without cocompleteness / presentability).**
In the non-presentable quasicategory `nerve TwoOrMoreSet : SSet.{1}`, the simplicial object
`intervalInTwoOrMoreSet` admits no geometric realization, so `HasSimplicialRealizations`,
`AdmitsSmallColimits`, and `IsPresentableQuasicategory` all fail. -/
theorem not_hasSimplicialRealizations_nerve_twoOrMoreSet :
    ¬ HasSimplicialRealizations (nerve TwoOrMoreSet) ∧
    ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve TwoOrMoreSet) ∧
    ¬ IsPresentableQuasicategory.{0, 1} (nerve TwoOrMoreSet) := by
  have hNoReal : ¬ HasSimplicialRealizations (nerve TwoOrMoreSet) := by
    intro hReal
    let F : (AsSmall.{1} SimplexCategory)ᵒᵖ ⥤ TwoOrMoreSet :=
      (AsSmall.down (C := SimplexCategory)).op ⋙ intervalInTwoOrMoreSet
    let U : SimplicialObjectIn (nerve TwoOrMoreSet) :=
      ordinarySimplicialObjectToNerve intervalInTwoOrMoreSet
    obtain ⟨V, hVf, hVcol⟩ := hReal U
    let eOp : nerve (AsSmall.{1} SimplexCategory)ᵒᵖ ≅ (simplexCategoryNerve.{1}).op :=
      nerveOpIso (AsSmall.{1} SimplexCategory)
    let mCone : simplicialJoin (nerve (AsSmall.{1} SimplexCategory)ᵒᵖ) (Δ[0] : SSet.{1}) ⟶
        simplicialJoin (simplexCategoryNerve.{1}).op (Δ[0] : SSet.{1}) :=
      simplicialJoinBifunctor.map (eOp.hom ×ₘ 𝟙 (Δ[0] : SSet.{1}))
    let q : simplicialJoin (nerve (AsSmall.{1} SimplexCategory)ᵒᵖ) (Δ[0] : SSet.{1}) ⟶
        nerve TwoOrMoreSet :=
      mCone ≫ augmentedSimplicialObjectConeEquiv (nerve TwoOrMoreSet) V
    have hq_inl : simplicialJoinInl _ _ ≫ q = nerveMap F := by
      change (simplicialJoinInl _ _ ≫
        simplicialJoinBifunctor.map (eOp.hom ×ₘ 𝟙 (Δ[0] : SSet.{1}))) ≫
        augmentedSimplicialObjectConeEquiv (nerve TwoOrMoreSet) V = nerveMap F
      rw [simplicialJoinInl_naturality, Category.assoc,
        augmentedSimplicialObjectConeEquiv_inl, hVf]
      dsimp only [U, ordinarySimplicialObjectToNerve, eOp]
      rw [Iso.hom_inv_id_assoc]
    have hq_col : IsColimitDiagram q := by
      have hCof : IsCofinal eOp.hom := isCofinal_of_isIso eOp.hom
      exact (isColimitDiagram_restrict_iff hCof
        (augmentedSimplicialObjectConeEquiv (nerve TwoOrMoreSet) V)).1 hVcol
    let vSub : (simplicialUndercategory (nerveMap F)) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hq_inl⟩
    have hInitSub : LeanFormalizations.Quasicategories.IsInitial
        (simplicialUndercategory (nerveMap F)) vSub := by
      have hInf : IsInfinityColimit (nerveMap F) vSub :=
        (isInfinityColimit_iff_isColimitDiagram (nerveMap F) vSub).2
          (by simpa only [vSub, Equiv.apply_symm_apply] using hq_col)
      exact hInf
    let cocVtx : (nerve (Cocone F)) _⦋0⦌ := (nerveCoconeIso F).inv.app (op ⦋0⦌) vSub
    have hInitNerve : LeanFormalizations.Quasicategories.IsInitial (nerve (Cocone F)) cocVtx :=
      LeanFormalizations.Quasicategories.IsFinal.map_iso hInitSub
        (SSet.opFunctor.mapIso (nerveCoconeIso F).symm)
    let coc : Cocone F := cocVtx.obj 0
    have hcocEq : nerveEquiv.symm coc = cocVtx := ComposableArrows.ext₀ rfl
    obtain ⟨hInitCoc⟩ := (isInitial_nerve_iff_nonempty_isInitial coc).1 (hcocEq ▸ hInitNerve)
    let hColim : IsColimit coc := coc.isColimitEquivIsInitial.symm hInitCoc
    let i₀ : (AsSmall.{1} SimplexCategory)ᵒᵖ := op (AsSmall.up.obj ⦋0⦌)
    let i₁ : (AsSmall.{1} SimplexCategory)ᵒᵖ := op (AsSmall.up.obj ⦋1⦌)
    let v₀ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
    let v₁ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
    let z₀ : AsSmall.down.obj coc.pt.obj := (coc.ι.app i₀).hom.down v₀
    have hv₀_eq_v₁ : (coc.ι.app i₀).hom.down v₀ = (coc.ι.app i₀).hom.down v₁ := by
      have hw1 := congrArg (fun k ↦ k.hom.down (𝟙 ⦋1⦌))
        (coc.ι.naturality (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2))).op)
      have hw0 := congrArg (fun k ↦ k.hom.down (𝟙 ⦋1⦌))
        (coc.ι.naturality (AsSmall.up.map (SimplexCategory.δ (0 : Fin 2))).op)
      have hδ1 : SimplexCategory.δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌ = v₀ := by
        ext x; fin_cases x; rfl
      have hδ0 : SimplexCategory.δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌ = v₁ := by
        ext x; fin_cases x; rfl
      change (coc.ι.app i₀).hom.down (SimplexCategory.δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌) =
        (coc.ι.app i₁).hom.down (𝟙 ⦋1⦌) at hw1
      change (coc.ι.app i₀).hom.down (SimplexCategory.δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌) =
        (coc.ι.app i₁).hom.down (𝟙 ⦋1⦌) at hw0
      rw [hδ1] at hw1
      rw [hδ0] at hw0
      exact hw1.trans hw0.symm
    have hall₀ (β : ⦋0⦌ ⟶ ⦋1⦌) : (coc.ι.app i₀).hom.down β = z₀ := by
      rcases Fin.exists_fin_two.1 ⟨β.toOrderHom 0, rfl⟩ with hβ | hβ
      · have : β = v₀ := by ext x; fin_cases x; exact congrArg Fin.val hβ
        rw [this]
      · have : β = v₁ := by ext x; fin_cases x; exact congrArg Fin.val hβ
        rw [this, ← hv₀_eq_v₁]
    have hall (j : (AsSmall.{1} SimplexCategory)ᵒᵖ) (α : AsSmall.down.obj j.unop ⟶ ⦋1⦌) :
        (coc.ι.app j).hom.down α = z₀ := by
      let c0 : ⦋0⦌ ⟶ AsSmall.down.obj j.unop :=
        SimplexCategory.const ⦋0⦌ (AsSmall.down.obj j.unop) 0
      have hw := congrArg (fun k ↦ k.hom.down α)
        (coc.ι.naturality (AsSmall.up.map c0).op)
      change (coc.ι.app i₀).hom.down (c0 ≫ α) = (coc.ι.app j).hom.down α at hw
      exact hw.symm.trans (hall₀ (c0 ≫ α))
    obtain ⟨p₀, p₁, hpne⟩ := coc.pt.property
    have hex : ∃ z₁ : AsSmall.down.obj coc.pt.obj, z₁ ≠ z₀ := by
      by_cases h : p₀ = z₀
      · exact ⟨p₁, fun hp ↦ hpne (h.trans hp.symm)⟩
      · exact ⟨p₀, h⟩
    obtain ⟨z₁, hz₁⟩ := hex
    open Classical in
    have hContr : False := by
      let B : TwoOrMoreSet := ⟨AsSmall.up.obj Bool, false, true, Bool.false_ne_true⟩
      let g₁ : coc.pt ⟶ B := ObjectProperty.homMk (AsSmall.up.map (TypeCat.ofHom fun _ ↦ false))
      let g₂ : coc.pt ⟶ B :=
        ObjectProperty.homMk (AsSmall.up.map (TypeCat.ofHom fun z ↦ decide (z = z₁)))
      have hgEq : g₁ = g₂ := hColim.hom_ext fun j ↦ by
        apply ObjectProperty.hom_ext
        apply ULift.ext
        apply ConcreteCategory.hom_ext
        intro α
        change false = decide ((coc.ι.app j).hom.down α = z₁)
        rw [hall j α, decide_eq_false (Ne.symm hz₁)]
      have hAtZ₁ : g₁.hom.down z₁ = g₂.hom.down z₁ := congrArg (fun k ↦ k.hom.down z₁) hgEq
      change false = decide (z₁ = z₁) at hAtZ₁
      simp at hAtZ₁
    exact hContr
  exact ⟨hNoReal,
    fun hCol ↦ hNoReal (hasSimplicialRealizations_of_admitsSmallColimits hCol),
    fun hPres ↦ hNoReal (hasSimplicialRealizations_of_isPresentable hPres)⟩

/-- **Sharpness 2 (finite discrete 2-point quasicategory fails cocompleteness, completeness, and
presentability).** `nerve (Discrete (ULift.{1} Bool))` is a finite quasicategory that admits
neither small colimits nor small limits (hence is not presentable). -/
theorem finite_discrete_twoPoint_not_presentable :
    let D := nerve (Discrete (ULift.{1} Bool))
    D.Finite ∧
    ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1} D ∧
    ¬ AdmitsSmallLimits.{0, 1} D ∧
    ¬ IsPresentableQuasicategory.{0, 1} D := by
  let D := nerve (Discrete (ULift.{1} Bool))
  have hDim : D.HasDimensionLT 1 := by
    refine ⟨fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ (D.mem_degenerate_iff x).2 ?_⟩
    refine ⟨m, Nat.lt_succ_self m, SimplexCategory.σ 0, inferInstance,
      D.map (SimplexCategory.δ (0 : Fin (m + 2))).op x,
      ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)⟩
    have h0 : x.obj i = x.obj 0 :=
      Discrete.ext (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le i)))).symm
    have h1 : (D.map (SimplexCategory.σ 0).op
        (D.map (SimplexCategory.δ (0 : Fin (m + 2))).op x)).obj i = x.obj 0 :=
      Discrete.ext (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le _)))).symm
    exact h1.trans h0.symm
  have hFin0 : Finite (D _⦋0⦌) := by
    let e : D _⦋0⦌ ≃ Bool :=
      { toFun c := (c.obj 0).as.down
        invFun b := ComposableArrows.mk₀ (Discrete.mk (ULift.up b))
        left_inv c := ComposableArrows.ext₀ rfl
        right_inv _ := rfl }
    exact Finite.of_equiv Bool e.symm
  have hFin : D.Finite := SSet.finite_of_hasDimensionLT D 1 fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    have : Finite (D _⦋0⦌) := hFin0
    exact Subtype.finite
  let : FunctorToTypes.Small.{0} D := by
    intro d
    have hObjEq : D.obj d ≃ Bool :=
      { toFun c := (c.obj 0).as.down
        invFun b :=
          { obj := fun _ ↦ Discrete.mk (ULift.up b)
            map := fun _ ↦ 𝟙 _ }
        left_inv c := ComposableArrows.ext
          (fun i ↦ Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le i)))))
          (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv _ := rfl }
    exact Small.mk' hObjEq
  have hIdNerve : nerveMap (𝟭 (Discrete (ULift.{1} Bool))) = 𝟙 D :=
    nerveFunctor.map_id (Cat.of (Discrete (ULift.{1} Bool)))
  have hNoColim : ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1} D := by
    intro hCol
    obtain ⟨c, hc, -⟩ := hCol (nerveMap (𝟭 (Discrete (ULift.{1} Bool))))
    let vSub : (simplicialUndercategory (nerveMap (𝟭 (Discrete (ULift.{1} Bool))))) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩
    let coc : Cocone (𝟭 (Discrete (ULift.{1} Bool))) :=
      ((nerveCoconeIso (𝟭 (Discrete (ULift.{1} Bool)))).inv.app (op ⦋0⦌) vSub).obj 0
    have hFalse := Discrete.eq_of_hom (coc.ι.app (Discrete.mk (ULift.up false)))
    have hTrue := Discrete.eq_of_hom (coc.ι.app (Discrete.mk (ULift.up true)))
    exact Bool.false_ne_true (congrArg ULift.down (hFalse.trans hTrue.symm))
  have hNoLim : ¬ AdmitsSmallLimits.{0, 1} D := by
    intro hLim
    obtain ⟨q, hq, -⟩ := hLim (nerveMap (𝟭 (Discrete (ULift.{1} Bool))))
    let vOver : (simplicialOvercategory (nerveMap (𝟭 (Discrete (ULift.{1} Bool))))) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv _).symm ⟨q, hq⟩
    let cn : Cone (𝟭 (Discrete (ULift.{1} Bool))) :=
      ((nerveConeIso (𝟭 (Discrete (ULift.{1} Bool)))).inv.app (op ⦋0⦌) vOver).obj 0
    have hFalse := Discrete.eq_of_hom (cn.π.app (Discrete.mk (ULift.up false)))
    have hTrue := Discrete.eq_of_hom (cn.π.app (Discrete.mk (ULift.up true)))
    exact Bool.false_ne_true (congrArg ULift.down (hFalse.symm.trans hTrue))
  exact ⟨hFin, hNoColim, hNoLim, fun hPres ↦ hNoColim hPres.2⟩

end

end HigherToposTheory.Examples.PresentableGroupoidResolutions
