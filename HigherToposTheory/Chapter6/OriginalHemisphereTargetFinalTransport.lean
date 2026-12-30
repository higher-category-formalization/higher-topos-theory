module

import all HigherToposTheory.Chapter6.OriginalHemisphereTargetPrismTransport
import HigherToposTheory.Chapter4.FatJoinProduct

/-!
# Coherent cylinder invariance of fat target finality and equator-edge assembly

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). For any nonempty
simplicial shape `K` and quasicategory `D`, finality of a fat cone
`p : fatJoin Δ[0] K ⟶ D` in `fatOvercategory d` is equivalent to every fixed-apex
fiber restriction map `fatOvercategoryFiberRestrict p (fatJoinInr _ _) x` being
invertible in `toKanHomotopyCategory`, and is therefore invariant across any
coherent cylinder `H : fatJoin Δ[0] K ⊗ coherentIso ⟶ D`. Specializing to the
glued target shape `targetShape i = pushout (equatorUpper i) ι₁` shows that
target transport cylinders `(A, B)` preserve finality in `fatHemisphereTarget`,
and yields the `d'`-shifted assembly theorem
`exists_originalHemisphereBoundaryAssembly_of_equatorEdge` discharging the
arbitrary-degree (`∀ i : ℕ`, non-terminal) lower marked restriction equality
and boundary comparison from an equator target edge to a final target cone.
-/

open CategoryTheory Opposite Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section FatConeFinalityInvariance

private abbrev fPt := (Δ[0] : SSet.{u})
private abbrev fEdge := (Δ[1] : SSet.{u})
private abbrev fInt := SSet.coherentIso.{u}

/-- The fat extension fiber restriction is invertible in `toKanHomotopyCategory`
for the fat image of a thin cone `q` if and only if the ordinary thin extension
fiber restriction is invertible for `q`. -/
theorem fatConeFiberRestrict_isIso_iff_thin {K D : SSet.{u}} [D.Quasicategory]
    (q : simplicialLeftCone K ⟶ D) (x : fPt ⟶ D) :
    IsIso (toKanHomotopyCategory.map
      (fatOvercategoryFiberRestrict (fatJoinComparison fPt K ≫ q) (fatJoinInr fPt K) x)) ↔
    IsIso (toKanHomotopyCategory.map
      (simplicialOvercategoryFiberRestrict (p := q) (simplicialJoinInr fPt K) rfl x)) := by
  constructor
  · exact thinConeFiberRestrict_isIso_of_fat q x
  · intro hS
    let f : fatJoin fPt K ⟶ simplicialLeftCone K := fatJoinComparison fPt K
    let j := fatJoinInr fPt K
    let i : K ⟶ simplicialLeftCone K := simplicialJoinInr fPt K
    let r := i ≫ q
    have e : j ≫ f = i := fatJoinInr_comparison fPt K
    have hEq : j ≫ f ≫ q = r :=
      (Category.assoc j f q).symm.trans (congrArg (· ≫ q) e)
    let R := fatOvercategoryFiberRestrictTo (f ≫ q) j r hEq x
    let S := simplicialOvercategoryFiberRestrict (p := q) i rfl x
    let T := simplicialOvercategoryFiberRestrict (p := q) f rfl x
    let C := fatOvercategoryFiberComparison (f ≫ q) x
    let E := fatOvercategoryFiberComparison r x
    have hT : IsIso (toKanHomotopyCategory.map T) := thinConeFiberRestrict_fatComparison_isIso q x
    let : (simplicialOvercategoryFiber (f ≫ q) x).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    let : (fatOvercategoryFiber (f ≫ q) x).KanComplex := kanComplex_fatOvercategoryFiber _ _
    let : (simplicialOvercategoryFiber r x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
    let : (fatOvercategoryFiber r x).KanComplex := kanComplex_fatOvercategoryFiber _ _
    have hC : IsIso (toKanHomotopyCategory.map C) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan C).2
        (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison _ _)
    have hE : IsIso (toKanHomotopyCategory.map E) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan E).2
        (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison _ _)
    have hcomm : T ≫ C ≫ R = S ≫ E := by
      unfold C R E
      rw [thinFatFiberRestrict_square, ← Category.assoc]
      dsimp only [T]
      rw [thinFiberRestrict_comp q f j r hEq x]
      congr 1
      have aux (i' : K ⟶ simplicialLeftCone K) (e' : j ≫ f = i') :
          simplicialOvercategoryFiberRestrict (p := q) (j ≫ f) (congrArg (· ≫ q) e') x =
            simplicialOvercategoryFiberRestrict (p := q) i' rfl x := by
        subst i'; rfl
      exact aux i e
    have hTCR : IsIso (toKanHomotopyCategory.map T ≫ toKanHomotopyCategory.map C ≫
        toKanHomotopyCategory.map R) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hcomm, Functor.map_comp]
      infer_instance
    have hCR : IsIso (toKanHomotopyCategory.map C ≫ toKanHomotopyCategory.map R) :=
      IsIso.of_isIso_comp_left (toKanHomotopyCategory.map T) _
    have hR : IsIso (toKanHomotopyCategory.map R) :=
      IsIso.of_isIso_comp_left (toKanHomotopyCategory.map C) _
    have aux (r' : K ⟶ D) (h' : j ≫ f ≫ q = r') :
        IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrictTo (f ≫ q) j r' h' x)) →
          IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrict (f ≫ q) j x)) := by
      subst r'; exact id
    exact aux r hEq hR

set_option maxHeartbeats 1200000 in
/-- For any nonempty simplicial shape `K`, finality of a fat cone `p` over `d`
is equivalent to every fixed-apex extension fiber restriction being invertible
in `toKanHomotopyCategory`. -/
theorem fatCone_isHFinal_iff_fiberRestrict_isIso {K D : SSet.{u}} [D.Quasicategory]
    (k : K _⦋0⦌) (p : fatJoin fPt K ⟶ D) (d : K ⟶ D)
    (w : fatJoinInr fPt K ≫ p = d) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv d fPt).symm ⟨p, w⟩)) ↔
      ∀ x : fPt ⟶ D,
        IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrict p (fatJoinInr fPt K) x)) := by
  subst d
  constructor
  · intro hp x
    let d := fatJoinInr fPt K ≫ p
    let ptCone : fPt ⟶ fatOvercategory d := (fatOvercategoryHomEquiv d fPt).symm ⟨p, rfl⟩
    let F := fatOvercategoryComparison d
    let G := mapHomotopyCategory F
    let : G.IsEquivalence :=
      (isCategoricalEquivalence_fatOvercategoryComparison d).isEquivalence_mapHomotopyCategory
    let q₀ : (simplicialOvercategory d) _⦋0⦌ :=
      (G.objPreimage (HomotopyCategory.mk (SSet.yonedaEquiv ptCone))).as.as
    let eIso : HomotopyCategory.mk (F.app _ q₀) ≅ HomotopyCategory.mk (SSet.yonedaEquiv ptCone) :=
      G.objObjPreimageIso (HomotopyCategory.mk (SSet.yonedaEquiv ptCone))
    have hFq₀ : SimplicialMap.IsHFinal (F.app _ q₀) :=
      (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso eIso).2 hp
    have hq₀ : SimplicialMap.IsHFinal q₀ :=
      (isHFinal_fatOvercategoryComparison_iff d q₀).1 hFq₀
    let q : simplicialJoin fPt K ⟶ D := (simplicialOvercategoryVertexEquiv d q₀).val
    have hqb : simplicialJoinInr fPt K ≫ q = d := (simplicialOvercategoryVertexEquiv d q₀).property
    have hqlim : IsLimitDiagram q := by
      rw [isLimitDiagram_iff_isHFinal]
      have aux (d' : K ⟶ D) (hd' : simplicialJoinInr fPt K ≫ q = d')
          (v : (simplicialOvercategory d') _⦋0⦌)
          (hv : (simplicialOvercategoryVertexEquiv d' v).val = q)
          (hvf : SimplicialMap.IsHFinal v) :
          SimplicialMap.IsHFinal
            ((simplicialOvercategoryVertexEquiv (simplicialJoinInr fPt K ≫ q)).symm ⟨q, rfl⟩) := by
        subst d'
        have hveq : v = (simplicialOvercategoryVertexEquiv _).symm ⟨q, rfl⟩ := by
          apply (simplicialOvercategoryVertexEquiv _).injective
          apply Subtype.ext
          rw [Equiv.apply_symm_apply, hv]
        exact hveq ▸ hvf
      exact aux d hqb q₀ rfl hq₀
    have htriv : trivialKanFibrations
        (simplicialOvercategoryRestrict (p := q) (r := simplicialJoinInr fPt K ≫ q)
          (simplicialJoinInr fPt K) rfl) :=
      (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict
        (show simplicialJoin fPt K ⟶ D from q)).1 hqlim
    have hS_triv : trivialKanFibrations
        (simplicialOvercategoryFiberRestrict (p := q) (simplicialJoinInr fPt K) rfl x) := by
      let r := simplicialOvercategoryRestrict (p := q) (r := simplicialJoinInr fPt K ≫ q)
        (simplicialJoinInr fPt K) rfl
      have hproj : r ≫ simplicialOvercategoryProjection (simplicialJoinInr fPt K ≫ q) =
          simplicialOvercategoryProjection q :=
        simplicialOvercategoryRestrict_projection (simplicialJoinInr fPt K) rfl
      have e : vertexFiberMap _ _ r hproj x =
          simplicialOvercategoryFiberRestrict (p := q) (simplicialJoinInr fPt K) rfl x := by
        apply pullback.hom_ext
        · rw [vertexFiberMap, pullback.lift_fst, simplicialOvercategoryFiberRestrict_fst]
        · rw [vertexFiberMap, pullback.lift_snd, simplicialOvercategoryFiberRestrict_snd]
      rw [← e]
      exact trivialKanFibrations.of_isPullback (isPullback_vertexFiberMap _ _ r hproj x) htriv
    let : (simplicialOvercategoryFiber q x).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
    let : (simplicialOvercategoryFiber (simplicialJoinInr fPt K ≫ q) x).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    have hS_iso : IsIso (toKanHomotopyCategory.map
        (simplicialOvercategoryFiberRestrict (p := q) (simplicialJoinInr fPt K) rfl x)) :=
      Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _ hS_triv
    have hfat_q : IsIso (toKanHomotopyCategory.map
        (fatOvercategoryFiberRestrict (fatJoinComparison fPt K ≫ q) (fatJoinInr fPt K) x)) :=
      (fatConeFiberRestrict_isIso_iff_thin q x).2 hS_iso
    -- Build a coherent cylinder from `fatJoinComparison fPt K ≫ q` to `p`
    obtain ⟨L, hL₀, hL₁⟩ := exists_coherentIso_of_isomorphic_vertices eIso
    let M' : fatJoin fInt K ⟶ D := (fatOvercategoryHomEquiv d fInt L).val
    let H_conn : fatJoin fPt K ⊗ fInt ⟶ D :=
      fatJoinTensorComparison fPt K fInt ≫ fatJoin.map (snd fPt fInt) (fst K fInt) ≫ M'
    have hH₀ : lift (𝟙 (fatJoin fPt K)) (SSet.const SSet.coherentIso.x₀) ≫ H_conn =
        fatJoinComparison fPt K ≫ q := by
      dsimp only [H_conn]
      rw [fatJoinTensorComparison_atPoint_assoc, ← fatJoin.map_comp_assoc,
        lift_snd, lift_fst]
      have hconst : (SSet.const SSet.coherentIso.x₀ : fPt ⟶ fInt) ≫ L =
          (SSet.const q₀ : fPt ⟶ simplicialOvercategory d) ≫ F := by
        apply SSet.yonedaEquiv.injective
        simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hL₀
      dsimp only [M']
      rw [← fatOvercategoryHomEquiv_naturality, hconst, fatOvercategoryHomEquiv_comparison,
        ← SSet.yonedaEquiv_symm_zero q₀]
      rfl
    have hH₁ : lift (𝟙 (fatJoin fPt K)) (SSet.const SSet.coherentIso.x₁) ≫ H_conn = p := by
      dsimp only [H_conn]
      rw [fatJoinTensorComparison_atPoint_assoc, ← fatJoin.map_comp_assoc,
        lift_snd, lift_fst]
      have hconst : (SSet.const SSet.coherentIso.x₁ : fPt ⟶ fInt) ≫ L = ptCone := by
        apply SSet.yonedaEquiv.injective
        simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hL₁
      dsimp only [M']
      rw [← fatOvercategoryHomEquiv_naturality, hconst]
      exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hiff := fatOvercategoryFiberRestrict_isIso_iff_of_coherentCylinder (fatJoinInr fPt K) H_conn x
    rw [hH₀, hH₁] at hiff
    exact hiff.1 hfat_q
  · intro hx
    apply final_of_coneRestriction k p (fatJoinInr fPt K ≫ p) rfl
    refine fatRestriction_descent (𝟙 D) (categoricalEquivalences.id_mem D)
      p (fatJoinInr fPt K) (fatJoinInr fPt K ≫ p) rfl fun a => ?_
    exact hx (SSet.const a)

/-- Finality of a fat cone over a nonempty shape `K` is invariant across any
coherent cylinder `H : fatJoin Δ[0] K ⊗ coherentIso ⟶ D`. -/
theorem fatCone_isHFinal_iff_of_coherentCylinder {K D : SSet.{u}} [D.Quasicategory]
    (k : K _⦋0⦌) (H : fatJoin fPt K ⊗ fInt ⟶ D)
    (p₀ p₁ : fatJoin fPt K ⟶ D) (d₀ d₁ : K ⟶ D)
    (w₀ : fatJoinInr fPt K ≫ p₀ = d₀) (w₁ : fatJoinInr fPt K ≫ p₁ = d₁)
    (h₀ : transportEnd (fatJoin fPt K) SSet.coherentIso.x₀ ≫ H = p₀)
    (h₁ : transportEnd (fatJoin fPt K) SSet.coherentIso.x₁ ≫ H = p₁) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv d₀ fPt).symm ⟨p₀, w₀⟩)) ↔
    SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv d₁ fPt).symm ⟨p₁, w₁⟩)) := by
  rw [fatCone_isHFinal_iff_fiberRestrict_isIso k p₀ d₀ w₀,
    fatCone_isHFinal_iff_fiberRestrict_isIso k p₁ d₁ w₁]
  constructor <;> intro h x
  · have hiff := fatOvercategoryFiberRestrict_isIso_iff_of_coherentCylinder (fatJoinInr fPt K) H x
    rw [show lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = p₀ from h₀,
      show lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = p₁ from h₁] at hiff
    exact hiff.1 (h x)
  · have hiff := fatOvercategoryFiberRestrict_isIso_iff_of_coherentCylinder (fatJoinInr fPt K) H x
    rw [show lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = p₀ from h₀,
      show lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = p₁ from h₁] at hiff
    exact hiff.2 (h x)

end FatConeFinalityInvariance

section FatTargetShape

variable {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

/-- The glued base diagram shape of `fatHemisphereTarget e i`: the pushout of
`equatorUpper i : Equator i ⟶ Upper i` and `ι₁ : Equator i ⟶ Equator i ⊗ Δ[1]`. -/
abbrev targetShape (i : ℕ) :=
  pushout (equatorUpper.{u} i) (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ fEdge)

abbrev targetLeft (i : ℕ) :=
  pushout.inl (equatorUpper.{u} i) (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ fEdge)

abbrev targetRight (i : ℕ) :=
  pushout.inr (equatorUpper.{u} i) (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ fEdge)

def targetDiagram : targetShape i ⟶ C :=
  pushout.desc (SSet.const y) (cylinderDiagram e (Equator i))
    ((SSet.comp_const _ y).trans (cylinderDiagram_top e (Equator i)).symm)

theorem targetJoinPushout (A : SSet.{u}) :
    IsPushout (fatJoin.map (𝟙 A) (equatorUpper i))
      (fatJoin.map (𝟙 A) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ fEdge))
      (fatJoin.map (𝟙 A) (targetLeft i)) (fatJoin.map (𝟙 A) (targetRight i)) := by
  have := fatJoinFixedLeft_preservesConnectedColimits A WalkingSpan
  exact (IsPushout.of_hasPushout (equatorUpper.{u} i)
    (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ fEdge)).map (fatJoinFixedLeft A)

def targetSplit : fatOvercategory (targetDiagram e i) ⟶ fatHemisphereTarget e i :=
  pullback.lift (fatRestrict (targetLeft i) (pushout.inl_desc _ _ _))
    (fatRestrict (targetRight i) (pushout.inr_desc _ _ _)) (by
      rw [equatorUp, fatCylinderTop, fatRestrict_comp, fatRestrict_comp]
      exact fatRestrict_congr pushout.condition _ _)

def targetGlue {A : SSet.{u}} (v : A ⟶ fatHemisphereTarget e i) :
    fatJoin A (targetShape i) ⟶ C :=
  (targetJoinPushout i A).desc
    (fatOvercategoryHomEquiv _ _ (v ≫ fatTargetUpper e i)).val
    (fatOvercategoryHomEquiv _ _ (v ≫ fatTargetEquator e i)).val (by
      rw [← fatRestrict_probe (equatorUpper i) (SSet.comp_const _ y),
        ← fatRestrict_probe (SSet.ι₁ : Equator i ⟶ Equator i ⊗ fEdge) (cylinderDiagram_top e _),
        Category.assoc, Category.assoc]
      exact congrArg (fun t ↦ (fatOvercategoryHomEquiv _ _ (v ≫ t)).val)
        (pullback.condition (f := equatorUp (y := y) i) (g := fatCylinderTop e (Equator i))))

theorem targetGlue_base {A : SSet.{u}} (v : A ⟶ fatHemisphereTarget e i) :
    fatJoinInr _ _ ≫ targetGlue e i v = targetDiagram e i := by
  apply pushout.hom_ext
  · rw [← fatJoin.inr_map_assoc (𝟙 A), targetGlue, IsPushout.inl_desc,
      (fatOvercategoryHomEquiv _ _ _).property, targetDiagram, pushout.inl_desc]
  · rw [← fatJoin.inr_map_assoc (𝟙 A), targetGlue, IsPushout.inr_desc,
      (fatOvercategoryHomEquiv _ _ _).property, targetDiagram, pushout.inr_desc]

private theorem targetSplit_ext {A : SSet.{u}}
    {f g : A ⟶ fatOvercategory (targetDiagram e i)}
    (h : f ≫ targetSplit e i = g ≫ targetSplit e i) : f = g := by
  apply (fatOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  apply (targetJoinPushout i A).hom_ext
  · have he := congrArg (· ≫ fatTargetUpper e i) h
    rw [targetSplit, Category.assoc, Category.assoc, fatTargetUpper, pullback.lift_fst] at he
    rw [← fatRestrict_probe (p := targetDiagram e i) (targetLeft i) (pushout.inl_desc _ _ _),
      ← fatRestrict_probe (p := targetDiagram e i) (targetLeft i) (pushout.inl_desc _ _ _), he]
  · have he := congrArg (· ≫ fatTargetEquator e i) h
    rw [targetSplit, Category.assoc, Category.assoc, fatTargetEquator, pullback.lift_snd] at he
    rw [← fatRestrict_probe (p := targetDiagram e i) (targetRight i) (pushout.inr_desc _ _ _),
      ← fatRestrict_probe (p := targetDiagram e i) (targetRight i) (pushout.inr_desc _ _ _), he]

theorem targetGlue_split {A : SSet.{u}} (v : A ⟶ fatHemisphereTarget e i) :
    (fatOvercategoryHomEquiv _ _).symm ⟨targetGlue e i v, targetGlue_base e i v⟩ ≫
      targetSplit e i = v := by
  apply pullback.hom_ext
  · apply (fatOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [Category.assoc, targetSplit, pullback.lift_fst, fatRestrict_probe, Equiv.apply_symm_apply]
    exact (targetJoinPushout i A).inl_desc _ _ _
  · apply (fatOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [Category.assoc, targetSplit, pullback.lift_snd, fatRestrict_probe, Equiv.apply_symm_apply]
    exact (targetJoinPushout i A).inr_desc _ _ _

/-- `fatHemisphereTarget e i` is literally isomorphic to `fatOvercategory (targetDiagram e i)`. -/
def targetConeIso : fatOvercategory (targetDiagram e i) ≅ fatHemisphereTarget e i where
  hom := targetSplit e i
  inv := (fatOvercategoryHomEquiv _ _).symm ⟨_, targetGlue_base e i (𝟙 _)⟩
  hom_inv_id := by
    apply targetSplit_ext e i
    rw [Category.assoc, targetGlue_split, Category.comp_id, Category.id_comp]
  inv_hom_id := targetGlue_split e i (𝟙 _)

/-- Any coherent target transport cylinder `(A, B)` connecting two target points
`w₀ : Δ[0] ⟶ fatHemisphereTarget e₀ i` and `w₁ : Δ[0] ⟶ fatHemisphereTarget e i`
preserves finality in `fatHemisphereTarget`. -/
theorem fatTarget_isHFinal_iff_of_transport [C.Quasicategory]
    {x₀ y₀ : C _⦋0⦌} (e₀ : Edge x₀ y₀)
    (w₀ : fPt ⟶ fatHemisphereTarget e₀ i) (w₁ : fPt ⟶ fatHemisphereTarget e i)
    (A : fatJoin fPt (Equator i ⊗ fEdge) ⊗ fInt ⟶ C)
    (B : fatJoin fPt (Upper i) ⊗ fInt ⟶ C)
    (hBj : (fatJoin.map (𝟙 fPt) (equatorUpper i) ▷ fInt) ≫ B =
      (fatJoin.map (𝟙 fPt) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ fEdge) ▷ fInt) ≫ A)
    (hA₀ : transportEnd _ SSet.coherentIso.x₀ ≫ A =
      (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) fPt
        (w₀ ≫ fatTargetEquator e₀ i)).val)
    (hB₀ : transportEnd _ SSet.coherentIso.x₀ ≫ B =
      (fatOvercategoryHomEquiv (SSet.const y₀ : Upper i ⟶ C) fPt
        (w₀ ≫ fatTargetUpper e₀ i)).val)
    (hA₁ : transportEnd _ SSet.coherentIso.x₁ ≫ A =
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) fPt
        (w₁ ≫ fatTargetEquator e i)).val)
    (hB₁ : transportEnd _ SSet.coherentIso.x₁ ≫ B =
      (fatOvercategoryHomEquiv (SSet.const y : Upper i ⟶ C) fPt
        (w₁ ≫ fatTargetUpper e i)).val) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv w₀) ↔
    SimplicialMap.IsHFinal (SSet.yonedaEquiv w₁) := by
  let Q : IsPushout
      (fatJoin.map (𝟙 fPt) (equatorUpper i) ▷ fInt)
      (fatJoin.map (𝟙 fPt) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ fEdge) ▷ fInt)
      (fatJoin.map (𝟙 fPt) (targetLeft i) ▷ fInt)
      (fatJoin.map (𝟙 fPt) (targetRight i) ▷ fInt) :=
    (tensorRight fInt.{u}).map_isPushout (targetJoinPushout i fPt)
  let H_tgt : fatJoin fPt (targetShape i) ⊗ fInt ⟶ C := Q.desc B A hBj
  have hH_end {x' y' : C _⦋0⦌} (e' : Edge x' y') (v : fInt _⦋0⦌)
      (w : fPt ⟶ fatHemisphereTarget e' i)
      (hA : transportEnd _ v ≫ A =
        (fatOvercategoryHomEquiv (cylinderDiagram e' (Equator i)) fPt
          (w ≫ fatTargetEquator e' i)).val)
      (hB : transportEnd _ v ≫ B =
        (fatOvercategoryHomEquiv (SSet.const y' : Upper i ⟶ C) fPt
          (w ≫ fatTargetUpper e' i)).val) :
      transportEnd (fatJoin fPt (targetShape i)) v ≫ H_tgt = targetGlue e' i w := by
    apply (targetJoinPushout i fPt).hom_ext
    · rw [← transportEnd_natural_assoc, Q.inl_desc, targetGlue, IsPushout.inl_desc, hB]
    · rw [← transportEnd_natural_assoc, Q.inr_desc, targetGlue, IsPushout.inr_desc, hA]
  have hiso {x' y' : C _⦋0⦌} (e' : Edge x' y') (w : fPt ⟶ fatHemisphereTarget e' i) :
      SimplicialMap.IsHFinal (SSet.yonedaEquiv w) ↔
        SimplicialMap.IsHFinal (SSet.yonedaEquiv
          ((fatOvercategoryHomEquiv (targetDiagram e' i) fPt).symm
            ⟨targetGlue e' i w, targetGlue_base e' i w⟩)) := by
    conv_lhs => rw [← targetGlue_split e' i w, SSet.yonedaEquiv_comp]
    exact SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ (categoricalEquivalences.of_isIso (targetConeIso e' i).hom)) _
  let k : (targetShape.{u} i) _⦋0⦌ :=
    (equatorUpper.{u} i ≫ targetLeft.{u} i).app _ (boundaryLastVertex i)
  rw [hiso e₀ w₀, hiso e w₁]
  exact fatCone_isHFinal_iff_of_coherentCylinder k H_tgt
    (targetGlue e₀ i w₀) (targetGlue e i w₁)
    (targetDiagram e₀ i) (targetDiagram e i)
    (targetGlue_base e₀ i w₀) (targetGlue_base e i w₁)
    (hH_end e₀ _ w₀ hA₀ hB₀) (hH_end e _ w₁ hA₁ hB₁)

end FatTargetShape

section EquatorEdgeAssembly

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "bσ" => strictChartVertex J' (strictHemisphereTarget p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)
local notation "dσ" => strictChartVertex J' (strictEvaluatedEquator p i)

set_option maxHeartbeats 2800000 in
/-- Shifted equator-edge assembly theorem for arbitrary degree `i : ℕ` without
terminality: given a joint-final source `s`, a target point `w_eq₁` over `aσ`
joined to `s ≫ fatHemisphereRestrictionInSlice eσ i` by a `HemisphereChartPrism`,
and a target edge `L_eq'` from `w_eq₁` to a final target cone `w_d'` over any
vertex `d'` isomorphic to `dσ` along an edge `k₁'` matching
`(strictSliceEdge m_eq).map J' ≫ φ`, construct a categorical-equivalence target
mark `T₀` with a prism from `s ≫ fatHemisphereRestrictionInSlice eσ i` and
discharge the full boundary comparison and lower marked restriction equality. -/
theorem exists_originalHemisphereBoundaryAssembly_of_equatorEdge
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct eσ τ}
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (m_eq : (strictHemisphereSource p q i).val ⟶ (strictEvaluatedEquator p i).val)
    (hm_eq : HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
        HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
      HomotopyCategory.homMk (strictRestrictionEdge p q i))
    (w_eq₁ : Over.mk (pointClass aσ) ⟶ fatHemisphereTargetInSlice eσ i)
    (K_eq : HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i) w_eq₁)
    (d' : (boundarySlice eσ) _⦋0⦌)
    (φ : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk d')
    (k₁' : Edge aσ d')
    (hk₁' : HomotopyCategory.homMk ((strictSliceEdge m_eq).map J') ≫ φ.hom =
      HomotopyCategory.homMk k₁')
    (w_d' : Over.mk (pointClass d') ⟶ fatHemisphereTargetInSlice eσ i)
    (hw_d' : SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_d'.left ≫ fatTargetUnbased eσ i)))
    (L_eq' : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
    (hL_eq' : L_eq' ≫ (fatHemisphereTargetInSlice eσ i).hom = SSet.yonedaEquiv.symm k₁'.edge)
    (hδ₁ : stdSimplex.δ 1 ≫ L_eq' = w_eq₁.left)
    (hδ₀ : stdSimplex.δ 0 ≫ L_eq' = w_d'.left) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation))
      (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (equatorMap : pointRepresentable dσ ⟶ nativeTargetCones eσ i)
      (S : pointRepresentable aσ ⟶ fatHemisphereSourceInSlice eσ i)
      (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
      (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction),
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport σ p q i J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i)
        (chartIdentity aσ ≫ M.restriction ≫ T)) ∧
      M.inclusion ≫ T = equatorMap ≫ nativeJoinedLeg eσ i ∧
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map Qσ) =
        projectedRepresentedClass Qσ M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory F).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ F) ≫
          HomotopyCategory.homMk B.boundary ∧
      L ≫ (fatHemisphereTargetInSlice eσ i).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity aσ ≫ S ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity bσ ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  have hR := classifierTarget_rightFibrations eσ i
  -- Step 1: Represent `k₁'` and extend `w_d'` across `chartIdentity d'`
  obtain ⟨r_k, hr_k⟩ := exists_representedEdge_eq k₁'
  obtain ⟨T_d', hT_d'eq, ⟨K_wk⟩⟩ := exists_targetMark_of_markedRestrictionEdge eσ i r_k
    w_eq₁ w_d' L_eq' (hL_eq'.trans (congrArg (fun e ↦ SSet.yonedaEquiv.symm e.edge) hr_k.symm))
    hδ₁ hδ₀
  have hT_d' : categoricalEquivalences T_d'.left :=
    (targetMark_categorical_iff_isHFinal eσ i υ T_d' w_d' hT_d'eq).2.1.2 hw_d'
  -- Step 2: Represent `inv M.inclusion` and `φ`, and form `T₀ := ι_inv ≫ Φ ≫ T_d'`
  have := representedInclusion_isIso σ p q i J' M
  have := strictTargetInclusionEdge_isIso p q i
  obtain ⟨ι_inv, hι_invCat, hι_invClass⟩ :=
    exists_representedEquivalence_of_iso (asIso (HomotopyCategory.homMk (representedEdge M.inclusion))).symm
  obtain ⟨Φ, hΦCat, hΦClass⟩ := exists_representedEquivalence_of_iso φ
  let T₀ : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i := ι_inv ≫ Φ ≫ T_d'
  have hT₀ : categoricalEquivalences T₀.left :=
    categoricalEquivalences.comp_mem _ _ hι_invCat
      (categoricalEquivalences.comp_mem _ _ hΦCat hT_d')
  -- Step 3: Compare `r_k` and `M.restriction ≫ ι_inv ≫ Φ` in `HomotopyCategory (boundarySlice eσ)`
  have hr_class : HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ r_k)) =
      HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ M.restriction ≫ ι_inv ≫ Φ)) := by
    have h1 : HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ r_k)) =
        HomotopyCategory.homMk k₁' := by
      change HomotopyCategory.homMk (representedEdge r_k) = _
      exact congrArg HomotopyCategory.homMk hr_k
    have h2 : HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ M.restriction ≫ ι_inv ≫ Φ)) =
        HomotopyCategory.homMk (representedEdge M.restriction) ≫
          HomotopyCategory.homMk (representedEdge ι_inv) ≫
            HomotopyCategory.homMk (representedEdge Φ) := by
      obtain ⟨w₁⟩ := representedEdge_comp M.restriction (ι_inv ≫ Φ)
      obtain ⟨w₂⟩ := representedEdge_comp ι_inv Φ
      change HomotopyCategory.homMk (representedEdge (M.restriction ≫ ι_inv ≫ Φ)) = _
      rw [← HomotopyCategory.homMk_comp_homMk w₁, ← HomotopyCategory.homMk_comp_homMk w₂]
    have hm_strict : HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
        inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i)) =
        HomotopyCategory.homMk (strictSliceEdge m_eq) := by
      rw [← hm_eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h1, h2, hι_invClass, Iso.symm_hom, asIso_inv, hΦClass, ← Category.assoc,
      liftedStrictRestriction σ p q i J' M, hm_strict, mapHomotopyCategory_map_homMk]
    exact hk₁'.symm
  obtain ⟨K_rep⟩ := exists_pointRepresentablePrism_of_class
    (chartIdentity aσ ≫ r_k) (chartIdentity aσ ≫ M.restriction ≫ ι_inv ≫ Φ) hr_class
  have K_wT : HemisphereChartPrism (chartIdentity aσ ≫ r_k ≫ T_d')
      (chartIdentity aσ ≫ M.restriction ≫ T₀) := by
    simpa only [T₀, Category.id_comp, Category.assoc] using K_rep.whisker (𝟙 _) T_d'
  obtain ⟨K₁⟩ := K_eq.transAtPoint hR K_wk
  obtain ⟨K₀⟩ := K₁.transAtPoint hR K_wT
  exact exists_originalHemisphereBoundaryAssembly_of_targetMark σ p q i J' M s hs υ B
    CX CY hJ' sphere T₀ hT₀ K₀

end EquatorEdgeAssembly

end

end HigherToposTheory.RelativeHomotopyBoundary
