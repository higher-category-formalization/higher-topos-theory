module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence

import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Compactness of presheaves in `presheaves C`

Compactness of all presheaves in `presheaves C`, using the shared closure of `κ`-compact objects
under `κ`-small colimits (`IsKappaCompactObject.of_isColimitDiagram_smallCardinal`, HTT
Corollary 5.3.4.15):

- `isKappaCompactObject_of_isCompletelyCompact`: completely compact objects are `κ`-compact for
  every regular cardinal `κ`.
- `isColimitDiagram_limitApex_of_colimitVertices`: in `Fun(K^⊳, spaces.{v})`, a `κ`-small limit
  diagram of colimit cones (for `κ`-filtered `K`) has a colimit cone at its apex.
- `exists_isKappaCompactObject_presheaves`: every presheaf `F ∈ presheaves C` is `κ`-compact for
  some regular cardinal `κ : Cardinal.{u}`.
- `exists_common_compact_cardinal_presheaves`: every `u`-small family of presheaves admits a
  common regular compactness cardinal `κ : Cardinal.{u}`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Basic properties of `IsKappaCompactObject` -/

/-- `presheaves C` admits all `u`-small `κ`-filtered colimits for every regular `κ : Cardinal.{u}`. -/
theorem hasSmallKappaFilteredColimits_presheaves (C : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} (presheaves C) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {_} _ _ p := printedPresheaves_admitsSmallColimits C p

/-- A completely compact object in a quasicategory with small `κ`-filtered colimits is
`κ`-compact for every regular cardinal `κ`. -/
theorem isKappaCompactObject_of_isCompletelyCompact {X : SSet.{u}} {κ : Cardinal.{v}}
    (hCol : HasSmallKappaFilteredColimits.{u, v, w} X κ)
    {x : X _⦋0⦌} (hx : IsCompletelyCompact.{w, u} x) :
    IsKappaCompactObject.{u, v, w} κ x := by
  let : X.Quasicategory := hCol.quasicategory
  rw [isKappaCompactObject_iff_geometric]
  refine ⟨hCol, fun {K} _ _ c hc ↦ ?_⟩
  have hcc := hx c hc
  -- Compare `fixedSourceArrowsTarget x` and `simplicialUndercategoryProjection (SSet.const x)`
  -- via the covariant zigzag from `pointUndercategoryToFixedSourceArrows`.
  let f : Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) ⟶
      Over.mk (fixedSourceArrowsTarget x) :=
    Over.homMk (undercategoryToFixedSource rfl) (undercategoryToFixedSource_projection rfl)
  have hf : categoricalEquivalences f.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (simplicialUndercategoryIsoShared
      (SSet.const (X := Δ[0]) x)).hom)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq := leftFibrations_fixedSourceArrowsTarget x
  have hzz : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)))
      (Over.mk (fixedSourceArrowsTarget x)) :=
    LeftFibrationCovariantZigzag.of_vertexFibres f hp hq fun v ↦
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (core_fiber_comparison_homotopyEquivalence hp hq f.left f.w v hf)
  have hpb := (zigzag_pullback c hzz).geometric_restriction_iff (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hpb
  exact hpb.2 hcc

/-- Every representable presheaf `printedYonedaVertex a` is `κ`-compact for every regular
cardinal `κ : Cardinal.{u}`. -/
theorem isKappaCompactObject_printedYonedaVertex {C : SSet.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (a : C _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} κ (printedYonedaVertex a) :=
  isKappaCompactObject_of_isCompletelyCompact (hasSmallKappaFilteredColimits_presheaves C hκ)
    (isCompletelyCompact_printedYonedaVertex a)

/-! ### Section 2: `κ`-small limits of `κ`-filtered colimit cones in `spaces` -/

/-- A colimit diagram in a quasicategory whose image lies in a full subcategory is a colimit
diagram in that full subcategory. -/
private theorem isColimitDiagram_fullSubcategory_of_ambient {K C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (c : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}))
    (hc : IsColimitDiagram (c ≫ (fullSubcategory C P).ι)) :
    IsColimitDiagram c := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInl K Δ[0] ≫ c
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let w := (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) v
  have hv : (simplicialUndercategoryVertexEquiv p v).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hw : (simplicialUndercategoryVertexEquiv (p ≫ i) w).val = c ≫ i := by
    have hy : SSet.yonedaEquiv.symm w =
        SSet.yonedaEquiv.symm v ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hv]
  rw [← hv]
  apply (isInfinityColimit_iff_isColimitDiagram p v).1
  apply isInfinityColimit_of_fullSubcategory P p v
  change IsInfinityColimit (p ≫ i) w
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) w, hw]
  exact hc

/-- In `Fun(K^⊳, spaces.{v})`, if `K` is `v`-small and `κ`-filtered (`κ : Cardinal.{v}`),
`L` is `κ`-small (`HasCardinalLT L.N κ`), and `Q : L^⊲ ⟶ Fun(K^⊳, spaces.{v})` is a limit
diagram such that every base vertex `Q(l)` (`l ∈ L`) is a colimit diagram in `spaces.{v}`, then
the cone apex `Q(apex_L)` is also a colimit diagram in `spaces.{v}`. -/
theorem isColimitDiagram_limitApex_of_colimitVertices {K L : SSet.{v + 1}}
    [FunctorToTypes.Small.{v} K] {κ : Cardinal.{v}}
    (hK : HigherToposTheory.IsKappaFiltered K κ) (hL : HasCardinalLT L.N κ)
    (Q : simplicialLeftCone L ⟶ (ihom (simplicialRightCone K)).obj spaces.{v})
    (hQ : IsLimitDiagram Q)
    (hVert : ∀ l : L _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{v}).symm
        ((simplicialLeftConeDiagram.app L ≫ Q).app (op ⦋0⦌) l))) :
    IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{v}).symm
      (Q.app (op ⦋0⦌) (simplicialJoinInl (Δ[0] : SSet.{v + 1}) L |>.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))) := by
  let : FunctorToTypes.Small.{v} L := small_simplicialSet_of_hasCardinalLT hL
  let X := (ihom (simplicialLeftCone L)).obj spaces.{v}
  let P := limitConeObjects L spaces.{v}
  let r := (pre (simplicialLeftConeDiagram.app L)).app spaces.{v}
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom L).obj spaces.{v}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory X P : SSet.{v + 1}).Quasicategory := fullSubcategory_quasicategory P
  -- Transpose `Q : L^⊲ ⟶ Fun(K^⊳, spaces)` to `q : K^⊳ ⟶ Fun(L^⊲, spaces)`.
  let q : simplicialRightCone K ⟶ X := transposeFamily Q
  -- Every vertex of `q` is a limit diagram `L^⊲ ⟶ spaces`, so `q` lands in `fullSubcategory X P`.
  have hq_lim (x : (simplicialRightCone K) _⦋0⦌) :
      P (HomotopyCategory.mk (q.app (op ⦋0⦌) x)) := by
    change IsLimitDiagram ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{v}).symm
      (HomotopyCategory.objEquiv (HomotopyCategory.mk (q.app (op ⦋0⦌) x))))
    rw [show HomotopyCategory.objEquiv (HomotopyCategory.mk (q.app (op ⦋0⦌) x)) =
      q.app (op ⦋0⦌) x from Equiv.apply_symm_apply _ _]
    have htr : (functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{v}).symm (q.app (op ⦋0⦌) x) =
        Q ≫ evalAtVertex x spaces.{v} := by
      dsimp only [q]
      rw [← transposeFamily_apply, transposeFamily_twice]
    rw [htr]
    exact isLimitDiagram_evalAtVertex_spaceFamily hQ x
  let q' : simplicialRightCone K ⟶ (fullSubcategory X P : SSet.{v + 1}) :=
    Subcomplex.lift q (range_le_fullSubcategory_of_vertices P q hq_lim)
  have hq'_ι : q' ≫ (fullSubcategory X P).ι = q := Subcomplex.lift_ι _ _
  -- Obtain the fixed-shape limit completion on `L` in `spaces.{v}`.
  obtain ⟨_, _, _, _, _, _, _, hTF, _, _⟩ :=
    exists_fixedShapeLimitCompletion (K := L) (C := spaces.{v}) (fun f ↦ by
      obtain ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces f
      exact ⟨c, hc, hlim⟩)
  have hCatEq : SimplicialMap.IsCategoricalEquivalence (limitConeRestriction L spaces.{v}) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTF))
  -- Restricting `q'` to `Fun(L, spaces.{v})` is a colimit diagram (checked pointwise at each `l ∈ L`).
  have hq'_colim : IsColimitDiagram q' := by
    apply (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hCatEq q').1
    have hEq : q' ≫ limitConeRestriction L spaces.{v} = q ≫ r := by
      change q' ≫ (fullSubcategory X P).ι ≫ r = q ≫ r
      rw [← Category.assoc, hq'_ι]
    rw [hEq]
    apply (isColimitDiagram_functorSpaces_iff (q ≫ r)).2
    intro l
    rw [Category.assoc]
    change IsColimitDiagram (q ≫ (pre (simplicialLeftConeDiagram.app L)).app spaces.{v} ≫
      evalAtVertex l spaces.{v})
    rw [evalAtVertex_pre]
    have htr : q ≫ evalAtVertex ((simplicialLeftConeDiagram.app L).app (op ⦋0⦌) l) spaces.{v} =
        (functionSpaceVertexEquiv (simplicialRightCone K) spaces.{v}).symm
          ((simplicialLeftConeDiagram.app L ≫ Q).app (op ⦋0⦌) l) := by
      dsimp only [q]
      rw [transposeFamily_apply]
      rfl
    rw [htr]
    exact hVert l
  -- Form the ambient colimit cone `c_q : K^⊳ ⟶ X` extending `K ↪ K^⊳ ⟶ X`.
  obtain ⟨c_q0, hc_q_base, hc_q_colim⟩ :=
    exists_colimitDiagram_functorSpaces (simplicialJoinInl K Δ[0] ≫ q)
  let c_q : simplicialRightCone K ⟶ X := c_q0
  -- Every vertex of `c_q` is a limit diagram: on `K` by `hq_lim`, at the apex by HTT Prop 5.3.3.3!
  have hc_q_lim (x : (simplicialRightCone K) _⦋0⦌) :
      P (HomotopyCategory.mk (c_q.app (op ⦋0⦌) x)) := by
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{v + 1}) x with ⟨k, rfl⟩ | ⟨p, rfl⟩
    · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hc_q_base (op ⦋0⦌)) k
      change c_q.app (op ⦋0⦌) ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k) =
        q.app (op ⦋0⦌) ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k) at h1
      rw [h1]
      exact hq_lim _
    · have hp : p = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst hp
      have hapex : c_q.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = colimitConeApex c_q :=
        (colimitConeApex_eq_app_coneApex c_q).symm
      rw [hapex]
      change IsLimitDiagram ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{v}).symm
        (HomotopyCategory.objEquiv (HomotopyCategory.mk (colimitConeApex c_q))))
      rw [show HomotopyCategory.objEquiv (HomotopyCategory.mk (colimitConeApex c_q)) =
        colimitConeApex c_q from Equiv.apply_symm_apply _ _]
      let idL : simplicialLeftCone L ⟶ simplicialLeftCone L := 𝟙 _
      have h5333 := hK.isLimitDiagram_comp_of_pointwise_colimitDiagram hL
        idL c_q
        (fun y ↦ (isColimitDiagram_functorSpaces_iff c_q).1 hc_q_colim y)
        (fun k ↦ by
          have hid : idL ≫ ((simplicialLeftCone L).functionSpaceVertexEquiv spaces.{v}).symm
              ((simplicialRightConeDiagram.app K ≫ c_q).app (op ⦋0⦌) k) =
              ((simplicialLeftCone L).functionSpaceVertexEquiv spaces.{v}).symm
                ((simplicialRightConeDiagram.app K ≫ c_q).app (op ⦋0⦌) k) :=
            Category.id_comp _
          rw [hid]
          have h1 : (simplicialRightConeDiagram.app K ≫ c_q).app (op ⦋0⦌) k =
              q.app (op ⦋0⦌) ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hc_q_base (op ⦋0⦌)) k
          rw [h1]
          have h := hq_lim ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k)
          change IsLimitDiagram ((functionSpaceVertexEquiv _ _).symm
            (HomotopyCategory.objEquiv (HomotopyCategory.mk _))) at h
          rwa [show HomotopyCategory.objEquiv (HomotopyCategory.mk _) = _ from
            Equiv.apply_symm_apply _ _] at h)
      have hid' : idL ≫ ((simplicialLeftCone L).functionSpaceVertexEquiv spaces.{v}).symm
          (colimitConeApex c_q) =
          ((simplicialLeftCone L).functionSpaceVertexEquiv spaces.{v}).symm (colimitConeApex c_q) :=
        Category.id_comp _
      rwa [hid'] at h5333
  let c_q' : simplicialRightCone K ⟶ (fullSubcategory X P : SSet.{v + 1}) :=
    Subcomplex.lift c_q (range_le_fullSubcategory_of_vertices P c_q hc_q_lim)
  have hc_q'_ι : c_q' ≫ (fullSubcategory X P).ι = c_q := Subcomplex.lift_ι _ _
  have hc_q'_colim : IsColimitDiagram c_q' :=
    isColimitDiagram_fullSubcategory_of_ambient P c_q' (hc_q'_ι.symm ▸ hc_q_colim)
  have hsame_base : simplicialJoinInl K Δ[0] ≫ q' = simplicialJoinInl K Δ[0] ≫ c_q' := by
    apply (cancel_mono (fullSubcategory X P).ι).1
    rw [Category.assoc, Category.assoc, hq'_ι, hc_q'_ι]
    exact hc_q_base.symm
  -- Two colimit cones in `fullSubcategory X P` with the same base are initial in the
  -- undercategory of the base; pushing forward along `ι` shows `q` is a colimit diagram in `X`!
  have hq_colim : IsColimitDiagram q := by
    let b := simplicialJoinInl K Δ[0] ≫ q'
    let vq := (simplicialUndercategoryVertexEquiv b).symm ⟨q', rfl⟩
    let vc := (simplicialUndercategoryVertexEquiv b).symm ⟨c_q', hsame_base.symm⟩
    have hvq : IsInitial (simplicialUndercategory b) vq :=
      (isInfinityColimit_iff_isColimitDiagram b vq).2 (by simpa only [vq, Equiv.apply_symm_apply] using hq'_colim)
    have hvc : IsInitial (simplicialUndercategory b) vc :=
      (isInfinityColimit_iff_isColimitDiagram b vc).2 (by simpa only [vc, Equiv.apply_symm_apply] using hc_q'_colim)
    let φ := simplicialUndercategoryPostcomp b (fullSubcategory X P).ι
    let : (simplicialUndercategory (b ≫ (fullSubcategory X P).ι)).Quasicategory :=
      quasicategory_simplicialUndercategory _
    have hEqb : b ≫ (fullSubcategory X P).ι = simplicialJoinInl K Δ[0] ≫ q := by
      dsimp only [b]; rw [Category.assoc, hq'_ι]
    have hvc_colim : IsInitial (simplicialUndercategory (b ≫ (fullSubcategory X P).ι))
        (φ.app (op ⦋0⦌) vc) := by
      apply (isInfinityColimit_iff_isColimitDiagram _ _).2
      have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) vc) = SSet.yonedaEquiv.symm vc ≫ φ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [vc]
      rw [Equiv.apply_symm_apply, hc_q'_ι]
      exact hc_q_colim
    have hvq_colim : IsInitial (simplicialUndercategory (b ≫ (fullSubcategory X P).ι))
        (φ.app (op ⦋0⦌) vq) :=
      (isInitial_app_iff_of_isInitial φ hvq hvc).2 hvc_colim
    have hres := (isInfinityColimit_iff_isColimitDiagram _ _).1 hvq_colim
    have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) vq) = SSet.yonedaEquiv.symm vq ≫ φ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val] at hres
    dsimp only [vq] at hres
    rw [Equiv.apply_symm_apply, hq'_ι] at hres
    exact hres
  -- Finally, evaluate the colimit diagram `q : K^⊳ ⟶ Fun(L^⊲, spaces)` at the apex vertex of `L^⊲`.
  let apexL : (simplicialLeftCone L) _⦋0⦌ :=
    (simplicialJoinInl (Δ[0] : SSet.{v + 1}) L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hev := (isColimitDiagram_functorSpaces_iff q).1 hq_colim apexL
  have htr : q ≫ evalAtVertex apexL spaces.{v} =
      (functionSpaceVertexEquiv (simplicialRightCone K) spaces.{v}).symm (Q.app (op ⦋0⦌) apexL) := by
    dsimp only [q]
    rw [transposeFamily_apply]
  rwa [htr] at hev

/-! ### Section 3: Compactness of presheaves -/

/-- Every presheaf `F ∈ presheaves C` is `κ`-compact for some regular cardinal `κ : Cardinal.{u}`. -/
theorem exists_isKappaCompactObject_presheaves {C : SSet.{u}} (F : (presheaves C) _⦋0⦌) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ IsKappaCompactObject.{u + 1, u, u} κ F := by
  let F' : (printedPresheaves C) _⦋0⦌ := F
  let K := printedYonedaDensityIndex C F'
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C F'
  have hN_small : Small.{u} K.N := by
    let : ∀ n : ℕ, Small.{u} (K _⦋n⦌) := fun n ↦ printedYonedaDensityIndex_degreewiseSmall C F' (op ⦋n⦌)
    apply small_of_injective (f := fun s : K.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, K _⦋n⦌))
    intro a b hab
    cases a with
    | mk da xa =>
      cases b with
      | mk db xb =>
        simp only [Sigma.mk.inj_iff] at hab
        rcases hab with ⟨rfl, hs⟩
        have hx : xa = xb := Subtype.ext (eq_of_heq hs)
        subst hx
        rfl
  let κ : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u} (Cardinal.mk (Shrink.{u} K.N)))
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hK : HasCardinalLT K.N κ := by
    have hlt : Cardinal.mk (Shrink.{u} K.N) < κ :=
      lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
    have h1 := (hasCardinalLT_iff_of_equiv (equivShrink K.N).symm κ).1
      (by simpa [HasCardinalLT] using hlt)
    exact h1
  refine ⟨κ, hκ, ?_⟩
  let d : simplicialRightCone K ⟶ presheaves C := printedYonedaDensityCone C F'
  have hApex : colimitConeApex d = F := by
    have h := congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex C F')
    rw [SSet.yonedaEquiv_const] at h
    exact h
  rw [← hApex]
  refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal
    (hasSmallKappaFilteredColimits_presheaves C hκ) hK
    d (isColimitDiagram_printedYonedaDensityCone C F') (fun k ↦ ?_)
  have hv : (simplicialRightConeDiagram.app K ≫ d).app (op ⦋0⦌) k =
      printedYonedaVertex (printedYonedaDensityVertex k) := by
    dsimp only [d]
    rw [printedYonedaDensityCone_diagram]; rfl
  rw [hv]
  exact isKappaCompactObject_printedYonedaVertex hκ _

/-- Every `u`-small family of presheaves in `presheaves C` admits a common regular compactness
cardinal `κ : Cardinal.{u}`. -/
theorem exists_common_compact_cardinal_presheaves {C : SSet.{u}} {I : Type u}
    (F : I → (presheaves C) _⦋0⦌) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∀ i : I, IsKappaCompactObject.{u + 1, u, u} κ (F i) := by
  let κi (i : I) : Cardinal.{u} := (exists_isKappaCompactObject_presheaves (F i)).choose
  have hκi_reg (i : I) : (κi i).IsRegular := (exists_isKappaCompactObject_presheaves (F i)).choose_spec.1
  have hκi_comp (i : I) : IsKappaCompactObject.{u + 1, u, u} (κi i) (F i) :=
    (exists_isKappaCompactObject_presheaves (F i)).choose_spec.2
  let κ : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u} (Cardinal.sum κi))
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  refine ⟨κ, hκ, fun i ↦ ?_⟩
  have hle : κi i ≤ κ :=
    (Cardinal.le_sum κi i).trans ((le_max_right _ _).trans (Order.le_succ _))
  exact (hκi_comp i).of_le hκ hle

end

end HigherToposTheory
